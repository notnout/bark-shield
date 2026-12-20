/-
  RefinementOracle
  ================
  Compiled native Lean 4 executable differential oracle for `ArkPrivacyLean.RustRefinement`.

  Reads newline-delimited commands from stdin, evaluates the exact proved functions in
  `ArkPrivacy.RustRefinement`, writes deterministic responses to stdout, and flushes after
  every single line so bidirectional pipes (e.g. from Rust property/fuzz harnesses) never stall.
-/

import ArkPrivacyLean.RustRefinement

open ArkPrivacy.RustRefinement

private def stripLineEnd (s : String) : String :=
  let cs := s.toList.reverse.dropWhile (fun c => c == '\n' || c == '\r')
  String.ofList cs.reverse

private def trimSpaces (s : String) : String :=
  let cs := s.toList.dropWhile (fun c => c == ' ' || c == '\t')
  let rs := cs.reverse.dropWhile (fun c => c == ' ' || c == '\t')
  String.ofList rs.reverse

private def splitChar (sep : Char) (s : String) : List String :=
  let rec go (acc : List Char) (out : List String) : List Char → List String
    | [] => (out ++ [String.ofList acc.reverse])
    | c :: cs =>
      if c == sep then
        go [] (out ++ [String.ofList acc.reverse]) cs
      else
        go (c :: acc) out cs
  go [] [] s.toList

private def splitSpaces (s : String) : List String :=
  (splitChar ' ' (trimSpaces s)).filter (fun tok => !tok.isEmpty)

private def splitFirstSpace (s : String) : String × String :=
  let s' := trimSpaces s
  let cs := s'.toList
  let cmd := cs.takeWhile (fun c => c != ' ' && c != '\t')
  let rest := (cs.dropWhile (fun c => c != ' ' && c != '\t')).dropWhile (fun c => c == ' ' || c == '\t')
  (String.ofList cmd, String.ofList rest)

private def parseNatStrict (s : String) : Option Nat :=
  if s.isEmpty then none else s.toNat?

private def parseU64 (s : String) : Option UInt64 :=
  match parseNatStrict s with
  | some n => if n < UInt64.size then some (UInt64.ofNat n) else none
  | none => none

private def parseU32 (s : String) : Option UInt32 :=
  match parseNatStrict s with
  | some n => if n < UInt32.size then some (UInt32.ofNat n) else none
  | none => none

private def parseU16 (s : String) : Option UInt16 :=
  match parseNatStrict s with
  | some n => if n < UInt16.size then some (UInt16.ofNat n) else none
  | none => none

private def parseU8 (s : String) : Option UInt8 :=
  match parseNatStrict s with
  | some n => if n < UInt8.size then some (UInt8.ofNat n) else none
  | none => none

private def parseCsvWith {α : Type} (f : String → Option α) (s : String) : Option (List α) :=
  let t := trimSpaces s
  if t.isEmpty then
    some []
  else
    let rec go : List String → Option (List α)
      | [] => some []
      | tok :: rest =>
        match f tok, go rest with
        | some v, some vs => some (v :: vs)
        | _, _ => none
    go (splitChar ',' t)

private def hexNibble (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

private def parseHexBytes (s : String) : Option (List UInt8) :=
  let rec go : List Char → Option (List UInt8)
    | [] => some []
    | [_] => none
    | hi :: lo :: rest =>
      match hexNibble hi, hexNibble lo, go rest with
      | some h, some l, some bs => some (UInt8.ofNat (h * 16 + l) :: bs)
      | _, _, _ => none
  go (trimSpaces s).toList

private def parseTaint (s : String) : Option RustTaint :=
  match parseU8 s with
  | some 0 => some .preMix
  | some 1 => some .clean
  | some 2 => some .quarantined
  | _ => none

private def parseSpendPolicy (s : String) : Option RustSpendPolicy :=
  match parseU8 s with
  | some 0 => some .strictSingleClean
  | some 1 => some .allowMultiClean
  | some 2 => some .explicitUrgentOverride
  | _ => none

private def parsePairU64 (s : String) : Option (UInt64 × UInt64) :=
  match splitChar ':' s with
  | [a, b] =>
    match parseU64 a, parseU64 b with
    | some x, some y => some (x, y)
    | _, _ => none
  | _ => none

private def runMppTrace (ops : List (UInt64 × UInt64)) : List String :=
  let rec go (used : List (UInt64 × UInt64)) (acc : List String) : List (UInt64 × UInt64) → List String
    | [] => acc.reverse
    | (gw, ph) :: rest =>
      let (ok, used') := rustMppGuardRecord used gw ph
      go used' ((if ok then "1" else "0") :: acc) rest
  go [] [] ops

private def runNonceTrace (ops : List String) : Option (List String) :=
  let rec go (st : RustNonceWal) (acc : List String) : List String → Option (List String)
    | [] => some acc.reverse
    | op :: rest =>
      if op == "A" then
        match rustNonceAlloc st with
        | .ok (id, st') => go st' (s!"A:{id}" :: acc) rest
        | .error _ => go st ("ERR" :: acc) rest
      else if op == "X" then
        let st' := rustNonceCrashReload st
        go st' (s!"X:{st'.walNextId}" :: acc) rest
      else
        match splitChar ':' op with
        | ["C", idS, msgS] =>
          match parseU64 idS, parseU64 msgS with
          | some id, some msg =>
            match rustNonceFsyncConsume st id msg with
            | .ok st' => go st' ("OK" :: acc) rest
            | .error _ => go st ("ERR" :: acc) rest
          | _, _ => none
        | _ => none
  go rustNonceInitial [] ops

private def runShrincsTrace (maxLeaves : UInt64) (ops : List String) : Option (List String) :=
  let rec go (st : RustShrincsWal) (acc : List String) : List String → Option (List String)
    | [] => some acc.reverse
    | op :: rest =>
      if op == "X" then
        let st' := rustShrincsCrashReload st
        let fBit : Nat := if st'.forsSpent then 1 else 0
        go st' (s!"X:{st'.walNextLeaf}:{fBit}" :: acc) rest
      else
        match splitChar ':' op with
        | ["S", msgS] =>
          match parseU64 msgS with
          | some msg =>
            match rustShrincsSignStateful st msg with
            | .ok (leaf, st') => go st' (s!"L:{leaf}" :: acc) rest
            | .error _ => go st ("ERR" :: acc) rest
          | none => none
        | ["F", msgS] =>
          match parseU64 msgS with
          | some msg =>
            match rustShrincsSignOnetimeFors st msg with
            | .ok st' => go st' ("OK" :: acc) rest
            | .error _ => go st ("ERR" :: acc) rest
          | none => none
        | _ => none
  go (rustShrincsInitial maxLeaves) [] ops

private def runGateSubmits (g : RustConnectorGate) (forfeits : List UInt64) :
    RustConnectorGate × List String :=
  let rec go (cur : RustConnectorGate) (acc : List String) : List UInt64 → RustConnectorGate × List String
    | [] => (cur, acc.reverse)
    | fid :: rest =>
      match rustConnectorSubmitForfeit cur fid with
      | .ok g' => go g' ("1" :: acc) rest
      | .error _ => go cur ("0" :: acc) rest
  go g [] forfeits

private def handleCommand (line : String) : String :=
  let (cmd, rest) := splitFirstSpace line
  match cmd with
  | "DENOM" =>
    match splitSpaces rest with
    | [amtS, maxS] =>
      match parseU64 amtS, parseNatStrict maxS with
      | some amt, some maxOut =>
        let (outs, residual) := rustPlanCanonicalDenoms amt maxOut
        if outs.isEmpty then
          s!"OK {residual}"
        else
          s!"OK {residual} {",".intercalate (outs.map toString)}"
      | _, _ => "ERR"
    | _ => "ERR"
  | "WAKEUP" =>
    match splitSpaces rest with
    | [prefS, usersS] =>
      match parseU16 prefS, parseU64 usersS with
      | some pref, some users =>
        let (bits, bucket) := rustAdaptiveWakeupBucket pref users
        s!"OK {bits} {bucket}"
      | _, _ => "ERR"
    | _ => "ERR"
  | "LN_SPEND" =>
    let (polS, taintS) := splitFirstSpace rest
    match parseSpendPolicy polS, parseCsvWith parseTaint taintS with
    | some pol, some taints =>
      s!"OK {if rustCheckLnSpendAllowed taints pol then 1 else 0}"
    | _, _ => "ERR"
  | "CHANGE_KEY" =>
    let (htlcS, keysS) := splitFirstSpace rest
    match parseU64 htlcS, parseCsvWith parseU64 keysS with
    | some htlcKey, some changeKeys =>
      s!"OK {if rustCheckFreshChangeKey htlcKey changeKeys then 1 else 0}"
    | _, _ => "ERR"
  | "MPP_TRACE" =>
    match parseCsvWith parsePairU64 rest with
    | some ops =>
      let res := runMppTrace ops
      if res.isEmpty then "OK" else s!"OK {",".intercalate res}"
    | none => "ERR"
  | "NONCE_TRACE" =>
    let ops :=
      let t := trimSpaces rest
      if t.isEmpty then [] else splitChar ',' t
    match runNonceTrace ops with
    | some res =>
      if res.isEmpty then "OK" else s!"OK {";".intercalate res}"
    | none => "ERR"
  | "SHRINCS_TRACE" =>
    let (maxS, opsS) := splitFirstSpace rest
    match parseU64 maxS with
    | some maxLeaves =>
      let ops :=
        let t := trimSpaces opsS
        if t.isEmpty then [] else splitChar ',' t
      match runShrincsTrace maxLeaves ops with
      | some res =>
        if res.isEmpty then "OK" else s!"OK {";".intercalate res}"
      | none => "ERR"
    | none => "ERR"
  | "GATE_TRACE" =>
    match splitChar '|' (trimSpaces rest) with
    | [inS, forfS] =>
      match parseCsvWith parseU64 inS, parseCsvWith parseU64 forfS with
      | some inputs, some forfeits =>
        match rustConnectorNew inputs with
        | .error _ => "OK NEW_ERR"
        | .ok g0 =>
          let (gFinal, subRes) := runGateSubmits g0 forfeits
          let subCsv := ",".intercalate subRes
          match rustConnectorEvaluatePreBroadcast gFinal with
          | .broadcastAuthorized => s!"OK SUB:{subCsv}|AUTH"
          | .preBroadcastBlameAbort culprits =>
            s!"OK SUB:{subCsv}|BLAME:{",".intercalate (culprits.map toString)}"
      | _, _ => "ERR"
    | _ => "ERR"
  | "KOALA_LIMB" =>
    match splitChar '|' (trimSpaces rest) with
    | [inLoS, inHiS, outLoS, outHiS, carryS] =>
      match parseCsvWith parseU64 inLoS,
            parseCsvWith parseU64 inHiS,
            parseCsvWith parseU64 outLoS,
            parseCsvWith parseU64 outHiS,
            parseU64 (trimSpaces carryS) with
      | some inLo, some inHi, some outLo, some outHi, some carry =>
        s!"OK {if rustKoala51BitLimbCheck inLo inHi outLo outHi carry then 1 else 0}"
      | _, _, _, _, _ => "ERR"
    | _ => "ERR"
  | "MERKLE_SWAP" =>
    match splitSpaces rest with
    | [curS, sibS, dirS] =>
      match parseU64 curS, parseU64 sibS, parseU64 dirS with
      | some cur, some sib, some dir =>
        match rustMerkleCondSwapFp cur sib dir with
        | .ok (l, r) => s!"OK {l} {r}"
        | .error _ => "ERR"
      | _, _, _ => "ERR"
    | _ => "ERR"
  | "BSHW" =>
    match parseHexBytes rest with
    | some bytes =>
      match rustCheckBshwHeader bytes with
      | .ok off => s!"OK {off}"
      | .error _ => "ERR"
    | none => "ERR"
  | "BSPQ" =>
    match parseHexBytes rest with
    | some bytes =>
      match rustCheckBspqHeader bytes with
      | .ok (prof, depth) => s!"OK {prof} {depth}"
      | .error _ => "ERR"
    | none => "ERR"
  | "VEC_LEN" =>
    match splitSpaces rest with
    | [cntS, elemS, remS] =>
      match parseU32 cntS, parseU64 elemS, parseU64 remS with
      | some cnt, some elemMin, some rem =>
        match rustCheckedVecLen cnt elemMin rem with
        | .ok n => s!"OK {n}"
        | .error _ => "ERR"
      | _, _, _ => "ERR"
    | _ => "ERR"
  | "PR1_REFRESH" =>
    match splitSpaces rest with
    | [amtS, maxS] =>
      match parseU64 amtS, parseNatStrict maxS with
      | some amountSat, some maxOutputs =>
        let (clean, qOpt) := rustPlanPr1StockRefresh amountSat maxOutputs
        let cleanCsv := ",".intercalate (clean.map toString)
        let qStr := match qOpt with | some q => toString q | none => "NONE"
        s!"OK {cleanCsv}|{qStr}"
      | _, _ => "ERR"
    | _ => "ERR"
  | "ARB_SEND" =>
    match splitSpaces rest with
    | [inS, amtS, maxS, polS] =>
      match parseU64 inS, parseU64 amtS, parseNatStrict maxS, parseU8 polS with
      | some totalIn, some amountSat, some maxOut, some polU8 =>
        let polOpt := match polU8 with
          | 0 => some RustArbitrarySendPolicy.exactWithQuarantinedChange
          | 1 => some RustArbitrarySendPolicy.phase2UnredeemedBurn
          | _ => none
        match polOpt with
        | some pol =>
          match rustPlanArbitraryBlindedSend totalIn amountSat maxOut pol with
          | none => "OK NONE"
          | some p =>
            let rc := ",".intercalate (p.recipClean.map toString)
            let rq := match p.recipQuarantined with | some q => toString q | none => "NONE"
            let cc := ",".intercalate (p.changeClean.map toString)
            let cq := match p.changeQuarantined with | some q => toString q | none => "NONE"
            s!"OK {rc}|{rq}|{cc}|{cq}|{p.phase2UnredeemedBurnSat}"
        | none => "ERR"
      | _, _, _, _ => "ERR"
    | _ => "ERR"
  | "MOD500_PAIRS" =>
    let trimmed := trimSpaces rest
    if trimmed.isEmpty then
      "OK 0"
    else
      match parseCsvWith parseU64 trimmed with
      | some outs => s!"OK {rustCountMod500ComplementPairs outs}"
      | none => "ERR"
  | _ => "ERR"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat do
    let raw ← stdin.getLine
    if raw.isEmpty then
      break
    let cleaned := trimSpaces (stripLineEnd raw)
    if !cleaned.isEmpty then
      stdout.putStrLn (handleCommand cleaned)
      stdout.flush
