use ark_shield_core::simulator::{
    format_sim_comparison_table, run_full_comparative_500_user_suite, SimConfig,
};

fn main() {
    println!("Running Bark-Shield 500-User Adversarial Simulator (Scenario A: Uncompromised Tor, 0% Tor e2e)...\n");
    let cfg_clean_tor = SimConfig {
        tor_e2e_link_prob: 0.00,
        real_zk_sample_proofs: 2,
        ..SimConfig::default()
    };
    let reports_a = run_full_comparative_500_user_suite(&cfg_clean_tor);
    println!("{}", format_sim_comparison_table(&reports_a));

    println!("\nRunning Bark-Shield 500-User Adversarial Simulator (Scenario B: 10% Adversarial Tor Bandwidth -> 1% Tor e2e)...\n");
    let cfg_adv_tor = SimConfig {
        tor_e2e_link_prob: 0.01,
        real_zk_sample_proofs: 0, // already anchored in Scenario A
        ..SimConfig::default()
    };
    let reports_b = run_full_comparative_500_user_suite(&cfg_adv_tor);
    println!("{}", format_sim_comparison_table(&reports_b));
}
