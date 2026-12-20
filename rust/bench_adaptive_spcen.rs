// SPDX-FileCopyrightText: 2026 Collectif LICHEN
// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real-time factor (RTF) benchmark and (w, tau_h) ablation for adaptive sPCEN.

use lichen_dsp::adaptive_spcen::{adaptive_spcen, AdaptiveSpcenParams};
use std::hint::black_box;
use std::time::Instant;

const S_MIN: f64 = 0.008;
const S_MID: f64 = 0.04;
const S_MAX: f64 = 0.35;
const ALPHA_MIN: f64 = 0.72;
const ALPHA_MAX: f64 = 0.98;
const ETA_S_DOWN: f64 = 0.70;
const ETA_S_UP: f64 = 0.15;

fn lcg_next(state: &mut u64) -> f64 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    let bits = (*state >> 11) as f64 / ((1u64 << 53) as f64);
    bits.max(1e-12)
}

fn generate_scene(n_frames: usize, n_bands: usize, seed: u64) -> (Vec<f64>, Vec<bool>) {
    let mut rng = seed;
    let mut energy = vec![0.0_f64; n_frames * n_bands];
    let mut labels = vec![false; n_frames];

    for t in 0..n_frames {
        let burst = if (120..=220).contains(&t) { 63.0957 } else { 1.0 }; // +18 dB
        for f in 0..n_bands {
            let pink = 1.0 / (1.0 + f as f64 * 0.15);
            let jitter = 0.7 + 0.6 * lcg_next(&mut rng);
            energy[t * n_bands + f] = pink * burst * jitter;
        }
    }

    // Three rapid FM sweeps with 2nd harmonic
    let sweeps = [(40usize, 85usize, 6.0f64, 18.0f64), (150, 195, 8.0, 20.0), (260, 320, 5.0, 17.0)];
    for &(t0, t1, f0, f1) in &sweeps {
        for t in t0..=t1 {
            if t < n_frames {
                labels[t] = true;
                let u = (t - t0) as f64 / ((t1 - t0) as f64);
                let fc = f0 + u * (f1 - f0);
                for f in 0..n_bands {
                    let d1 = (f as f64 - fc).abs();
                    let d2 = (f as f64 - 2.0 * fc).abs();
                    let g1 = (-0.5 * (d1 / 0.85).powi(2)).exp();
                    let g2 = 0.5 * (-0.5 * (d2 / 0.85).powi(2)).exp();
                    energy[t * n_bands + f] += 18.0 * (g1 + g2);
                }
            }
        }
    }

    (energy, labels)
}

fn static_pcen(energy: &[f64], n_frames: usize, n_bands: usize, s: f64, alpha: f64, delta: f64, r: f64, eps: f64) -> Vec<f64> {
    let mut out = vec![0.0_f64; n_frames * n_bands];
    let mut m = energy[..n_bands].to_vec();
    let delta_r = delta.powf(r);
    for t in 0..n_frames {
        let off = t * n_bands;
        for f in 0..n_bands {
            let e = energy[off + f];
            m[f] = (1.0 - s) * m[f] + s * e;
            let agc = e / (m[f] + eps).powf(alpha);
            out[off + f] = (agc + delta).powf(r) - delta_r;
        }
    }
    out
}

fn fixed_multiscale_spcen(energy: &[f64], n_frames: usize, n_bands: usize, delta: f64, r: f64, eps: f64) -> Vec<f64> {
    let poles = [S_MIN, S_MID, S_MAX];
    let mut out = vec![0.0_f64; n_frames * n_bands];
    let mut m = [energy[..n_bands].to_vec(), energy[..n_bands].to_vec(), energy[..n_bands].to_vec()];
    let delta_r = delta.powf(r);
    for t in 0..n_frames {
        let off = t * n_bands;
        for f in 0..n_bands {
            let e = energy[off + f];
            let mut acc = 0.0;
            for k in 0..3 {
                m[k][f] = (1.0 - poles[k]) * m[k][f] + poles[k] * e;
                let agc = e / (m[k][f] + eps).powf(0.90);
                acc += (agc + delta).powf(r) - delta_r;
            }
            out[off + f] = acc / 3.0;
        }
    }
    out
}

fn adaptive_spcen_custom(energy: &[f64], n_frames: usize, n_bands: usize, w: usize, tau_h: f64) -> Vec<f64> {
    let eps = 1.0e-6;
    let delta: f64 = 2.0;
    let r: f64 = 0.5;
    let delta_r = delta.powf(r);
    let mut out = vec![0.0_f64; n_frames * n_bands];
    let mut m_state = energy[..n_bands].to_vec();
    let mut e_prev = energy[..n_bands].to_vec();
    let mut s_state = vec![S_MID; n_bands];

    for t in 0..n_frames {
        let off = t * n_bands;
        let frame = &energy[off..off + n_bands];
        for f in 0..n_bands {
            let e_cur = frame[f];
            let start = f.saturating_sub(w);
            let end = (f + w).min(n_bands - 1);
            let mut min_val = f64::INFINITY;
            for idx in start..=end {
                if idx != f && frame[idx] < min_val {
                    min_val = frame[idx];
                }
            }
            let floor = if min_val.is_finite() { min_val } else { e_cur };
            let tonal = if e_cur <= floor { 0.0 } else { ((e_cur - floor) / (e_cur + floor + eps)).clamp(0.0, 1.0) };
            let flux = ((e_cur - e_prev[f]).abs() / (e_cur + e_prev[f] + eps)).clamp(0.0, 1.0);
            let h_prob = if tonal <= tau_h {
                0.0
            } else {
                (((tonal - tau_h) / (1.0 - tau_h)) * (0.75 + 0.50 * flux)).clamp(0.0, 1.0)
            };
            let s_target = (S_MIN + (1.0 - h_prob) * (S_MID - S_MIN) + (1.0 - h_prob) * flux * (S_MAX - S_MID)).clamp(S_MIN, S_MAX);
            let eta_s = if s_target < s_state[f] { ETA_S_DOWN } else { ETA_S_UP };
            let s_t = (1.0 - eta_s) * s_state[f] + eta_s * s_target;
            s_state[f] = s_t;
            let alpha_t = (ALPHA_MIN + (1.0 - h_prob) * (ALPHA_MAX - ALPHA_MIN)).clamp(ALPHA_MIN, ALPHA_MAX);
            let m_t = (1.0 - s_t) * m_state[f] + s_t * e_cur;
            m_state[f] = m_t;
            let agc = e_cur / (m_t + eps).powf(alpha_t);
            out[off + f] = (agc + delta).powf(r) - delta_r;
            e_prev[f] = e_cur;
        }
    }
    out
}

fn calibrate_threshold(out: &[f64], labels: &[bool], n_frames: usize, n_bands: usize) -> f64 {
    let mut bg_scores = Vec::new();
    for t in 0..n_frames {
        if !labels[t] {
            let off = t * n_bands;
            let mut mx = 0.0_f64;
            for f in 0..n_bands {
                mx = mx.max(out[off + f]);
            }
            bg_scores.push(mx);
        }
    }
    bg_scores.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let thr_idx = ((bg_scores.len() as f64) * 0.98).floor() as usize;
    bg_scores[thr_idx.min(bg_scores.len() - 1)]
}

fn eval_metrics(out: &[f64], labels: &[bool], n_frames: usize, n_bands: usize, thr: f64) -> (f64, f64, f64, f64) {
    let mut frame_scores = vec![0.0_f64; n_frames];
    for t in 0..n_frames {
        let off = t * n_bands;
        let mut mx = 0.0_f64;
        for f in 0..n_bands {
            mx = mx.max(out[off + f]);
        }
        frame_scores[t] = mx;
    }
    let mut bg_scores = Vec::new();
    let mut sig_scores = Vec::new();
    for (t, &sc) in frame_scores.iter().enumerate() {
        if labels[t] { sig_scores.push(sc); } else { bg_scores.push(sc); }
    }
    let mu_bg = bg_scores.iter().sum::<f64>() / bg_scores.len() as f64;
    let var_bg = bg_scores.iter().map(|&x| (x - mu_bg).powi(2)).sum::<f64>() / bg_scores.len() as f64;
    let std_bg = var_bg.sqrt().max(1e-9);
    let mu_sig = sig_scores.iter().sum::<f64>() / sig_scores.len() as f64;
    let d_prime = (mu_sig - mu_bg) / std_bg;

    let tp = sig_scores.iter().filter(|&&x| x > thr).count() as f64;
    let fp = bg_scores.iter().filter(|&&x| x > thr).count() as f64;
    let fn_ = sig_scores.len() as f64 - tp;
    let f1 = if 2.0 * tp + fp + fn_ > 0.0 { 2.0 * tp / (2.0 * tp + fp + fn_) } else { 0.0 };
    (d_prime, f1, mu_bg, std_bg)
}

fn bench_rtf<F: FnMut() -> Vec<f64>>(mut f: F, audio_sec: f64, runs: usize) -> (f64, f64) {
    for _ in 0..3 {
        black_box(f());
    }
    let mut rtfs = Vec::with_capacity(runs);
    for _ in 0..runs {
        let t0 = Instant::now();
        let res = f();
        black_box(res);
        let dt = t0.elapsed().as_secs_f64();
        rtfs.push(dt / audio_sec);
    }
    let mean = rtfs.iter().sum::<f64>() / runs as f64;
    let var = rtfs.iter().map(|&x| (x - mean).powi(2)).sum::<f64>() / runs as f64;
    (mean, var.sqrt())
}

fn main() {
    // 1. RTF Benchmark: sr = 16000 Hz, hop_length = 160 (10 ms/frame), F = 40 bands, T = 10000 frames (100 s)
    let n_frames_rtf = 10_000;
    let n_bands = 40;
    let audio_sec = n_frames_rtf as f64 * 0.010; // 100.0 s
    let (energy_rtf, _) = generate_scene(n_frames_rtf, n_bands, 42);
    let params = AdaptiveSpcenParams::default();

    let (rtf_slow, std_slow) = bench_rtf(|| static_pcen(&energy_rtf, n_frames_rtf, n_bands, S_MIN, 0.98, 2.0, 0.5, 1e-6), audio_sec, 20);
    let (rtf_mid, std_mid) = bench_rtf(|| static_pcen(&energy_rtf, n_frames_rtf, n_bands, 0.08, 0.98, 2.0, 0.5, 1e-6), audio_sec, 20);
    let (rtf_fast, std_fast) = bench_rtf(|| static_pcen(&energy_rtf, n_frames_rtf, n_bands, S_MAX, 0.98, 2.0, 0.5, 1e-6), audio_sec, 20);
    let (rtf_ms, std_ms) = bench_rtf(|| fixed_multiscale_spcen(&energy_rtf, n_frames_rtf, n_bands, 2.0, 0.5, 1e-6), audio_sec, 20);
    let (rtf_ad, std_ad) = bench_rtf(|| adaptive_spcen(&energy_rtf, n_frames_rtf, n_bands, params).unwrap().output, audio_sec, 20);

    println!("=== CPU RTF BENCHMARK (T={}, F={}, audio={}s, 20 runs) ===", n_frames_rtf, n_bands, audio_sec);
    println!("Static Slow (s=0.008) : RTF = {:.5} +/- {:.5}", rtf_slow, std_slow);
    println!("Static Mid  (s=0.08)  : RTF = {:.5} +/- {:.5}", rtf_mid, std_mid);
    println!("Static Fast (s=0.35)  : RTF = {:.5} +/- {:.5}", rtf_fast, std_fast);
    println!("Fixed Multi-Scale     : RTF = {:.5} +/- {:.5}", rtf_ms, std_ms);
    println!("Adaptive sPCEN        : RTF = {:.5} +/- {:.5}", rtf_ad, std_ad);

    // 2. Ablation on w and tau_h (10 seeds, T = 400, F = 40, threshold calibrated on disjoint validation scene)
    println!("\n=== ABLATION (w, tau_h) over 10 seeds (T=400, F=40, disjoint val thr) ===");
    for &w in &[1usize, 2, 3, 5] {
        for &tau_h in &[0.15f64, 0.25, 0.35, 0.50] {
            let mut dp_sum = 0.0;
            let mut f1_sum = 0.0;
            let mut mu_sum = 0.0;
            let mut sg_sum = 0.0;
            for seed in 1..=10u64 {
                let (en_val, lbl_val) = generate_scene(400, 40, seed * 101 + 10_000);
                let out_val = adaptive_spcen_custom(&en_val, 400, 40, w, tau_h);
                let thr = calibrate_threshold(&out_val, &lbl_val, 400, 40);

                let (en, lbl) = generate_scene(400, 40, seed * 101);
                let out = adaptive_spcen_custom(&en, 400, 40, w, tau_h);
                let (dp, f1, mu, sg) = eval_metrics(&out, &lbl, 400, 40, thr);
                dp_sum += dp;
                f1_sum += f1;
                mu_sum += mu;
                sg_sum += sg;
            }
            println!(
                "w={} tau_h={:.2} | d'={:.2} | F1={:.3} | mu_bg={:.3} | sigma_bg={:.3}",
                w, tau_h, dp_sum / 10.0, f1_sum / 10.0, mu_sum / 10.0, sg_sum / 10.0
            );
        }
    }
}
