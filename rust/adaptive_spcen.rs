// SPDX-FileCopyrightText: 2026 Collectif LICHEN
// SPDX-License-Identifier: AGPL-3.0-or-later
//! Opérateur `adaptive_spcen` : sPCEN adaptatif strictement causal en $O(F)$ par trame, `0 unsafe`.
//!
//! Inspiré de `docs/adaptive_spcen` et `crates/radiko-lang/examples/adaptive_spcen.radiko`.

const S_MIN: f64 = 0.008;
const S_MID: f64 = 0.04;
const S_MAX: f64 = 0.35;
const ALPHA_MIN: f64 = 0.72;
const ALPHA_MAX: f64 = 1.00;
const ETA_S_DOWN: f64 = 0.70;
const ETA_S_UP: f64 = 0.15;
const TONAL_THR: f64 = 0.25;
const EPS_DEFAULT: f64 = 1.0e-6;

/// Paramètres de l'opérateur causal `adaptive_spcen`.
#[derive(Clone, Copy, Debug)]
pub struct AdaptiveSpcenParams {
    pub delta: f64,
    pub r: f64,
    pub eps: f64,
}

impl Default for AdaptiveSpcenParams {
    fn default() -> Self {
        Self {
            delta: 2.0,
            r: 0.5,
            eps: EPS_DEFAULT,
        }
    }
}

impl AdaptiveSpcenParams {
    pub fn new(delta: f64, r: f64, eps: f64) -> Result<Self, String> {
        if !delta.is_finite() || delta < 0.0 {
            return Err("delta doit être fini et >= 0.".to_string());
        }
        if !r.is_finite() || r <= 0.0 || r > 1.0 {
            return Err("r doit être fini dans (0, 1].".to_string());
        }
        if !eps.is_finite() || eps <= 0.0 {
            return Err("eps doit être fini et > 0.".to_string());
        }
        Ok(Self { delta, r, eps })
    }
}

/// Résultat de `adaptive_spcen` : matrice aplatie `(n_frames, n_bands)` + état final.
pub struct AdaptiveSpcenResult {
    pub output: Vec<f64>,
    pub m_final: Vec<f64>,
    pub s_final: Vec<f64>,
}

#[inline]
fn tonal_prominence(e_band: f64, floor_band: f64, eps: f64) -> f64 {
    if e_band <= floor_band {
        return 0.0;
    }
    let diff = e_band - floor_band;
    let denom = e_band + floor_band + eps;
    (diff / denom).clamp(0.0, 1.0)
}

#[inline]
fn sweep_flux(e_cur: f64, e_prev: f64, eps: f64) -> f64 {
    let diff = (e_cur - e_prev).abs();
    let denom = e_cur + e_prev + eps;
    (diff / denom).clamp(0.0, 1.0)
}

#[inline]
fn harmonic_prob(tonal: f64, flux: f64) -> f64 {
    if tonal <= TONAL_THR {
        return 0.0;
    }
    let raw_h = (tonal - TONAL_THR) / (1.0 - TONAL_THR);
    (raw_h * (0.75 + 0.50 * flux)).clamp(0.0, 1.0)
}

/// Peigne harmonique multi-partiels sur une trame fréquentielle (`[0.0, 1.0]`).
///
/// Évalue la cohérence tonale des partiels $k \cdot (f + 1) - 1$ pour $k = 1 \dots n\_harmonics$
/// avec pondération $1 / k$. Retourne `0.0` si `n_harmonics == 0`, `f >= frame.len()`,
/// ou si aucun partiel ne dépasse le seuil tonal.
pub fn harmonic_comb_prob(frame: &[f64], f: usize, n_harmonics: usize, eps: f64) -> f64 {
    let n = frame.len();
    if n == 0 || f >= n || n_harmonics == 0 {
        return 0.0;
    }
    let f0_1based = f + 1;
    let mut weighted_sum = 0.0_f64;
    let mut weight_total = 0.0_f64;
    let mut active_partials = 0_usize;

    for k in 1..=n_harmonics {
        let idx = k * f0_1based - 1;
        if idx >= n {
            break;
        }
        let floor = local_floor_5(frame, idx);
        let tonal = tonal_prominence(frame[idx], floor, eps);
        let w = 1.0 / (k as f64);
        weight_total += w;
        if tonal > TONAL_THR {
            let norm_t = (tonal - TONAL_THR) / (1.0 - TONAL_THR);
            weighted_sum += w * norm_t;
            active_partials += 1;
        }
    }

    if weight_total <= 0.0 || active_partials < 2 {
        return 0.0;
    }
    ((weighted_sum / weight_total) * 1.15).clamp(0.0, 1.0)
}

#[inline]
fn local_floor_5(frame: &[f64], f: usize) -> f64 {
    let n = frame.len();
    if n <= 1 {
        return frame[f];
    }
    let start = f.saturating_sub(2);
    let end = (f + 2).min(n - 1);
    let mut min_val = f64::INFINITY;
    for (idx, &val) in frame.iter().enumerate().take(end + 1).skip(start) {
        if idx != f && val < min_val {
            min_val = val;
        }
    }
    if min_val.is_finite() {
        min_val
    } else {
        frame[f]
    }
}

/// Opérateur `adaptive_spcen` strictement causal en $O(F)$ par trame, `0 unsafe`.
///
/// `energy` : matrice row-major `(n_frames, n_bands)` d'énergies >= 0.
pub fn adaptive_spcen(
    energy: &[f64],
    n_frames: usize,
    n_bands: usize,
    params: AdaptiveSpcenParams,
) -> Result<AdaptiveSpcenResult, String> {
    if n_frames == 0 || n_bands == 0 {
        return Err("n_frames et n_bands doivent être > 0.".to_string());
    }
    let expected = n_frames
        .checked_mul(n_bands)
        .ok_or_else(|| "Débordement de dimensions n_frames * n_bands.".to_string())?;
    if energy.len() != expected {
        return Err(format!(
            "Taille energy incohérente : {} != {}x{}.",
            energy.len(),
            n_frames,
            n_bands
        ));
    }
    if energy.iter().any(|&v| !v.is_finite() || v < 0.0) {
        return Err("energy doit contenir uniquement des valeurs finies >= 0.".to_string());
    }

    let mut output = vec![0.0_f64; expected];
    let mut m_state = energy[..n_bands].to_vec();
    let mut e_prev = energy[..n_bands].to_vec();
    let mut s_state = vec![S_MID; n_bands];
    let delta_r = params.delta.powf(params.r);

    for t in 0..n_frames {
        let row_offset = t * n_bands;
        let frame = &energy[row_offset..row_offset + n_bands];
        let out_row = &mut output[row_offset..row_offset + n_bands];

        for f in 0..n_bands {
            let e_cur = frame[f];
            let floor = local_floor_5(frame, f);
            let tonal = tonal_prominence(e_cur, floor, params.eps);
            let flux = sweep_flux(e_cur, e_prev[f], params.eps);
            let comb = harmonic_comb_prob(frame, f, 4, params.eps);
            let base_h = harmonic_prob(tonal, flux);
            let h_prob = (base_h + 0.35 * comb * (1.0 - base_h)).clamp(0.0, 1.0);

            let s_target = if t < 10 {
                S_MAX
            } else {
                (S_MIN + (1.0 - h_prob) * (S_MID - S_MIN) + (1.0 - h_prob) * flux * (S_MAX - S_MID))
                    .clamp(S_MIN, S_MAX)
            };
            let eta_s = if s_target < s_state[f] {
                ETA_S_DOWN
            } else {
                ETA_S_UP
            };
            let s_t = (1.0 - eta_s) * s_state[f] + eta_s * s_target;
            s_state[f] = s_t;

            let alpha_t = (ALPHA_MIN + (1.0 - h_prob) * (ALPHA_MAX - ALPHA_MIN))
                .clamp(ALPHA_MIN, ALPHA_MAX);

            let m_t = (1.0 - s_t) * m_state[f] + s_t * e_cur;
            m_state[f] = m_t;

            let agc = e_cur / (m_t + params.eps).powf(alpha_t);
            out_row[f] = (agc + params.delta).powf(params.r) - delta_r;
            e_prev[f] = e_cur;
        }
    }

    Ok(AdaptiveSpcenResult {
        output,
        m_final: m_state,
        s_final: s_state,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_adaptive_spcen_causality_and_shape() {
        let n_frames = 12;
        let n_bands = 8;
        let mut energy = vec![0.1_f64; n_frames * n_bands];
        for t in 0..n_frames {
            energy[t * n_bands + 3] = 2.5;
        }

        let params = AdaptiveSpcenParams::default();
        let res1 = adaptive_spcen(&energy, n_frames, n_bands, params).expect("adaptive_spcen");
        assert_eq!(res1.output.len(), n_frames * n_bands);
        assert!(res1.output.iter().all(|v| v.is_finite() && *v >= 0.0));

        // Perturbation future à t >= 6 ne doit pas affecter t < 6 (causalité stricte).
        let mut energy_future = energy.clone();
        for t in 6..n_frames {
            for f in 0..n_bands {
                energy_future[t * n_bands + f] = 50.0;
            }
        }
        let res2 =
            adaptive_spcen(&energy_future, n_frames, n_bands, params).expect("adaptive_spcen");
        for i in 0..(6 * n_bands) {
            assert!(
                (res1.output[i] - res2.output[i]).abs() < 1e-12,
                "Fuite non causale à l'index {i}"
            );
        }
    }

    #[test]
    fn test_adaptive_spcen_harmonic_vs_nonstationary() {
        let n_frames = 20;
        let n_bands = 8;
        let mut energy = vec![0.05_f64; n_frames * n_bands];
        for t in 0..n_frames {
            // Bande 3 : pic tonal soutenu
            energy[t * n_bands + 3] = 4.0;
            // Bande 6 : saut non-stationnaire tardif
            if t >= 15 {
                energy[t * n_bands + 6] = 4.0;
            }
        }
        let res = adaptive_spcen(&energy, n_frames, n_bands, AdaptiveSpcenParams::default())
            .expect("adaptive_spcen");
        assert!(
            res.s_final[3] < res.s_final[6],
            "Le pôle tonal ({}) devrait être plus lent que le saut non-stationnaire ({})",
            res.s_final[3],
            res.s_final[6]
        );
    }

    #[test]
    fn test_harmonic_comb_prob_multiparts_vs_isolated_peak() {
        let mut harmonic_frame = vec![0.05_f64; 24];
        // f = 2 -> f0_1based = 3 -> partiels aux indices 2, 5, 8, 11
        harmonic_frame[2] = 4.0;
        harmonic_frame[5] = 3.0;
        harmonic_frame[8] = 2.0;
        harmonic_frame[11] = 1.5;

        let mut isolated_frame = vec![0.05_f64; 24];
        isolated_frame[2] = 4.0;

        let p_harm = harmonic_comb_prob(&harmonic_frame, 2, 4, EPS_DEFAULT);
        let p_iso = harmonic_comb_prob(&isolated_frame, 2, 4, EPS_DEFAULT);
        let p_flat = harmonic_comb_prob(&vec![0.05_f64; 24], 2, 4, EPS_DEFAULT);

        assert!((0.0..=1.0).contains(&p_harm));
        assert!((0.0..=1.0).contains(&p_iso));
        assert_eq!(p_flat, 0.0);
        assert!(
            p_harm > p_iso,
            "Le peigne harmonique multi-partiels ({p_harm}) doit dépasser le pic isolé ({p_iso})"
        );
    }

    #[test]
    fn test_adaptive_spcen_coupled_harmonic_comb_slows_pole() {
        let n_frames = 20;
        let n_bands = 24;
        // Cas 1 : série harmonique sur f=2 (indices 2, 5, 8, 11)
        let mut energy_harm = vec![0.05_f64; n_frames * n_bands];
        // Cas 2 : pic isolé sur f=2
        let mut energy_iso = vec![0.05_f64; n_frames * n_bands];
        for t in 0..n_frames {
            let row = t * n_bands;
            energy_harm[row + 2] = 4.0;
            energy_harm[row + 5] = 3.0;
            energy_harm[row + 8] = 2.0;
            energy_harm[row + 11] = 1.5;

            energy_iso[row + 2] = 4.0;
        }
        let params = AdaptiveSpcenParams::default();
        let res_harm = adaptive_spcen(&energy_harm, n_frames, n_bands, params).expect("harm");
        let res_iso = adaptive_spcen(&energy_iso, n_frames, n_bands, params).expect("iso");
        assert!(
            res_harm.s_final[2] < res_iso.s_final[2],
            "Le couplage peigne harmonique ({}) doit ralentir davantage le pôle que le pic isolé ({})",
            res_harm.s_final[2],
            res_iso.s_final[2]
        );
    }

    fn run_adaptive_spcen_stress(n_iters: usize) {
        let params = AdaptiveSpcenParams::default();
        let n_frames = 12;
        let n_bands = 16;
        let mut seed: u64 = 0x5EED_CAFE_1000_0001;

        for iter in 0..n_iters {
            let mut energy = vec![0.0_f64; n_frames * n_bands];
            let regime = iter % 7;

            match regime {
                // E = 0 partout
                0 => {}
                // E = 1e6 partout
                1 => energy.fill(1e6),
                // NaN / +Inf / -Inf injectés
                2 => {
                    for (idx, v) in energy.iter_mut().enumerate() {
                        *v = match (idx + iter) % 5 {
                            0 => f64::NAN,
                            1 => f64::INFINITY,
                            2 => f64::NEG_INFINITY,
                            3 => 1e6,
                            _ => 0.0,
                        };
                    }
                }
                // Sauts +18 dB (x63.0957) et +30 dB (x1000)
                3 => {
                    let jump = if iter % 2 == 0 { 63.095734448 } else { 1000.0 };
                    for t in 0..n_frames {
                        let val = if t < n_frames / 2 { 0.05 } else { 0.05 * jump };
                        for b in 0..n_bands {
                            energy[t * n_bands + b] = val;
                        }
                    }
                }
                // Clics large bande
                4 => {
                    energy.fill(1e-3);
                    let click_t = iter % n_frames;
                    for b in 0..n_bands {
                        energy[click_t * n_bands + b] = 5e4;
                    }
                }
                // Balayages FM rapides
                5 => {
                    energy.fill(0.01);
                    for t in 0..n_frames {
                        let center = (t * 3 + iter) % n_bands;
                        energy[t * n_bands + center] = 250.0;
                    }
                }
                // Aléatoire déterministe mixte
                _ => {
                    for v in &mut energy {
                        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                        let u = ((seed >> 11) as f64) / ((1u64 << 53) as f64);
                        *v = u * 1e4;
                    }
                }
            }

            let outcome = adaptive_spcen(&energy, n_frames, n_bands, params);
            if regime == 2 {
                assert!(
                    outcome.is_err(),
                    "NaN/Inf doit être rejeté proprement à l'itération {iter}"
                );
                continue;
            }
            let res = outcome.expect("adaptive_spcen doit réussir sur les entrées finies >= 0");

            assert_eq!(res.output.len(), n_frames * n_bands);
            assert_eq!(res.s_final.len(), n_bands);
            assert_eq!(res.m_final.len(), n_bands);

            for &y in &res.output {
                assert!(y.is_finite(), "Y non fini à l'itération {iter}: {y}");
                assert!(
                    (0.0..=1e6).contains(&y),
                    "Y hors bornes [0, 1e6] à l'itération {iter}: {y}"
                );
            }

            for &s in &res.s_final {
                assert!(s.is_finite(), "s non fini à l'itération {iter}: {s}");
                assert!(
                    (0.008..=0.35).contains(&s),
                    "s hors bornes [0.008, 0.35] à l'itération {iter}: {s}"
                );
                let alpha = (1.0 - s).clamp(0.72, 0.98);
                assert!((0.72..=0.98).contains(&alpha));
            }

            // Vérification ponctuelle de causalité stricte
            if iter % 100 == 0 {
                let mut energy_future = energy.clone();
                let split = n_frames / 2;
                for v in &mut energy_future[split * n_bands..] {
                    *v = 9.9e5;
                }
                let res_fut = adaptive_spcen(&energy_future, n_frames, n_bands, params)
                    .expect("causalité future");
                for i in 0..(split * n_bands) {
                    let a = res.output[i];
                    let b = res_fut.output[i];
                    assert!(
                        (a - b).abs() <= 1e-12,
                        "Violation de causalité à l'itération {iter}, idx {i}: {a} vs {b}"
                    );
                }
            }
        }
    }

    #[test]
    fn stress_10000_adaptive_spcen() {
        run_adaptive_spcen_stress(10_000);
    }

    #[test]
    fn stress_100000_adaptive_spcen() {
        run_adaptive_spcen_stress(100_000);
    }
}
