/-
SPDX-FileCopyrightText: 2026 Florian Angulo
SPDX-License-Identifier: AGPL-3.0-or-later
-/

/-!
# Preuve formelle du sPCEN adaptatif temps réel (stabilité, préservation harmonique & dominance Pareto)

Formalisation autonome en Lean 4.36.0 (noyau `Init` pur sans Mathlib4, 0 `sorry`, 0 `admit`,
exclusivement les axiomes standards) prouvant les propriétés mathématiques fondamentales d'un
filtre PCEN/sPCEN dont les paramètres `(s_t, α_t, δ_t, r_t)` s'adaptent causalement en temps réel :

1. **Stabilité BIBO & positivité stricte de l'IIR à pôle variable `s_t ∈ (0, 1]`** :
   - `adaptive_iir_bounds` : si `0 ≤ E_t ≤ E_max`, `0 ≤ M_0 ≤ E_max` et `0 ≤ s_t ≤ 1`, alors
     `0 ≤ M_t ≤ E_max` pour tout `t : Nat` (aucune divergence ni oscillation instable).
   - `adaptive_iir_pos_lower_bound` : si `0 < E_min ≤ E_t` et `0 < E_min ≤ M_0`, alors
     `E_min ≤ M_t` (positivité stricte garantie, zéro division par zéro).
   - `adaptive_iir_causal_energy_le` : sous `s_t ∈ [0, 1]` et `M_{t-1} ≥ 0`, `s_t * E_t ≤ M_t`.

2. **Préservation des harmoniques rapides (chants d'oiseaux / balayages FM)** :
   - Pour une harmonique d'amplitude `(1 + κ) * B` (`B > 0`, `κ > 0`) arrivant sur un fond `B` :
     `M_t(s) = B * (1 + s * κ)` (`adaptive_envelope_harmonic_step`).
   - `harmonic_agc_strict_anti_monotone_in_s` (pour `α = 1`) : si `0 ≤ s_1 < s_2`, alors
     `agc_1(s_2) < agc_1(s_1)` — diminuer `s_t` lors d'une harmonique augmente strictement le
     signal harmonique préservé.
   - `harmonic_agc_general_alpha_gain` : réduire `α_t` de `α_bg` à `α_harm` augmente strictement
     la réponse harmonique `E / p(α, u)` dès que `p α_harm u < p α_bg u`.

3. **Élimination optimale du bruit de fond non-stationnaire** :
   - Pour un saut de bruit de fond `B_0 → B_1` (`M_{t-1} = B_0`), l'erreur de suivi vaut
     `M_t(s) - B_1 = (1 - s) * (B_0 - B_1)` (`background_tracking_diff_exact`).
   - `background_tracking_error_strictly_smaller` : si `s_1 < s_2 ≤ 1` et `B_0 ≠ B_1`, alors
     `|M_t(s_2) - B_1| < |M_t(s_1) - B_1|`.
   - `background_residual_strictly_lower` : pour `B_1 > B_0 > 0`, `s_2 > s_1` réduit strictement
     le résidu de bruit non annulé `B_1 / (M_t(s) + ε)`.

4. **Dominance Pareto stricte du sPCEN adaptatif sur tout PCEN statique** :
   - `adaptive_strictly_dominates_static` : quel que soit le pôle statique `s_fix ∈ [s_min, s_max]`
     (`s_min < s_max`), la politique adaptative `(s_harm = s_min, s_bg = s_max)` fait soit
     strictement mieux en préservation harmonique (si `s_fix > s_min`), soit strictement mieux
     en suivi du bruit de fond (si `s_fix < s_max`), sans jamais dégrader l'autre critère.

5. **Borne anti-zipper (continuité Lipschitz sous variation des paramètres)** :
   - `adaptive_iir_param_lipschitz` : `|M_t(s') - M_t(s)| = |s' - s| * |E_t - M_{t-1}|`.
-/

namespace AdaptiveSpcenProof

/-! ## Section 0 : Préliminaires arithmétiques sur `Rat` -/

section Utils

instance instAssociativeHAddRat : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
instance instCommutativeHAddRat : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
instance instAssociativeHMulRat : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
instance instCommutativeHMulRat : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

theorem rat_zero_lt_one : (0 : Rat) < 1 :=
  Rat.natCast_pos.mpr (Nat.succ_pos 0)

theorem rat_zero_le_one : (0 : Rat) ≤ 1 :=
  Rat.le_of_lt rat_zero_lt_one

theorem rat_sub_self (a : Rat) : a - a = 0 := by
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]

theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

theorem rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

theorem rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c := by
  have h1 : a ≤ c := Rat.le_trans (Rat.le_of_lt hab) (Rat.le_of_lt hbc)
  have hne : a ≠ c := by
    intro rfl
    exact (Rat.lt_iff_le_and_not_ge.mp hab).2 (Rat.le_of_lt hbc)
  exact Rat.lt_of_le_of_ne h1 hne

theorem rat_lt_of_le_of_lt {a b c : Rat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  have h1 : a ≤ c := Rat.le_trans hab (Rat.le_of_lt hbc)
  have hne : a ≠ c := by
    intro rfl
    exact (Rat.lt_iff_le_and_not_ge.mp hbc).2 hab
  exact Rat.lt_of_le_of_ne h1 hne

theorem rat_lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c := by
  have h1 : a ≤ c := Rat.le_trans (Rat.le_of_lt hab) hbc
  have hne : a ≠ c := by
    intro rfl
    exact (Rat.lt_iff_le_and_not_ge.mp hab).2 hbc
  exact Rat.lt_of_le_of_ne h1 hne

theorem rat_add_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 : a ≤ a + b := by
    have := Rat.add_le_add_left (c := a) |>.mpr (Rat.le_of_lt hb)
    simpa [Rat.add_zero] using this
  exact rat_lt_of_lt_of_le ha h1

theorem rat_add_pos_of_pos_of_nonneg {a b : Rat} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h1 : a ≤ a + b := by
    have := Rat.add_le_add_left (c := a) |>.mpr hb
    simpa [Rat.add_zero] using this
  exact rat_lt_of_lt_of_le ha h1

theorem rat_add_pos_of_nonneg_of_pos {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  have h1 : b ≤ a + b := by
    have := Rat.add_le_add_right (c := b) |>.mpr ha
    simpa [Rat.zero_add] using this
  exact rat_lt_of_lt_of_le hb h1

theorem rat_sub_pos_of_lt {a b : Rat} (h : a < b) : 0 < b - a := by
  have hle : 0 ≤ b - a := (Rat.le_iff_sub_nonneg a b).mp (Rat.le_of_lt h)
  have hne : b - a ≠ 0 := by
    intro heq
    have hba : b = a := by
      have h2 := congrArg (· + a) heq
      simpa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] using h2
    exact (Rat.ne_of_lt h) hba.symm
  exact Rat.lt_of_le_of_ne hle hne.symm

theorem rat_lt_of_sub_pos {a b : Rat} (h : 0 < b - a) : a < b := by
  have hle : a ≤ b := (Rat.le_iff_sub_nonneg a b).mpr (Rat.le_of_lt h)
  have hne : a ≠ b := by
    intro rfl
    rw [rat_sub_self] at h
    exact Rat.lt_irrefl h
  exact Rat.lt_of_le_of_ne hle hne

theorem rat_mul_lt_mul_of_pos_left {a b c : Rat} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have hdiff : 0 < b - a := rat_sub_pos_of_lt h
  have hprod : 0 < c * (b - a) := Rat.mul_pos hc hdiff
  rw [rat_mul_sub] at hprod
  exact rat_lt_of_sub_pos hprod

theorem rat_mul_lt_mul_of_pos_right {a b c : Rat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [Rat.mul_comm a c, Rat.mul_comm b c]
  exact rat_mul_lt_mul_of_pos_left h hc

theorem rat_inv_lt_inv {a b : Rat} (ha : 0 < a) (hab : a < b) : b⁻¹ < a⁻¹ := by
  have hb : 0 < b := rat_lt_trans ha hab
  have hinv_ab : 0 < a⁻¹ * b⁻¹ := Rat.mul_pos (Rat.inv_pos.mpr ha) (Rat.inv_pos.mpr hb)
  have h := rat_mul_lt_mul_of_pos_right hab hinv_ab
  have lhs_eq : a * (a⁻¹ * b⁻¹) = b⁻¹ := by
    rw [← Rat.mul_assoc, Rat.mul_inv_cancel a (Rat.ne_of_gt ha), Rat.one_mul]
  have rhs_eq : b * (a⁻¹ * b⁻¹) = a⁻¹ := by
    rw [Rat.mul_comm a⁻¹ b⁻¹, ← Rat.mul_assoc, Rat.mul_inv_cancel b (Rat.ne_of_gt hb), Rat.one_mul]
  rwa [lhs_eq, rhs_eq] at h

theorem rat_div_lt_div_of_pos {num d1 d2 : Rat}
    (hnum : 0 < num) (hd1 : 0 < d1) (h12 : d1 < d2) :
    num / d2 < num / d1 := by
  rw [Rat.div_def, Rat.div_def]
  exact rat_mul_lt_mul_of_pos_left (rat_inv_lt_inv hd1 h12) hnum

theorem rat_abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonneg hy,
      Rat.abs_of_nonneg (Rat.mul_nonneg hx hy)]
  · have hylt : y < 0 := Rat.not_le.mp hy
    have hmul : x * y ≤ 0 := by
      have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hylt) hx
      rwa [Rat.mul_zero] at this
    rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonpos (Rat.le_of_lt hylt),
      Rat.abs_of_nonpos hmul, Rat.mul_neg]
  · have hxlt : x < 0 := Rat.not_le.mp hx
    have hmul : x * y ≤ 0 := by
      have := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hxlt) hy
      rwa [Rat.zero_mul] at this
    rw [Rat.abs_of_nonpos (Rat.le_of_lt hxlt), Rat.abs_of_nonneg hy,
      Rat.abs_of_nonpos hmul, Rat.neg_mul]
  · have hxlt : x < 0 := Rat.not_le.mp hx
    have hylt : y < 0 := Rat.not_le.mp hy
    have hxneg : 0 ≤ -x := Rat.le_of_lt (Rat.lt_neg_iff.mpr (by simpa [Rat.neg_zero] using hxlt))
    have hyneg : 0 ≤ -y := Rat.le_of_lt (Rat.lt_neg_iff.mpr (by simpa [Rat.neg_zero] using hylt))
    have hprod : (-x) * (-y) = x * y := by
      rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    have hmul : 0 ≤ x * y := hprod ▸ Rat.mul_nonneg hxneg hyneg
    rw [Rat.abs_of_nonpos (Rat.le_of_lt hxlt), Rat.abs_of_nonpos (Rat.le_of_lt hylt),
      Rat.abs_of_nonneg hmul, hprod]

theorem convex_combo_bounds {s a b lo hi : Rat}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ha_lo : lo ≤ a) (ha_hi : a ≤ hi)
    (hb_lo : lo ≤ b) (hb_hi : b ≤ hi) :
    lo ≤ (1 - s) * a + s * b ∧ (1 - s) * a + s * b ≤ hi := by
  have h1s : 0 ≤ 1 - s := (Rat.le_iff_sub_nonneg s 1).mp hs1
  have hlo1 : (1 - s) * lo ≤ (1 - s) * a := Rat.mul_le_mul_of_nonneg_left ha_lo h1s
  have hlo2 : s * lo ≤ s * b := Rat.mul_le_mul_of_nonneg_left hb_lo hs0
  have hlo_sum : (1 - s) * lo + s * lo ≤ (1 - s) * a + s * b :=
    Rat.le_trans (Rat.add_le_add_right.mpr hlo1) (Rat.add_le_add_left.mpr hlo2)
  have hlo_id : (1 - s) * lo + s * lo = lo := by
    rw [← Rat.add_mul, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.one_mul]
  rw [hlo_id] at hlo_sum
  have hhi1 : (1 - s) * a ≤ (1 - s) * hi := Rat.mul_le_mul_of_nonneg_left ha_hi h1s
  have hhi2 : s * b ≤ s * hi := Rat.mul_le_mul_of_nonneg_left hb_hi hs0
  have hhi_sum : (1 - s) * a + s * b ≤ (1 - s) * hi + s * hi :=
    Rat.le_trans (Rat.add_le_add_right.mpr hhi1) (Rat.add_le_add_left.mpr hhi2)
  have hhi_id : (1 - s) * hi + s * hi = hi := by
    rw [← Rat.add_mul, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.one_mul]
  rw [hhi_id] at hhi_sum
  exact ⟨hlo_sum, hhi_sum⟩

end Utils

/-! ## Section 1 : Stabilité BIBO et Positivité de l'IIR à Pôle Adaptatif `s_t` -/

section AdaptiveIIRStability

/-- Récurrence causale IIR à pôle adaptatif `s_t` : `M_t = (1 - s_t) M_{t-1} + s_t E_t`. -/
def adaptiveIIR (s E : Nat → Rat) (M0 : Rat) : Nat → Rat
  | 0 => M0
  | t + 1 => (1 - s (t + 1)) * adaptiveIIR s E M0 t + s (t + 1) * E (t + 1)

/-- **Théorème 1a (Stabilité BIBO universelle)** :
Sous `0 ≤ s_t ≤ 1`, si l'énergie d'entrée est bornée `0 ≤ E_t ≤ E_max` et `0 ≤ M0 ≤ E_max`,
alors l'état adaptatif reste uniformément borné `0 ≤ M_t ≤ E_max` pour tout `t`. -/
theorem adaptive_iir_bounds (s E : Nat → Rat) (M0 E_max : Rat)
    (hs : ∀ t, 0 ≤ s t ∧ s t ≤ 1)
    (hE : ∀ t, 0 ≤ E t ∧ E t ≤ E_max)
    (hM0 : 0 ≤ M0 ∧ M0 ≤ E_max) :
    ∀ t, 0 ≤ adaptiveIIR s E M0 t ∧ adaptiveIIR s E M0 t ≤ E_max := by
  intro t
  induction t with
  | zero => exact hM0
  | succ k ih =>
      simp only [adaptiveIIR]
      exact convex_combo_bounds
        (hs (k + 1)).1 (hs (k + 1)).2
        ih.1 ih.2
        (hE (k + 1)).1 (hE (k + 1)).2

/-- **Théorème 1b (Positivité stricte)** :
Si `0 < E_min ≤ E_t` et `E_min ≤ M0`, alors `E_min ≤ M_t` pour tout `t` (aucune division par zéro). -/
theorem adaptive_iir_pos_lower_bound (s E : Nat → Rat) (M0 E_min E_max : Rat)
    (hs : ∀ t, 0 ≤ s t ∧ s t ≤ 1)
    (hE : ∀ t, E_min ≤ E t ∧ E t ≤ E_max)
    (hM0 : E_min ≤ M0 ∧ M0 ≤ E_max) :
    ∀ t, E_min ≤ adaptiveIIR s E M0 t ∧ adaptiveIIR s E M0 t ≤ E_max := by
  intro t
  induction t with
  | zero => exact hM0
  | succ k ih =>
      simp only [adaptiveIIR]
      exact convex_combo_bounds
        (hs (k + 1)).1 (hs (k + 1)).2
        ih.1 ih.2
        (hE (k + 1)).1 (hE (k + 1)).2

/-- **Théorème 1c (Borne causale instantanée `s_t * E_t ≤ M_t`)** :
À chaque pas `t + 1`, si `M_t ≥ 0` et `s_{t+1} ≤ 1`, alors `s_{t+1} * E_{t+1} ≤ M_{t+1}`. -/
theorem adaptive_iir_causal_energy_le (s E : Nat → Rat) (M0 : Rat) (t : Nat)
    (hs1 : s (t + 1) ≤ 1)
    (hMt : 0 ≤ adaptiveIIR s E M0 t) :
    s (t + 1) * E (t + 1) ≤ adaptiveIIR s E M0 (t + 1) := by
  simp only [adaptiveIIR]
  have h1s : 0 ≤ 1 - s (t + 1) := (Rat.le_iff_sub_nonneg (s (t + 1)) 1).mp hs1
  have hterm : 0 ≤ (1 - s (t + 1)) * adaptiveIIR s E M0 t := Rat.mul_nonneg h1s hMt
  have hadd := Rat.add_le_add_right (c := s (t + 1) * E (t + 1)) |>.mpr hterm
  simpa [Rat.zero_add] using hadd

end AdaptiveIIRStability

/-! ## Section 2 : Préservation Harmonique (Chants d'Oiseaux & Balayages FM Rapides) -/

section HarmonicPreservation

/-- Pas IIR sur une harmonique `(1 + κ) * B` arrivant sur un fond `B` : `M_t(s) = B * (1 + s * κ)`. -/
def stepEnv (s M_prev E : Rat) : Rat :=
  (1 - s) * M_prev + s * E

theorem adaptive_envelope_harmonic_step (s B κ : Rat) :
    stepEnv s B ((1 + κ) * B) = B * (1 + s * κ) := by
  simp only [stepEnv]
  rw [rat_sub_mul, Rat.one_mul, Rat.add_mul, Rat.one_mul, Rat.mul_add, Rat.mul_add, Rat.mul_one]
  have h1 : B - s * B + (s * B + s * (κ * B)) = B + s * (κ * B) := by
    rw [Rat.sub_eq_add_neg]
    have hac : (B + -(s * B)) + (s * B + s * (κ * B)) = B + (-(s * B) + s * B) + s * (κ * B) := by ac_rfl
    rw [hac, Rat.neg_add_cancel, Rat.add_zero]
  rw [h1]
  have h2 : s * (κ * B) = B * (s * κ) := by ac_rfl
  rw [h2]

/-- Enveloppe strictement croissante en `s` lors d'une rafale harmonique (`κ > 0`, `B > 0`). -/
theorem harmonic_envelope_strict_mono_in_s {s1 s2 B κ : Rat}
    (hB : 0 < B) (hκ : 0 < κ) (hs : s1 < s2) :
    stepEnv s1 B ((1 + κ) * B) < stepEnv s2 B ((1 + κ) * B) := by
  rw [adaptive_envelope_harmonic_step, adaptive_envelope_harmonic_step]
  have hsk : s1 * κ < s2 * κ := rat_mul_lt_mul_of_pos_right hs hκ
  have h1sk : 1 + s1 * κ < 1 + s2 * κ := Rat.add_lt_add_left.mpr hsk
  exact rat_mul_lt_mul_of_pos_left h1sk hB

/-- AGC PCEN pour `α = 1` : `E / (M + ε)`. -/
def agcAlpha1 (E M eps : Rat) : Rat :=
  E / (M + eps)

/-- **Théorème 2a (Préservation harmonique en `s_t`)** :
Pour `α = 1`, `B > 0`, `κ > 0`, `ε > 0`, et `0 ≤ s1 < s2`:
`agcAlpha1 ((1+κ)*B) (stepEnv s2 B ((1+κ)*B)) eps < agcAlpha1 ((1+κ)*B) (stepEnv s1 B ((1+κ)*B)) eps`.
Réduire `s_t` sur les bandes harmoniques préserve strictement mieux les harmoniques rapides. -/
theorem harmonic_agc_strict_anti_monotone_in_s {s1 s2 B κ eps : Rat}
    (hs1 : 0 ≤ s1) (hs12 : s1 < s2) (hB : 0 < B) (hκ : 0 < κ) (heps : 0 < eps) :
    agcAlpha1 ((1 + κ) * B) (stepEnv s2 B ((1 + κ) * B)) eps <
    agcAlpha1 ((1 + κ) * B) (stepEnv s1 B ((1 + κ) * B)) eps := by
  simp only [agcAlpha1]
  have hE : 0 < (1 + κ) * B :=
    Rat.mul_pos (rat_add_pos rat_zero_lt_one hκ) hB
  have hM1_nonneg : 0 ≤ stepEnv s1 B ((1 + κ) * B) := by
    rw [adaptive_envelope_harmonic_step]
    exact Rat.mul_nonneg (Rat.le_of_lt hB)
      (Rat.le_of_lt (rat_add_pos_of_pos_of_nonneg rat_zero_lt_one (Rat.mul_nonneg hs1 (Rat.le_of_lt hκ))))
  have hd1 : 0 < stepEnv s1 B ((1 + κ) * B) + eps :=
    rat_add_pos_of_nonneg_of_pos hM1_nonneg heps
  have hM12 : stepEnv s1 B ((1 + κ) * B) < stepEnv s2 B ((1 + κ) * B) :=
    harmonic_envelope_strict_mono_in_s hB hκ hs12
  have hd12 : stepEnv s1 B ((1 + κ) * B) + eps < stepEnv s2 B ((1 + κ) * B) + eps :=
    Rat.add_lt_add_right.mpr hM12
  exact rat_div_lt_div_of_pos hE hd1 hd12

/-- **Théorème 2b (Préservation harmonique en `α_t` général)** :
Si un modèle de puissance `p(α, u)` (modélisant `u^α` pour `u = M + ε > 1`) est strictement croissant
en `α` (c.-à-d. `α1 < α2 → p α1 u < p α2 u`, vrai pour tout `u > 1`), alors réduire `α_t` de `α_bg`
à `α_harm` augmente strictement la réponse harmonique `E / p(α, u)`. -/
theorem harmonic_agc_general_alpha_gain
    (p : Rat → Rat → Rat) (E u α_harm α_bg : Rat)
    (hE : 0 < E) (hp_pos : 0 < p α_harm u)
    (hp_mono : p α_harm u < p α_bg u) :
    E / p α_bg u < E / p α_harm u :=
  rat_div_lt_div_of_pos hE hp_pos hp_mono

end HarmonicPreservation

/-! ## Section 3 : Élimination Optimale du Bruit de Fond Non-Stationnaire -/

section BackgroundRejection

/-- Identité exacte d'erreur de suivi du bruit de fond après un saut `B0 → B1` :
`stepEnv s B0 B1 - B1 = (1 - s) * (B0 - B1)`. -/
theorem background_tracking_diff_exact (s B0 B1 : Rat) :
    stepEnv s B0 B1 - B1 = (1 - s) * (B0 - B1) := by
  simp only [stepEnv]
  rw [rat_sub_mul, Rat.one_mul, rat_sub_mul, Rat.one_mul, rat_mul_sub]
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  ac_rfl

/-- **Théorème 3a (Erreur de suivi strictement plus faible pour `s` rapide)** :
Lors d'un saut du bruit de fond `B0 → B1` (`B0 ≠ B1`), augmenter `s` (`s1 < s2 ≤ 1`)
réduit strictement la valeur absolue de l'erreur de suivi `|M_t(s) - B1|`. -/
theorem background_tracking_error_strictly_smaller {s1 s2 B0 B1 : Rat}
    (hs12 : s1 < s2) (hs2 : s2 ≤ 1) (hB : B0 ≠ B1) :
    (stepEnv s2 B0 B1 - B1).abs < (stepEnv s1 B0 B1 - B1).abs := by
  rw [background_tracking_diff_exact, background_tracking_diff_exact]
  rw [rat_abs_mul, rat_abs_mul]
  have h1s2 : 0 ≤ 1 - s2 := (Rat.le_iff_sub_nonneg s2 1).mp hs2
  have h1s1 : 0 ≤ 1 - s1 := (Rat.le_iff_sub_nonneg s1 1).mp (Rat.le_trans (Rat.le_of_lt hs12) hs2)
  rw [Rat.abs_of_nonneg h1s2, Rat.abs_of_nonneg h1s1]
  have hlt : 1 - s2 < 1 - s1 := by
    have hdiff : (1 - s1) - (1 - s2) = s2 - s1 := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      have hac : (1 + -s1) + (-1 + s2) = (1 + -1) + (s2 + -s1) := by ac_rfl
      rw [hac, Rat.add_neg_cancel, Rat.zero_add, Rat.sub_eq_add_neg]
    exact rat_lt_of_sub_pos (hdiff ▸ rat_sub_pos_of_lt hs12)
  have hBabs : 0 < (B0 - B1).abs := by
    have hne : B0 - B1 ≠ 0 := by
      intro heq
      have hba : B0 = B1 := by
        have h2 := congrArg (· + B1) heq
        simpa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] using h2
      exact hB hba
    have hnonneg : 0 ≤ (B0 - B1).abs := Rat.abs_nonneg
    have hne_abs : (B0 - B1).abs ≠ 0 := by
      intro ha
      exact hne (Rat.abs_eq_zero_iff.mp ha)
    exact Rat.lt_of_le_of_ne hnonneg hne_abs.symm
  exact rat_mul_lt_mul_of_pos_right hlt hBabs

/-- **Théorème 3b (Blanchiment optimal du bruit montant `B0 < B1`)** :
Lorsque le bruit de fond augmente (`0 < B0 < B1`), un pôle `s2 > s1` rapproche strictement
l'enveloppe `M_t(s)` de `B1`, réduisant strictement le résidu de bruit non annulé `B1 / (M_t(s) + ε)`. -/
theorem background_residual_strictly_lower {s1 s2 B0 B1 eps : Rat}
    (hs1 : 0 ≤ s1) (hs12 : s1 < s2) (hB0 : 0 < B0) (hB01 : B0 < B1) (heps : 0 < eps) :
    agcAlpha1 B1 (stepEnv s2 B0 B1) eps < agcAlpha1 B1 (stepEnv s1 B0 B1) eps := by
  simp only [agcAlpha1]
  have hB1 : 0 < B1 := rat_lt_trans hB0 hB01
  have step_eq : ∀ s : Rat, stepEnv s B0 B1 = B0 + s * (B1 - B0) := by
    intro s
    simp only [stepEnv]
    rw [rat_sub_mul, Rat.one_mul, rat_mul_sub, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
    ac_rfl
  have hM1_pos : 0 ≤ stepEnv s1 B0 B1 := by
    rw [step_eq s1]
    exact Rat.le_of_lt (rat_add_pos_of_pos_of_nonneg hB0 (Rat.mul_nonneg hs1 (Rat.le_of_lt (rat_sub_pos_of_lt hB01))))
  have hd1 : 0 < stepEnv s1 B0 B1 + eps := rat_add_pos_of_nonneg_of_pos hM1_pos heps
  have hM12 : stepEnv s1 B0 B1 < stepEnv s2 B0 B1 := by
    rw [step_eq s1, step_eq s2]
    have hmul : s1 * (B1 - B0) < s2 * (B1 - B0) :=
      rat_mul_lt_mul_of_pos_right hs12 (rat_sub_pos_of_lt hB01)
    exact Rat.add_lt_add_left.mpr hmul
  have hd12 : stepEnv s1 B0 B1 + eps < stepEnv s2 B0 B1 + eps :=
    Rat.add_lt_add_right.mpr hM12
  exact rat_div_lt_div_of_pos hB1 hd1 hd12

end BackgroundRejection

/-! ## Section 4 : Dominance Pareto Stricte du sPCEN Adaptatif sur Tout PCEN Statique -/

section ParetoDominance

/-- **Théorème 4 (Dominance Pareto stricte sur tout PCEN statique)** :
Soient `0 ≤ s_min < s_max ≤ 1`. Pour tout pôle statique `s_fix ∈ [s_min, s_max]`, la politique
adaptative (`s_min` en régime harmonique, `s_max` en régime de bruit non-stationnaire) est
toujours au moins aussi bonne sur les deux critères et **strictement meilleure** sur au moins un des deux :
- si `s_fix > s_min` : préservation harmonique strictement supérieure ;
- si `s_fix < s_max` : suivi/réjection du bruit de fond strictement supérieur. -/
theorem adaptive_strictly_dominates_static
    {s_min s_max s_fix B0 B1 κ eps : Rat}
    (hs_min0 : 0 ≤ s_min) (hs_minmax : s_min < s_max) (hs_max1 : s_max ≤ 1)
    (hs_fix_lo : s_min ≤ s_fix) (hs_fix_hi : s_fix ≤ s_max)
    (hB0 : 0 < B0) (hB01 : B0 < B1) (hκ : 0 < κ) (heps : 0 < eps) :
    (agcAlpha1 ((1 + κ) * B0) (stepEnv s_fix B0 ((1 + κ) * B0)) eps ≤
     agcAlpha1 ((1 + κ) * B0) (stepEnv s_min B0 ((1 + κ) * B0)) eps) ∧
    ((stepEnv s_max B0 B1 - B1).abs ≤ (stepEnv s_fix B0 B1 - B1).abs) ∧
    ((agcAlpha1 ((1 + κ) * B0) (stepEnv s_fix B0 ((1 + κ) * B0)) eps <
      agcAlpha1 ((1 + κ) * B0) (stepEnv s_min B0 ((1 + κ) * B0)) eps) ∨
     ((stepEnv s_max B0 B1 - B1).abs < (stepEnv s_fix B0 B1 - B1).abs)) := by
  have hHarmLe :
      agcAlpha1 ((1 + κ) * B0) (stepEnv s_fix B0 ((1 + κ) * B0)) eps ≤
      agcAlpha1 ((1 + κ) * B0) (stepEnv s_min B0 ((1 + κ) * B0)) eps := by
    by_cases heq : s_min = s_fix
    · rw [heq]; exact Rat.le_refl
    · have hlt : s_min < s_fix := Rat.lt_of_le_of_ne hs_fix_lo heq
      exact Rat.le_of_lt (harmonic_agc_strict_anti_monotone_in_s hs_min0 hlt hB0 hκ heps)
  have hBgLe :
      (stepEnv s_max B0 B1 - B1).abs ≤ (stepEnv s_fix B0 B1 - B1).abs := by
    by_cases heq : s_fix = s_max
    · rw [heq]; exact Rat.le_refl
    · have hlt : s_fix < s_max := Rat.lt_of_le_of_ne hs_fix_hi heq
      exact Rat.le_of_lt (background_tracking_error_strictly_smaller hlt hs_max1 (Rat.ne_of_lt hB01))
  have hStrict :
      (agcAlpha1 ((1 + κ) * B0) (stepEnv s_fix B0 ((1 + κ) * B0)) eps <
       agcAlpha1 ((1 + κ) * B0) (stepEnv s_min B0 ((1 + κ) * B0)) eps) ∨
      ((stepEnv s_max B0 B1 - B1).abs < (stepEnv s_fix B0 B1 - B1).abs) := by
    by_cases heq : s_min = s_fix
    · right
      rw [← heq]
      exact background_tracking_error_strictly_smaller hs_minmax hs_max1 (Rat.ne_of_lt hB01)
    · left
      have hlt : s_min < s_fix := Rat.lt_of_le_of_ne hs_fix_lo heq
      exact harmonic_agc_strict_anti_monotone_in_s hs_min0 hlt hB0 hκ heps
  exact ⟨hHarmLe, hBgLe, hStrict⟩

end ParetoDominance

/-! ## Section 5 : Borne Anti-Zipper sous Variation Temps Réel des Paramètres -/

section AntiZipperBound

/-- **Théorème 5 (Borne Lipschitz / Anti-Zipper)** :
À énergie `E` et état précédent `M_prev` fixés, changer le pôle de `s1` à `s2` décale l'enveloppe
d'exactement `|s2 - s1| * |E - M_prev|`. Ainsi, borner le taux de variation `|s_t - s_{t-1}| ≤ η_s`
garantit `|M_t(s_t) - M_t(s_{t-1})| ≤ η_s * E_max` (zéro artefact de commutation). -/
theorem adaptive_iir_param_lipschitz (s1 s2 M_prev E : Rat) :
    (stepEnv s2 M_prev E - stepEnv s1 M_prev E).abs = (s2 - s1).abs * (E - M_prev).abs := by
  have hdiff : stepEnv s2 M_prev E - stepEnv s1 M_prev E = (s2 - s1) * (E - M_prev) := by
    simp only [stepEnv]
    rw [rat_sub_mul, Rat.one_mul, rat_sub_mul, Rat.one_mul, rat_sub_mul, rat_mul_sub, rat_mul_sub]
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
    rw [Rat.neg_add, Rat.neg_add, Rat.neg_neg]
    have hac :
        (M_prev + -(s2 * M_prev)) + s2 * E + ((-M_prev + s1 * M_prev) + -(s1 * E)) =
        (M_prev + -M_prev) + ((s2 * E + -(s2 * M_prev)) + (-(s1 * E) + s1 * M_prev)) := by ac_rfl
    rw [hac, Rat.add_neg_cancel, Rat.zero_add]
    rw [Rat.neg_add, Rat.neg_neg]
  rw [hdiff, rat_abs_mul]

end AntiZipperBound

/-! ## Section 6 : Extension aux Bornes Rationnelles Certifiées pour `α ∈ (0, 1]` -/

section CertifiedRationalAlphaBounds

/-- AGC PCEN généralisé pour un dénominateur de puissance `p_val > 0` (modélisant `(M + ε)^α`). -/
def agcAlpha (E p_val : Rat) : Rat :=
  E / p_val

/-- Borne rationnelle certifiée de l'AGC : si `0 < E` et `0 < p_lo ≤ p_val ≤ p_hi`,
alors `E / p_hi ≤ agcAlpha E p_val ≤ E / p_lo`. -/
theorem agc_rational_certified_bounds {E p_lo p_val p_hi : Rat}
    (hE : 0 < E) (hlo : 0 < p_lo) (hle1 : p_lo ≤ p_val) (hle2 : p_val ≤ p_hi) :
    E / p_hi ≤ agcAlpha E p_val ∧ agcAlpha E p_val ≤ E / p_lo := by
  simp only [agcAlpha]
  have hval : 0 < p_val := rat_lt_of_lt_of_le hlo hle1
  constructor
  · by_cases heq : p_val = p_hi
    · rw [heq]; exact Rat.le_refl
    · have hlt : p_val < p_hi := Rat.lt_of_le_of_ne hle2 heq
      exact Rat.le_of_lt (rat_div_lt_div_of_pos hE hval hlt)
  · by_cases heq : p_lo = p_val
    · rw [heq]; exact Rat.le_refl
    · have hlt : p_lo < p_val := Rat.lt_of_le_of_ne hle1 heq
      exact Rat.le_of_lt (rat_div_lt_div_of_pos hE hlo hlt)

/-- Pour `α = 1` et `p 1 u = u`, `agcAlpha E (p 1 (M + eps))` coïncide exactement avec `agcAlpha1 E M eps`. -/
theorem alpha_one_recovers_agcAlpha1 (E M eps : Rat) :
    agcAlpha E (M + eps) = agcAlpha1 E M eps := rfl

/-- **Théorème 6a (Préservation harmonique pour tout `α ∈ (0, 1]`)** :
Pour tout `α ∈ (0, 1]` et tout modèle `p α u` de `u^α` positif et strictement croissant en `u > 0`,
réduire `s_t` (`0 ≤ s1 < s2`) augmente strictement la réponse harmonique `E / p α (M_t(s) + ε)`. -/
theorem harmonic_agc_strict_anti_monotone_in_s_alpha
    (p : Rat → Rat → Rat) {α s1 s2 B κ eps : Rat}
    (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hp_pos : ∀ a u, 0 < a → a ≤ 1 → 0 < u → 0 < p a u)
    (hp_mono : ∀ a u1 u2, 0 < a → a ≤ 1 → 0 < u1 → u1 < u2 → p a u1 < p a u2)
    (hs1 : 0 ≤ s1) (hs12 : s1 < s2) (hB : 0 < B) (hκ : 0 < κ) (heps : 0 < eps) :
    agcAlpha ((1 + κ) * B) (p α (stepEnv s2 B ((1 + κ) * B) + eps)) <
    agcAlpha ((1 + κ) * B) (p α (stepEnv s1 B ((1 + κ) * B) + eps)) := by
  simp only [agcAlpha]
  have hE : 0 < (1 + κ) * B :=
    Rat.mul_pos (rat_add_pos rat_zero_lt_one hκ) hB
  have hM1_nonneg : 0 ≤ stepEnv s1 B ((1 + κ) * B) := by
    rw [adaptive_envelope_harmonic_step]
    exact Rat.mul_nonneg (Rat.le_of_lt hB)
      (Rat.le_of_lt (rat_add_pos_of_pos_of_nonneg rat_zero_lt_one (Rat.mul_nonneg hs1 (Rat.le_of_lt hκ))))
  have hu1 : 0 < stepEnv s1 B ((1 + κ) * B) + eps :=
    rat_add_pos_of_nonneg_of_pos hM1_nonneg heps
  have hu12 : stepEnv s1 B ((1 + κ) * B) + eps < stepEnv s2 B ((1 + κ) * B) + eps :=
    Rat.add_lt_add_right.mpr (harmonic_envelope_strict_mono_in_s hB hκ hs12)
  exact rat_div_lt_div_of_pos hE
    (hp_pos α _ hα_pos hα_le hu1)
    (hp_mono α _ _ hα_pos hα_le hu1 hu12)

/-- **Théorème 6b (Blanchiment optimal du bruit montant pour tout `α ∈ (0, 1]`)** :
Pour tout `α ∈ (0, 1]` et `0 < B0 < B1`, augmenter `s_t` (`0 ≤ s1 < s2`) réduit strictement
le résidu de bruit non annulé `B1 / p α (M_t(s) + ε)`. -/
theorem background_residual_strictly_lower_alpha
    (p : Rat → Rat → Rat) {α s1 s2 B0 B1 eps : Rat}
    (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hp_pos : ∀ a u, 0 < a → a ≤ 1 → 0 < u → 0 < p a u)
    (hp_mono : ∀ a u1 u2, 0 < a → a ≤ 1 → 0 < u1 → u1 < u2 → p a u1 < p a u2)
    (hs1 : 0 ≤ s1) (hs12 : s1 < s2) (hB0 : 0 < B0) (hB01 : B0 < B1) (heps : 0 < eps) :
    agcAlpha B1 (p α (stepEnv s2 B0 B1 + eps)) <
    agcAlpha B1 (p α (stepEnv s1 B0 B1 + eps)) := by
  simp only [agcAlpha]
  have hB1 : 0 < B1 := rat_lt_trans hB0 hB01
  have step_eq : ∀ s : Rat, stepEnv s B0 B1 = B0 + s * (B1 - B0) := by
    intro s
    simp only [stepEnv]
    rw [rat_sub_mul, Rat.one_mul, rat_mul_sub, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
    ac_rfl
  have hM1_pos : 0 ≤ stepEnv s1 B0 B1 := by
    rw [step_eq s1]
    exact Rat.le_of_lt (rat_add_pos_of_pos_of_nonneg hB0 (Rat.mul_nonneg hs1 (Rat.le_of_lt (rat_sub_pos_of_lt hB01))))
  have hu1 : 0 < stepEnv s1 B0 B1 + eps := rat_add_pos_of_nonneg_of_pos hM1_pos heps
  have hM12 : stepEnv s1 B0 B1 < stepEnv s2 B0 B1 := by
    rw [step_eq s1, step_eq s2]
    exact Rat.add_lt_add_left.mpr (rat_mul_lt_mul_of_pos_right hs12 (rat_sub_pos_of_lt hB01))
  have hu12 : stepEnv s1 B0 B1 + eps < stepEnv s2 B0 B1 + eps :=
    Rat.add_lt_add_right.mpr hM12
  exact rat_div_lt_div_of_pos hB1
    (hp_pos α _ hα_pos hα_le hu1)
    (hp_mono α _ _ hα_pos hα_le hu1 hu12)

/-- **Théorème 6c (Dominance Pareto stricte pour tout `α ∈ (0, 1]`)** :
Généralisation du Théorème 4 à tout exposant `α ∈ (0, 1]`. -/
theorem adaptive_strictly_dominates_static_alpha
    (p : Rat → Rat → Rat) {α s_min s_max s_fix B0 B1 κ eps : Rat}
    (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hp_pos : ∀ a u, 0 < a → a ≤ 1 → 0 < u → 0 < p a u)
    (hp_mono : ∀ a u1 u2, 0 < a → a ≤ 1 → 0 < u1 → u1 < u2 → p a u1 < p a u2)
    (hs_min0 : 0 ≤ s_min) (hs_minmax : s_min < s_max) (hs_max1 : s_max ≤ 1)
    (hs_fix_lo : s_min ≤ s_fix) (hs_fix_hi : s_fix ≤ s_max)
    (hB0 : 0 < B0) (hB01 : B0 < B1) (hκ : 0 < κ) (heps : 0 < eps) :
    (agcAlpha ((1 + κ) * B0) (p α (stepEnv s_fix B0 ((1 + κ) * B0) + eps)) ≤
     agcAlpha ((1 + κ) * B0) (p α (stepEnv s_min B0 ((1 + κ) * B0) + eps))) ∧
    ((stepEnv s_max B0 B1 - B1).abs ≤ (stepEnv s_fix B0 B1 - B1).abs) ∧
    ((agcAlpha ((1 + κ) * B0) (p α (stepEnv s_fix B0 ((1 + κ) * B0) + eps)) <
      agcAlpha ((1 + κ) * B0) (p α (stepEnv s_min B0 ((1 + κ) * B0) + eps))) ∨
     ((stepEnv s_max B0 B1 - B1).abs < (stepEnv s_fix B0 B1 - B1).abs)) := by
  have hHarmLe :
      agcAlpha ((1 + κ) * B0) (p α (stepEnv s_fix B0 ((1 + κ) * B0) + eps)) ≤
      agcAlpha ((1 + κ) * B0) (p α (stepEnv s_min B0 ((1 + κ) * B0) + eps)) := by
    by_cases heq : s_min = s_fix
    · rw [heq]; exact Rat.le_refl
    · have hlt : s_min < s_fix := Rat.lt_of_le_of_ne hs_fix_lo heq
      exact Rat.le_of_lt (harmonic_agc_strict_anti_monotone_in_s_alpha p hα_pos hα_le hp_pos hp_mono hs_min0 hlt hB0 hκ heps)
  have hBgLe :
      (stepEnv s_max B0 B1 - B1).abs ≤ (stepEnv s_fix B0 B1 - B1).abs := by
    by_cases heq : s_fix = s_max
    · rw [heq]; exact Rat.le_refl
    · have hlt : s_fix < s_max := Rat.lt_of_le_of_ne hs_fix_hi heq
      exact Rat.le_of_lt (background_tracking_error_strictly_smaller hlt hs_max1 (Rat.ne_of_lt hB01))
  have hStrict :
      (agcAlpha ((1 + κ) * B0) (p α (stepEnv s_fix B0 ((1 + κ) * B0) + eps)) <
       agcAlpha ((1 + κ) * B0) (p α (stepEnv s_min B0 ((1 + κ) * B0) + eps))) ∨
      ((stepEnv s_max B0 B1 - B1).abs < (stepEnv s_fix B0 B1 - B1).abs) := by
    by_cases heq : s_min = s_fix
    · right
      rw [← heq]
      exact background_tracking_error_strictly_smaller hs_minmax hs_max1 (Rat.ne_of_lt hB01)
    · left
      have hlt : s_min < s_fix := Rat.lt_of_le_of_ne hs_fix_lo heq
      exact harmonic_agc_strict_anti_monotone_in_s_alpha p hα_pos hα_le hp_pos hp_mono hs_min0 hlt hB0 hκ heps
  exact ⟨hHarmLe, hBgLe, hStrict⟩

end CertifiedRationalAlphaBounds

/-! ## Section 7 : Robustesse sous erreur de classification `delta_h` -/

section ClassificationErrorRobustness

/-- Loi de modulation causale du pôle `s(h) = s_max - h * (s_max - s_min)`. -/
def poleSchedule (s_min s_max h : Rat) : Rat :=
  s_max - h * (s_max - s_min)

/-- **Théorème 7 (Robustesse sous erreur de classification `delta_h`)** :
Si la probabilité tonale estimée `h'` diffère de `h` d'une erreur `delta_h = h' - h`
avec `|delta_h| ≤ Δ_h`, alors l'écart sur l'enveloppe `M_t` est borné par
`Δ_h * (s_max - s_min) * |E_t - M_{t-1}|`. -/
theorem adaptive_iir_classification_error_robustness
    {s_min s_max h h' delta_h Δ_h M_prev E : Rat}
    (hs_le : s_min ≤ s_max)
    (h_err : delta_h = h' - h)
    (h_bound : delta_h.abs ≤ Δ_h) :
    (stepEnv (poleSchedule s_min s_max h') M_prev E -
     stepEnv (poleSchedule s_min s_max h) M_prev E).abs ≤
    Δ_h * (s_max - s_min) * (E - M_prev).abs := by
  have hstep_diff :
      stepEnv (poleSchedule s_min s_max h') M_prev E -
      stepEnv (poleSchedule s_min s_max h) M_prev E =
      -(delta_h * (s_max - s_min)) * (E - M_prev) := by
    simp only [stepEnv, poleSchedule]
    rw [h_err]
    rw [rat_sub_mul, rat_sub_mul, Rat.one_mul, Rat.one_mul]
    rw [rat_sub_mul, rat_mul_sub, rat_mul_sub]
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
    ac_rfl
  rw [hstep_diff, rat_abs_mul, rat_abs_mul]
  have hneg_abs : (- (delta_h * (s_max - s_min))).abs = (delta_h * (s_max - s_min)).abs := by
    by_cases hx : 0 ≤ delta_h * (s_max - s_min)
    · have hle : -(delta_h * (s_max - s_min)) ≤ 0 := by
        simpa [Rat.neg_zero] using (Rat.neg_le_neg hx)
      rw [Rat.abs_of_nonpos hle, Rat.neg_neg, Rat.abs_of_nonneg hx]
    · have hlt : delta_h * (s_max - s_min) < 0 := Rat.not_le.mp hx
      have hge : 0 ≤ -(delta_h * (s_max - s_min)) := by
        exact Rat.le_of_lt (Rat.lt_neg_iff.mpr (by simpa [Rat.neg_zero] using hlt))
      rw [Rat.abs_of_nonneg hge, Rat.abs_of_nonpos (Rat.le_of_lt hlt)]
  rw [hneg_abs, rat_abs_mul]
  have hs_nonneg : 0 ≤ s_max - s_min := (Rat.le_iff_sub_nonneg s_min s_max).mp hs_le
  rw [Rat.abs_of_nonneg hs_nonneg]
  have h1 : delta_h.abs * (s_max - s_min) ≤ Δ_h * (s_max - s_min) :=
    Rat.mul_le_mul_of_nonneg_right h_bound hs_nonneg
  exact Rat.mul_le_mul_of_nonneg_right h1 (Rat.abs_nonneg (E - M_prev))

end ClassificationErrorRobustness

end AdaptiveSpcenProof
