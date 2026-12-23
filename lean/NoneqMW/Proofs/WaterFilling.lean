-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Proofs.Equivariance
public import NoneqMW.Defs
public import Mathlib.Tactic.LinearCombination

/-!
# The pointwise water-filling inequality, and its use for one mode
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace NoneqMW

/-- **Lemma 3.2.** The pointwise water-filling inequality with its case of equality. -/
theorem waterfill {x s y : ℝ} (hx : 0 < x) (hs : 0 ≤ s) (hy : 0 < y) :
    2 / y ^ 2 * (√(x ^ 2 + y ^ 2) - x) ≤ 1 / (√s + √(s + x)) ^ 2 + 4 / y ^ 2 * s ∧
      (1 / (√s + √(s + x)) ^ 2 + 4 / y ^ 2 * s = 2 / y ^ 2 * (√(x ^ 2 + y ^ 2) - x) ↔
        s = (√(x ^ 2 + y ^ 2) - x) ^ 2 / (4 * √(x ^ 2 + y ^ 2))) := by
  obtain ⟨u, hu, hus⟩ : ∃ u, 0 ≤ u ∧ u ^ 2 = s := ⟨√s, Real.sqrt_nonneg _, Real.sq_sqrt hs⟩
  obtain ⟨w, hw, hws⟩ : ∃ w, 0 < w ∧ w ^ 2 = s + x := ⟨√(s + x), by positivity, Real.sq_sqrt (by positivity)⟩
  obtain ⟨R, hR, hRs⟩ : ∃ R, 0 < R ∧ R ^ 2 = x ^ 2 + y ^ 2 := ⟨√(x ^ 2 + y ^ 2), by positivity, Real.sq_sqrt (by positivity)⟩
  have e1 : √s = u := by rw [← hus, Real.sqrt_sq hu]
  have e2 : √(s + x) = w := by rw [← hws, Real.sqrt_sq hw.le]
  have e3 : √(x ^ 2 + y ^ 2) = R := by rw [← hRs, Real.sqrt_sq hR.le]
  rw [e1, e2, e3]
  set r := u + w with hr
  have hr0 : 0 < r := by positivity
  have hxr : x = r * (w - u) := by rw [hr]; linear_combination hus - hws
  have hwu : w - u = x / r := by rw [hxr]; field_simp
  have h2u : 2 * u = r - x / r := by rw [← hwu, hr]; ring
  have h4s : 4 * s = (r - x / r) ^ 2 := by rw [← h2u, ← hus]; ring
  have key : 1 / r ^ 2 + 4 / y ^ 2 * s - 2 / y ^ 2 * (R - x) = (r - R / r) ^ 2 / y ^ 2 := by
    have : 4 / y ^ 2 * s = (r - x / r) ^ 2 / y ^ 2 := by rw [← h4s]; ring
    rw [this]
    have hy2 : y ^ 2 = R ^ 2 - x ^ 2 := by linarith
    field_simp
    rw [hy2]; ring
  have hnn : 0 ≤ (r - R / r) ^ 2 / y ^ 2 := by positivity
  refine ⟨by linarith, ?_⟩
  have hRr : r ^ 2 = R ↔ s = (R - x) ^ 2 / (4 * R) := by
    constructor
    · intro h
      have h1 : 4 * s = (r ^ 2 - x) ^ 2 / r ^ 2 := by rw [h4s]; field_simp
      rw [h] at h1
      field_simp at h1 ⊢
      linarith
    · intro h
      have h1 : (r ^ 2 - x) ^ 2 * R = (R - x) ^ 2 * r ^ 2 := by
        have h2 : (r - x / r) ^ 2 = (R - x) ^ 2 / R := by rw [← h4s, h]; field_simp
        field_simp at h2
        linarith
      have hxR : x ^ 2 < R ^ 2 := by linarith [pow_pos hy 2]
      have h3 : (r ^ 2 - R) * (r ^ 2 * R - x ^ 2) = 0 := by linear_combination h1
      have hxr2 : x ≤ r ^ 2 := by
        have : r ^ 2 - x = 2 * (r * u) := by rw [hxr, hr]; ring
        nlinarith [mul_nonneg hr0.le hu]
      rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith
      · exfalso
        have hxR' : x < R := lt_of_pow_lt_pow_left₀ 2 hR.le hxR
        have h5 : x * x < r ^ 2 * R := mul_lt_mul' hxr2 hxR' hx.le (by positivity)
        linarith [pow_two x]
  rw [← hRr]
  constructor
  · intro h
    have h0 : (r - R / r) ^ 2 / y ^ 2 = 0 := by rw [← key, h]; ring
    have h1 : (r - R / r) ^ 2 = 0 := by
      rcases div_eq_zero_iff.1 h0 with h1 | h1
      · exact h1
      · exact absurd h1 (by positivity)
    have h2 : r - R / r = 0 := by simpa using h1
    field_simp at h2
    linarith
  · intro h
    have h1 : r - R / r = 0 := by rw [← h]; field_simp; ring
    rw [h1] at key
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at key
    linarith

/-- The function `wf` decreases in its first argument. -/
theorem wf_antitone {x x' s : ℝ} (h : x ≤ x') : wf x' s ≤ wf x s := by
  unfold wf
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : √(x' ^ 2 + s ^ 2) ≤ √(x ^ 2 + s ^ 2) + (x' - x) := by
    rw [Real.sqrt_le_left (by have := Real.sqrt_nonneg (x ^ 2 + s ^ 2); linarith)]
    have h2 : x ≤ √(x ^ 2 + s ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg s])
    have h3 := Real.sq_sqrt (show 0 ≤ x ^ 2 + s ^ 2 by positivity)
    nlinarith
  linarith

variable {p d : ℕ} {ι W : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace W] {X : Model p d ι W}

/-- **The bound for one mode.** If `(max(K, 0) + h m)/D ≤ x` and `m > 0`, then
`2 (√(x² + y²) - x)/y² ≤ χ/m² + S_v/(D² y²)` for every `y > 0`. -/
theorem Model.mode_bound (hX : X.Admissible) (a : Fin (p + 1)) (k : Fin d → ℝ) (hk : IsMode X.Len k) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hm : 0 < X.mag) (hK : (max (X.K a k) 0 + X.h * X.mag) / X.D ≤ x) :
    wf x y ≤ X.chi a k / X.mag ^ 2 + X.Sv a k / (X.D ^ 2 * y ^ 2) := by
  have hD := hX.D_pos
  have h1 := (quad_I_aux hX a k hk (max (X.K a k) 0) (le_max_left _ _)).2
  have h2 := cramer_rao_aux hX a k
  have hS := Sv_nonneg (X := X) a k
  have hI0 := I_nonneg (X := X) a k
  have hc0 := chi_nonneg (X := X) a k
  have hI : 0 < X.I a k := by
    rcases hI0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at h2; nlinarith [pow_pos hm 2]
  set s := X.Sv a k / (4 * X.D ^ 2) with hs
  have hs0 : 0 ≤ s := by positivity
  have e1 : √(X.Sv a k) / (2 * X.D) = √s := by
    rw [hs, Real.sqrt_div hS, show 4 * X.D ^ 2 = (2 * X.D) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [e1] at h1
  have h3 : X.I a k ≤ (√s + √(s + x)) ^ 2 := by
    refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    gcongr
  have h4 : 1 / (√s + √(s + x)) ^ 2 ≤ X.chi a k / X.mag ^ 2 := by
    refine (one_div_le_one_div_of_le hI h3).trans ?_
    rw [div_le_div_iff₀ hI (by positivity)]; linarith
  have h5 := (waterfill hx hs0 hy).1
  have h6 : 4 / y ^ 2 * s = X.Sv a k / (X.D ^ 2 * y ^ 2) := by rw [hs]; field_simp
  unfold wf
  linarith

end NoneqMW
