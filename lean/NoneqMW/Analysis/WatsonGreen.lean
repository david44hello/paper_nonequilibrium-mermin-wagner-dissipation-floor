-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# One-dimensional integrals behind the square-lattice Green's function

The inner integral of the Green's function is `∫_{-π}^{π} dx / (a - 2 cos x) = 2π / √(a² - 4)`. The outer integral becomes
`M(η) = ∫₀^{π/2} dθ / (√(sin² θ + η) √(1 + η + sin² θ))` with `η = δ/4`. Its integrand is `cos θ / √(sin² θ + η)`, which
integrates to `arsinh (1/√η)`, plus a term that tends to the smooth function
`q(θ) = (1/√(1 + sin² θ) - cos θ) / sin θ` with the antiderivative `-ln (√(1 + sin² θ) + cos θ)`.
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace NoneqMW

namespace Watson

/-! ## The inner integral -/

/-- The Poisson kernel has integral `2π`. -/
lemma integral_poisson {b : ℝ} (hb0 : 0 < b) (hb : b < 1) :
    ∫ x in (-Real.pi)..Real.pi, (1 - b ^ 2) / (1 - 2 * b * Real.cos x + b ^ 2) = 2 * Real.pi := by
  have h1 : ∀ x, 0 < 1 - b * Real.cos x := fun x => by nlinarith [Real.cos_le_one x]
  have h2 : ∀ x, 0 < 1 - 2 * b * Real.cos x + b ^ 2 := fun x => by
    nlinarith [Real.cos_le_one x, sq_pos_of_pos (sub_pos.2 hb)]
  have hd : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun x => x + 2 * Real.arctan (b * Real.sin x / (1 - b * Real.cos x)))
        ((1 - b ^ 2) / (1 - 2 * b * Real.cos x + b ^ 2)) x := by
    intro x _
    have h3 := ((Real.hasDerivAt_sin x).const_mul b).div (((Real.hasDerivAt_cos x).const_mul b).const_sub 1) (h1 x).ne'
    have h4 := (hasDerivAt_id x).add (h3.arctan.const_mul 2)
    refine h4.congr_deriv ?_
    have h5 := h1 x
    have h6 := h2 x
    have h7 := Real.sin_sq_add_cos_sq x
    have h8 : 1 + (b * Real.sin x / (1 - b * Real.cos x)) ^ 2 =
        (1 - 2 * b * Real.cos x + b ^ 2) / (1 - b * Real.cos x) ^ 2 := by
      field_simp
      linear_combination b ^ 2 * h7
    simp only [Pi.div_apply]
    rw [h8]
    field_simp
    linear_combination (-2 * b ^ 2) * h7
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp
    ring
  · refine Continuous.intervalIntegrable ?_ _ _
    exact continuous_const.div (by fun_prop) fun x => (h2 x).ne'

/-- The integral over one momentum component. -/
lemma integral_inv_sub_cos {a : ℝ} (ha : 2 < a) :
    ∫ x in (-Real.pi)..Real.pi, 1 / (a - 2 * Real.cos x) = 2 * Real.pi / √(a ^ 2 - 4) := by
  have h0 : 0 < a ^ 2 - 4 := by nlinarith
  set w := √(a ^ 2 - 4) with hw
  have hw2 : w ^ 2 = a ^ 2 - 4 := Real.sq_sqrt h0.le
  have hw0 : 0 < w := Real.sqrt_pos.2 h0
  have hwa : w < a := by nlinarith
  have hwa' : a - 2 < w := by
    by_contra h
    push Not at h
    nlinarith
  have hb0 : 0 < (a - w) / 2 := by linarith
  have hb1 : (a - w) / 2 < 1 := by linarith
  have h3 : ∀ x, 0 < a - 2 * Real.cos x := fun x => by linarith [Real.cos_le_one x]
  have h4 := integral_poisson hb0 hb1
  have h5 : ∀ x, (1 - ((a - w) / 2) ^ 2) / (1 - 2 * ((a - w) / 2) * Real.cos x + ((a - w) / 2) ^ 2) =
      w * (1 / (a - 2 * Real.cos x)) := by
    intro x
    have h6 : 1 - 2 * ((a - w) / 2) * Real.cos x + ((a - w) / 2) ^ 2 = (a - w) / 2 * (a - 2 * Real.cos x) := by
      linear_combination hw2 / 4
    have h7 : 1 - ((a - w) / 2) ^ 2 = (a - w) / 2 * w := by linear_combination hw2 / 4
    have h8 := h3 x
    have h9 : a - w ≠ 0 := by linarith
    rw [h6, h7]
    field_simp
  simp only [h5] at h4
  rw [intervalIntegral.integral_const_mul] at h4
  rw [eq_div_iff hw0.ne', mul_comm]
  exact h4

/-! ## The outer integral -/

/-- The remaining integral in the variable `θ = k_x / 2`. -/
def M (η : ℝ) : ℝ := ∫ θ in (0 : ℝ)..(Real.pi / 2), 1 / (√(Real.sin θ ^ 2 + η) * √(1 + η + Real.sin θ ^ 2))

/-- The integral over the second momentum component in the variable `θ = k_x / 2`. -/
lemma integral_outer {δ : ℝ} (hδ : 0 < δ) :
    ∫ x in (-Real.pi)..Real.pi, 2 * Real.pi / √((4 + δ - 2 * Real.cos x) ^ 2 - 4) = 2 * Real.pi * M (δ / 4) := by
  have h0 : ∀ x, 0 < (4 + δ - 2 * Real.cos x) ^ 2 - 4 := fun x => by nlinarith [Real.cos_le_one x]
  have hc : Continuous fun x => 2 * Real.pi / √((4 + δ - 2 * Real.cos x) ^ 2 - 4) :=
    continuous_const.div (by fun_prop) fun x => (Real.sqrt_pos.2 (h0 x)).ne'
  have h1 : ∫ x in (-Real.pi)..0, 2 * Real.pi / √((4 + δ - 2 * Real.cos x) ^ 2 - 4) =
      ∫ x in (0 : ℝ)..Real.pi, 2 * Real.pi / √((4 + δ - 2 * Real.cos x) ^ 2 - 4) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi)
      fun x => 2 * Real.pi / √((4 + δ - 2 * Real.cos x) ^ 2 - 4)
    simp only [Real.cos_neg, neg_zero] at this
    exact this.symm
  have h2 := intervalIntegral.integral_comp_mul_left (a := 0) (b := Real.pi / 2)
    (fun x => 2 * Real.pi / √((4 + δ - 2 * Real.cos x) ^ 2 - 4)) (two_ne_zero' ℝ)
  rw [mul_zero, mul_div_cancel₀ Real.pi (two_ne_zero' ℝ), smul_eq_mul] at h2
  have h3 : ∀ θ, 2 * Real.pi / √((4 + δ - 2 * Real.cos (2 * θ)) ^ 2 - 4) =
      Real.pi / 2 * (1 / (√(Real.sin θ ^ 2 + δ / 4) * √(1 + δ / 4 + Real.sin θ ^ 2))) := by
    intro θ
    have h4 : (4 + δ - 2 * Real.cos (2 * θ)) ^ 2 - 4 =
        4 ^ 2 * ((Real.sin θ ^ 2 + δ / 4) * (1 + δ / 4 + Real.sin θ ^ 2)) := by
      rw [Real.cos_two_mul, Real.cos_sq']
      ring
    rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), Real.sqrt_mul (by positivity)]
    have h5 : 0 < √(Real.sin θ ^ 2 + δ / 4) := Real.sqrt_pos.2 (by positivity)
    have h6 : 0 < √(1 + δ / 4 + Real.sin θ ^ 2) := Real.sqrt_pos.2 (by positivity)
    field_simp
    norm_num
  simp only [h3] at h2
  rw [intervalIntegral.integral_const_mul] at h2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _) (b := 0),
    h1, M]
  linarith

/-! ## Asymptotics of the outer integral -/

/-- The smooth remainder `q(θ) = (1/r - cos θ) / sin θ` with `r = √(1 + sin² θ)`, written without a quotient by
`sin θ`. -/
def q (θ : ℝ) : ℝ :=
  Real.sin θ * (√(1 + Real.sin θ ^ 2) - Real.cos θ) / (√(1 + Real.sin θ ^ 2) * (√(1 + Real.sin θ ^ 2) + Real.cos θ))

lemma one_le_r (θ : ℝ) : 1 ≤ √(1 + Real.sin θ ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (Real.sin θ)])

lemma r_sq (θ : ℝ) : √(1 + Real.sin θ ^ 2) ^ 2 = 1 + Real.sin θ ^ 2 := Real.sq_sqrt (by positivity)

lemma r_add_cos_pos {θ : ℝ} (hθ : 0 ≤ Real.cos θ) : 0 < √(1 + Real.sin θ ^ 2) + Real.cos θ := by
  linarith [one_le_r θ]

lemma hasDerivAt_neg_log {θ : ℝ} (hθ : 0 ≤ Real.cos θ) :
    HasDerivAt (fun θ => -Real.log (√(1 + Real.sin θ ^ 2) + Real.cos θ)) (q θ) θ := by
  have h0 : (0 : ℝ) < 1 + Real.sin θ ^ 2 := by positivity
  have h1 : HasDerivAt (fun θ => √(1 + Real.sin θ ^ 2))
      ((2 * Real.sin θ * Real.cos θ) / (2 * √(1 + Real.sin θ ^ 2))) θ := by
    have := (((Real.hasDerivAt_sin θ).pow 2).const_add 1).sqrt (by simpa using h0.ne')
    simpa using this
  have h2 := ((h1.add (Real.hasDerivAt_cos θ)).log (r_add_cos_pos hθ).ne').neg
  refine h2.congr_deriv ?_
  have h3 := one_le_r θ
  have h4 := r_add_cos_pos hθ
  simp only [q, Pi.add_apply]
  generalize √(1 + Real.sin θ ^ 2) = r at *
  have h5 : r ≠ 0 := by linarith
  have h6 := h4.ne'
  field_simp
  ring

lemma cos_nonneg_of_mem {θ : ℝ} (hθ : θ ∈ Set.uIcc 0 (Real.pi / 2)) : 0 ≤ Real.cos θ := by
  rw [Set.uIcc_of_le (by positivity)] at hθ
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hθ.1, Real.pi_pos]) hθ.2

lemma sin_nonneg_of_mem {θ : ℝ} (hθ : θ ∈ Set.uIcc 0 (Real.pi / 2)) : 0 ≤ Real.sin θ := by
  rw [Set.uIcc_of_le (by positivity)] at hθ
  exact Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])

lemma intervalIntegrable_q : IntervalIntegrable q volume 0 (Real.pi / 2) := by
  refine ContinuousOn.intervalIntegrable fun θ hθ => ContinuousAt.continuousWithinAt ?_
  have h1 := one_le_r θ
  have h2 := r_add_cos_pos (cos_nonneg_of_mem hθ)
  unfold q
  exact ContinuousAt.div (by fun_prop) (by fun_prop) (mul_pos (by linarith) h2).ne'

lemma integral_q : ∫ θ in (0 : ℝ)..(Real.pi / 2), q θ = Real.log 2 / 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ hθ => hasDerivAt_neg_log (cos_nonneg_of_mem hθ))
    intervalIntegrable_q]
  norm_num
  rw [Real.log_sqrt (by norm_num)]
  ring

lemma sqrt_pos_of {η : ℝ} (hη : 0 < η) (θ : ℝ) : 0 < √(Real.sin θ ^ 2 + η) := Real.sqrt_pos.2 (by positivity)

lemma continuous_cos_div {η : ℝ} (hη : 0 < η) : Continuous fun θ => Real.cos θ / √(Real.sin θ ^ 2 + η) :=
  Real.continuous_cos.div (by fun_prop) fun θ => (sqrt_pos_of hη θ).ne'

lemma integral_cos_div {η : ℝ} (hη : 0 < η) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ / √(Real.sin θ ^ 2 + η) = Real.arsinh (1 / √η) := by
  have hs : 0 < √η := Real.sqrt_pos.2 hη
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => Real.arsinh (Real.sin θ / √η)) (fun θ _ => ?_)
    ((continuous_cos_div hη).intervalIntegrable _ _)]
  · simp
  · refine (((Real.hasDerivAt_sin θ).div_const _).arsinh).congr_deriv ?_
    have h1 : 1 + (Real.sin θ / √η) ^ 2 = (Real.sin θ ^ 2 + η) / η := by
      rw [div_pow, Real.sq_sqrt hη.le]
      field_simp
      ring
    rw [h1, Real.sqrt_div (by positivity), smul_eq_mul]
    have := sqrt_pos_of hη θ
    field_simp

lemma continuous_M {η : ℝ} (hη : 0 < η) :
    Continuous fun θ => 1 / (√(Real.sin θ ^ 2 + η) * √(1 + η + Real.sin θ ^ 2)) :=
  continuous_const.div (by fun_prop) fun θ =>
    (mul_pos (sqrt_pos_of hη θ) (Real.sqrt_pos.2 (by positivity))).ne'

/-- The algebra behind the two pointwise bounds. -/
lemma pointwise {s c r p R η : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) (hη : 0 < η) (hη1 : η ≤ 1) (hr : 1 ≤ r) (hp : 0 < p)
    (hR : 0 < R) (h1 : s ^ 2 + c ^ 2 = 1) (h2 : r ^ 2 = 1 + s ^ 2) (h3 : p ^ 2 = s ^ 2 + η)
    (h4 : R ^ 2 = 1 + η + s ^ 2) :
    1 / (p * R) ≤ c / p + s * (r - c) / (r * (r + c)) ∧
      c / p + s * (r - c) / (r * (r + c)) ≤ (1 + 4 * η) * (1 / (p * R)) := by
  have hr0 : 0 < r := by linarith
  have hrc : 0 < r + c := by linarith
  have hrR : r ≤ R := by nlinarith
  have hsp : s ≤ p := by nlinarith
  have hc1 : c ≤ 1 := by nlinarith
  have hR2 : R ≤ 2 := by nlinarith
  set Q := s * (r - c) / (r * (r + c)) with hQ
  have hQ0 : 0 ≤ Q := div_nonneg (mul_nonneg hs (by linarith)) (by positivity)
  have hQs : Q ≤ s := by
    rw [hQ, div_le_iff₀ (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ hs
    nlinarith
  have hid : 1 / r = c + s * Q := by
    rw [hQ]
    field_simp
    linear_combination (-c) * h2 + (-r) * h1
  have hid' : 1 / (p * r) = c / p + s / p * Q := by
    rw [← div_div, div_right_comm, hid]
    ring
  constructor
  · calc 1 / (p * R) ≤ 1 / (p * r) := by gcongr
      _ = c / p + s / p * Q := hid'
      _ ≤ c / p + 1 * Q := by
        gcongr
        exact (div_le_one hp).2 hsp
      _ = _ := by ring
  · have h5 : 1 / r - η ≤ 1 / R := by
      have h6 : 1 / r - 1 / R = η / (r * R * (R + r)) := by
        field_simp
        linear_combination h4 - h2
      have h7 : η / (r * R * (R + r)) ≤ η := by
        refine div_le_self hη.le ?_
        have : 1 ≤ r * R := by nlinarith
        nlinarith
      linarith
    have h8 : (p - s) * Q ≤ η := by
      have : (p - s) * Q ≤ (p - s) * s := mul_le_mul_of_nonneg_left hQs (by linarith)
      nlinarith
    have h9 : 1 / 2 ≤ 1 / R := one_div_le_one_div_of_le hR hR2
    have h10 : c + p * Q ≤ (1 + 4 * η) * (1 / R) := by nlinarith
    calc c / p + Q = (c + p * Q) / p := by field_simp
      _ ≤ (1 + 4 * η) * (1 / R) / p := by gcongr
      _ = _ := by field_simp

lemma M_bounds {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    M η ≤ Real.arsinh (1 / √η) + Real.log 2 / 2 ∧
      Real.arsinh (1 / √η) + Real.log 2 / 2 ≤ (1 + 4 * η) * M η := by
  have hpi := Real.pi_pos
  have hi1 := (continuous_cos_div hη).intervalIntegrable (μ := volume) 0 (Real.pi / 2)
  have hi2 := (continuous_M hη).intervalIntegrable (μ := volume) 0 (Real.pi / 2)
  have hpt : ∀ θ ∈ Set.Icc 0 (Real.pi / 2),
      1 / (√(Real.sin θ ^ 2 + η) * √(1 + η + Real.sin θ ^ 2)) ≤ Real.cos θ / √(Real.sin θ ^ 2 + η) + q θ ∧
      Real.cos θ / √(Real.sin θ ^ 2 + η) + q θ ≤
        (1 + 4 * η) * (1 / (√(Real.sin θ ^ 2 + η) * √(1 + η + Real.sin θ ^ 2))) := by
    intro θ hθ
    rw [← Set.uIcc_of_le (by positivity)] at hθ
    exact pointwise (sin_nonneg_of_mem hθ) (cos_nonneg_of_mem hθ) hη hη1 (one_le_r θ) (sqrt_pos_of hη θ)
      (Real.sqrt_pos.2 (by positivity)) (Real.sin_sq_add_cos_sq θ) (r_sq θ) (Real.sq_sqrt (by positivity))
      (Real.sq_sqrt (by positivity))
  rw [← integral_cos_div hη, ← integral_q, ← intervalIntegral.integral_add hi1 intervalIntegrable_q, M,
    ← intervalIntegral.integral_const_mul]
  exact ⟨intervalIntegral.integral_mono_on (by positivity) hi2 (hi1.add intervalIntegrable_q) fun θ hθ => (hpt θ hθ).1,
    intervalIntegral.integral_mono_on (by positivity) (hi1.add intervalIntegrable_q) (hi2.const_mul _)
      fun θ hθ => (hpt θ hθ).2⟩

/-- `arsinh (1/u) = ln (2/u) + O(u²)` -/
lemma arsinh_bounds {u : ℝ} (hu : 0 < u) :
    Real.log (2 / u) ≤ Real.arsinh (1 / u) ∧ Real.arsinh (1 / u) ≤ Real.log (2 / u) + u ^ 2 / 4 := by
  have h1 : √(1 + (1 / u) ^ 2) = √(1 + u ^ 2) / u := by
    rw [show 1 + (1 / u) ^ 2 = (1 + u ^ 2) / u ^ 2 by field_simp; ring, Real.sqrt_div (by positivity),
      Real.sqrt_sq hu.le]
  have h2 : 1 ≤ √(1 + u ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg u])
  have h3 : √(1 + u ^ 2) ≤ 1 + u ^ 2 / 2 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (u ^ 2)]⟩
  have h4 : 1 / u + √(1 + (1 / u) ^ 2) = 2 / u * ((1 + √(1 + u ^ 2)) / 2) := by
    rw [h1]
    field_simp
  rw [Real.arsinh, h4, Real.log_mul (by positivity) (by positivity)]
  have h5 : 0 ≤ Real.log ((1 + √(1 + u ^ 2)) / 2) := Real.log_nonneg (by linarith)
  have h6 := Real.log_le_sub_one_of_pos (show 0 < (1 + √(1 + u ^ 2)) / 2 by positivity)
  constructor <;> linarith

/-- The outer integral up to `O(δ ln δ)`. -/
lemma M_asymp {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    |M (δ / 4) - Real.log (32 / δ) / 2| ≤ 4 * (δ * -Real.log δ) := by
  obtain ⟨h1, h2⟩ := M_bounds (show 0 < δ / 4 by positivity) (by linarith)
  have hs : 0 < √(δ / 4) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨h3, h4⟩ := arsinh_bounds hs
  rw [Real.sq_sqrt (by positivity)] at h4
  have h5 : Real.log (2 / √(δ / 4)) + Real.log 2 / 2 = Real.log (32 / δ) / 2 := by
    rw [Real.log_div (by norm_num) hs.ne', Real.log_sqrt (by positivity), Real.log_div hδ.ne' (by norm_num),
      Real.log_div (by norm_num) hδ.ne', show (32 : ℝ) = 2 ^ 5 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hl2 := Real.log_two_lt_d9
  have h6 : 1 ≤ -Real.log δ := by
    have h7 : Real.log δ ≤ Real.log (1 / 4) := Real.log_le_log hδ hδ1
    rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow] at h7
    have := Real.log_two_gt_d9
    push_cast at h7
    linarith
  have h8 : Real.log (32 / δ) = 5 * Real.log 2 + -Real.log δ := by
    rw [Real.log_div (by norm_num) hδ.ne', show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    push_cast
    ring
  have h9 : M (δ / 4) ≤ Real.log (32 / δ) / 2 + δ / 16 := by linarith
  have h10 : Real.log (32 / δ) / 2 ≤ (1 + δ) * M (δ / 4) := by
    have : 1 + 4 * (δ / 4) = 1 + δ := by ring
    rw [this] at h2
    linarith
  generalize -Real.log δ = L at *
  have h11 : δ * 1 ≤ δ * L := mul_le_mul_of_nonneg_left h6 hδ.le
  have h12 : δ * M (δ / 4) ≤ δ * (3 * L) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
  rw [abs_le]
  constructor <;> nlinarith

end Watson

end NoneqMW
