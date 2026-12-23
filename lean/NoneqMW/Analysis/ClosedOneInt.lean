-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Defs
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The integral `∫₀^∞ 2 (√(u^(2γ) + 1) - u^γ) du`

The value of the integral is `Igam γ`. The layer cake formula turns it into
`∫₀¹ ((1 - t²)/(2t))^(1/γ) dt`, a Beta integral, and the duplication formula of the Gamma function gives the result.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

noncomputable section

namespace NoneqMW.ClosedOne

/-- `φ(x) = √(x² + 1) - x` -/
def phi (x : ℝ) : ℝ := √(x ^ 2 + 1) - x

theorem phi_pos (x : ℝ) : 0 < phi x := by
  unfold phi
  have : x < √(x ^ 2 + 1) := by
    rcases lt_or_ge x 0 with h | h
    · exact h.trans_le (Real.sqrt_nonneg _)
    · exact (Real.lt_sqrt h).2 (by linarith)
  linarith

theorem phi_le_one {x : ℝ} (hx : 0 ≤ x) : phi x ≤ 1 := by
  unfold phi
  have : √(x ^ 2 + 1) ≤ x + 1 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  linarith

theorem two_phi_le_inv {x : ℝ} (hx : 0 < x) : 2 * phi x ≤ x⁻¹ := by
  unfold phi
  have h1 : √(x ^ 2 + 1) ≤ x + x⁻¹ / 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h2 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
    nlinarith [sq_nonneg (x⁻¹)]
  linarith

theorem lt_phi_iff {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) : t < phi x ↔ x < (1 - t ^ 2) / (2 * t) := by
  unfold phi
  rw [lt_sub_iff_add_lt, Real.lt_sqrt (by positivity), lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

theorem continuous_phi : Continuous phi := by
  unfold phi
  fun_prop

theorem measurable_phi_rpow (γ : ℝ) : Measurable fun u : ℝ => 2 * phi (u ^ γ) :=
  (continuous_phi.measurable.comp (measurable_id.pow_const γ)).const_mul 2

theorem integrableOn_phi_Ioc (γ U : ℝ) : IntegrableOn (fun u : ℝ => 2 * phi (u ^ γ)) (Ioc 0 U) := by
  refine Measure.integrableOn_of_bounded (M := 2) (by simp) (measurable_phi_rpow γ).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu => ?_)
  have h1 := phi_pos (u ^ γ)
  have h2 := phi_le_one (Real.rpow_nonneg hu.1.le γ)
  rw [Real.norm_of_nonneg (by positivity)]
  linarith

theorem phi_rpow_le {γ u : ℝ} (hu : 0 < u) : 2 * phi (u ^ γ) ≤ u ^ (-γ) := by
  rw [Real.rpow_neg hu.le]
  exact two_phi_le_inv (Real.rpow_pos_of_pos hu γ)

theorem integrableOn_phi_Ioi {γ U : ℝ} (hγ : 1 < γ) (hU : 0 < U) :
    IntegrableOn (fun u : ℝ => 2 * phi (u ^ γ)) (Ioi U) := by
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -γ) (by linarith) hU)
    (measurable_phi_rpow γ).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
  have h1 := phi_pos (u ^ γ)
  rw [Real.norm_of_nonneg (by positivity)]
  exact phi_rpow_le (hU.trans hu)

theorem integrableOn_phi {γ : ℝ} (hγ : 1 < γ) : IntegrableOn (fun u : ℝ => 2 * phi (u ^ γ)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  exact (integrableOn_phi_Ioc γ 1).union (integrableOn_phi_Ioi hγ one_pos)

/-- The tail of the integral. -/
theorem phi_tail {γ U : ℝ} (hγ : 1 < γ) (hU : 0 < U) :
    ∫ u in Ioi U, 2 * phi (u ^ γ) ≤ U ^ (1 - γ) / (γ - 1) := by
  have h1 : ∫ u in Ioi U, 2 * phi (u ^ γ) ≤ ∫ u in Ioi U, u ^ (-γ) :=
    setIntegral_mono_on (integrableOn_phi_Ioi hγ hU) (integrableOn_Ioi_rpow_of_lt (by linarith) hU)
      measurableSet_Ioi fun u hu => phi_rpow_le (hU.trans hu)
  rw [integral_Ioi_rpow_of_lt (by linarith) hU] at h1
  have h2 : -U ^ (-γ + 1) / (-γ + 1) = U ^ (1 - γ) / (γ - 1) := by
    rw [show -γ + 1 = -(γ - 1) by ring, neg_div_neg_eq, show -(γ - 1) = 1 - γ by ring]
  linarith

/-- The Beta integral with real exponents. -/
theorem integral_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ (a - 1) * (1 - x) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have h := ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb
  rw [ProbabilityTheory.beta] at h
  have h1 : Complex.betaIntegral a b = ((∫ x in Ioo (0 : ℝ) 1, x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have h3 : (0 : ℝ) ≤ 1 - x := by linarith [hx.2]
    push_cast [Complex.ofReal_cpow hx.1.le, Complex.ofReal_cpow h3]
    rfl
  rw [h, h1, Complex.ofReal_re]

theorem integral_phi_layer {γ : ℝ} (hγ : 1 < γ) :
    ∫ u in Ioi (0 : ℝ), phi (u ^ γ) = ∫ t in Ioo (0 : ℝ) 1, ((1 - t ^ 2) / (2 * t)) ^ (1 / γ) := by
  have hγ0 : 0 < γ := by linarith
  have hint : Integrable (fun u : ℝ => phi (u ^ γ)) (volume.restrict (Ioi 0)) := by
    have := (integrableOn_phi hγ).const_mul (1 / 2)
    refine this.congr (Eventually.of_forall fun u => ?_)
    simp only
    ring
  rw [hint.integral_eq_integral_meas_lt (Eventually.of_forall fun u => (phi_pos _).le)]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [indicator_apply, mem_Ioi, mem_Ioo]
  by_cases ht : 0 < t
  · have hset : {u : ℝ | t < phi (u ^ γ)} ∩ Ioi 0 = {u : ℝ | 0 < u ∧ u ^ γ < (1 - t ^ 2) / (2 * t)} := by
      ext u
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, (lt_phi_iff ht (Real.rpow_nonneg h2.le γ)).1 h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(lt_phi_iff ht (Real.rpow_nonneg h1.le γ)).2 h2, h1⟩
    rw [ite_eq_left ht, measureReal_restrict_apply' measurableSet_Ioi, hset]
    by_cases ht1 : t < 1
    · have hq : 0 < (1 - t ^ 2) / (2 * t) := div_pos (by nlinarith) (by positivity)
      have hset2 : {u : ℝ | 0 < u ∧ u ^ γ < (1 - t ^ 2) / (2 * t)} =
          Ioo 0 (((1 - t ^ 2) / (2 * t)) ^ (1 / γ)) := by
        ext u
        simp only [mem_ofPred_eq, mem_Ioo]
        refine and_congr_right fun hu => ?_
        rw [one_div]
        exact (Real.lt_rpow_inv_iff_of_pos hu.le hq.le hγ0).symm
      rw [hset2, ite_eq_left ⟨ht, ht1⟩]
      simp [measureReal_def, Real.volume_Ioo, Real.rpow_nonneg hq.le]
    · have hq : (1 - t ^ 2) / (2 * t) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
      have hset2 : {u : ℝ | 0 < u ∧ u ^ γ < (1 - t ^ 2) / (2 * t)} = ∅ := by
        ext u
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
        exact fun hu => hq.trans (Real.rpow_nonneg hu.le γ)
      rw [hset2, ite_eq_right (fun h => ht1 h.2)]
      simp
  · rw [ite_eq_right ht, ite_eq_right (fun h => ht h.1)]

theorem integral_layer_beta {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∫ t in Ioo (0 : ℝ) 1, ((1 - t ^ 2) / (2 * t)) ^ p =
      (2 : ℝ) ^ (-p) / 2 * (Real.Gamma (1 / 2 - p / 2) * Real.Gamma (p + 1) / Real.Gamma (1 / 2 - p / 2 + (p + 1))) := by
  rw [← integral_beta (by linarith) (by linarith), ← integral_indicator (f := fun x : ℝ => x ^ _ * _) measurableSet_Ioo]
  have h0 : ∀ f : ℝ → ℝ, ∫ x, (Ioo (0 : ℝ) 1).indicator f x = ∫ x in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator f x := by
    intro f
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : 0 < x
    · simp [hx]
    · simp [hx]
  rw [h0, ← integral_comp_rpow_Ioi_of_pos (p := 2) two_pos, ← integral_const_mul, ← integral_indicator measurableSet_Ioo,
    h0]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) < t := ht
  have hiff : t ^ (2 : ℝ) ∈ Ioo (0 : ℝ) 1 ↔ t ∈ Ioo (0 : ℝ) 1 := by
    rw [Real.rpow_two]
    constructor
    · rintro ⟨_, h2⟩
      exact ⟨ht0, by nlinarith⟩
    · rintro ⟨_, h2⟩
      exact ⟨by positivity, by nlinarith⟩
  by_cases h1 : t ∈ Ioo (0 : ℝ) 1
  · simp only [indicator_of_mem h1, indicator_of_mem (hiff.2 h1), smul_eq_mul]
    have h2 : 0 ≤ 1 - t ^ 2 := by nlinarith [h1.2]
    rw [Real.div_rpow h2 (by positivity), Real.mul_rpow two_pos.le ht0.le, ← Real.rpow_mul ht0.le, Real.rpow_two,
      Real.rpow_neg two_pos.le, show p + 1 - 1 = p by ring,
      show 2 * (1 / 2 - p / 2 - 1) = -p - 1 by ring, Real.rpow_sub ht0 (-p) 1, Real.rpow_neg ht0.le,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    have h3 := (Real.rpow_pos_of_pos ht0 p).ne'
    have h4 := (Real.rpow_pos_of_pos (two_pos (α := ℝ)) p).ne'
    field_simp
  · simp only [indicator_of_notMem h1, indicator_of_notMem (fun h => h1 (hiff.1 h)), smul_zero, mul_zero]

/-- The value of the integral over the half line. -/
theorem integral_phi {γ : ℝ} (hγ : 1 < γ) : ∫ u in Ioi (0 : ℝ), 2 * phi (u ^ γ) = Igam γ := by
  have hγ0 : 0 < γ := by linarith
  have hx0 : 0 < 1 / (2 * γ) := by positivity
  have hp1 : 1 / γ < 1 := by rw [div_lt_one hγ0]; exact hγ
  rw [integral_const_mul, integral_phi_layer hγ, integral_layer_beta (by positivity) hp1, Igam]
  have e1 : 1 / γ = 2 * (1 / (2 * γ)) := by field_simp
  have e2 : γ + 1 = (1 / 2 + 1 / (2 * γ)) / (1 / (2 * γ)) := by field_simp
  rw [e1, e2]
  generalize 1 / (2 * γ) = x at hx0 e1
  have hx1 : 2 * x < 1 := by linarith
  have g1 : Real.Gamma (2 * x + 1) = 2 * x * Real.Gamma (2 * x) := Real.Gamma_add_one (by positivity)
  have g2 : Real.Gamma (1 / 2 - 2 * x / 2 + (2 * x + 1)) = (x + 1 / 2) * Real.Gamma (x + 1 / 2) := by
    rw [← Real.Gamma_add_one (by positivity)]
    congr 1
    ring
  have g3 := Real.Gamma_mul_Gamma_add_half x
  have g4 : (2 : ℝ) ^ (1 - 2 * x) = 2 * (2 : ℝ) ^ (-(2 * x)) := by
    rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
  have hs : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hG : Real.Gamma (x + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [g1, g2, show 2 * x / 2 = x by ring]
  rw [g4] at g3
  have hx2 : x + 1 / 2 ≠ 0 := by positivity
  have hx3 : 1 / 2 + x ≠ 0 := by positivity
  rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
  have hxx : x⁻¹ * x = 1 := inv_mul_cancel₀ hx0.ne'
  have : (1 / 2 + x) / x * √Real.pi = (x + 1 / 2) * √Real.pi * x⁻¹ := by ring
  rw [this]
  linear_combination (-(Real.Gamma (1 / 2 - x)) * (x + 1 / 2)) * g3 +
    (Real.Gamma (1 / 2 - x) * (x + 1 / 2) * √Real.pi * 2 * (2 : ℝ) ^ (-(2 * x)) * Real.Gamma (2 * x)) * hxx

/-- The integral over `(0, U]` differs from `Igam γ` by at most `U^(1-γ)/(γ-1)`. -/
theorem phi_Ioc {γ U : ℝ} (hγ : 1 < γ) (hU : 0 < U) :
    Igam γ - U ^ (1 - γ) / (γ - 1) ≤ ∫ u in Ioc 0 U, 2 * phi (u ^ γ) := by
  have h1 := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (integrableOn_phi_Ioc γ U)
    (integrableOn_phi_Ioi hγ hU)
  rw [Ioc_union_Ioi_eq_Ioi hU.le, integral_phi hγ] at h1
  linarith [phi_tail hγ hU]

theorem wf_mul (x : ℝ) {s : ℝ} (hs : 0 < s) : wf (s * x) s = 1 / s * (2 * phi x) := by
  have h : √((s * x) ^ 2 + s ^ 2) = s * √(x ^ 2 + 1) := by
    rw [show (s * x) ^ 2 + s ^ 2 = s ^ 2 * (x ^ 2 + 1) by ring, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  rw [wf, phi, h]
  field_simp

/-- Scaling of the integral over an interval. -/
theorem integral_scale (f : ℝ → ℝ) {b : ℝ} (hb : 0 < b) (Λ : ℝ) :
    ∫ x in Ioc 0 Λ, f (b * x) = b⁻¹ * ∫ u in Ioc 0 (b * Λ), f u := by
  have h := integral_comp_mul_left_Ioi ((Iic (b * Λ)).indicator f) 0 hb
  rw [mul_zero, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic] at h
  rw [← smul_eq_mul, ← h, ← Ioi_inter_Iic, ← setIntegral_indicator measurableSet_Iic]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [indicator_apply, mem_Iic, mul_le_mul_iff_right₀ hb]

/-- A function of `|k|` over an interval of wavevectors. -/
theorem integral_fin_one (f : ℝ → ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∫ k in {k : Fin 1 → ℝ | sq k ≤ Λ ^ 2}, f (√(sq k)) = 2 * ∫ x in Ioc 0 Λ, f x := by
  have hmp := volume_preserving_funUnique (Fin 1) ℝ
  have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) (fun x => f |x|)
    {x : ℝ | x ^ 2 ≤ Λ ^ 2}
  have hsq : ∀ k : Fin 1 → ℝ, sq k = (MeasurableEquiv.funUnique (Fin 1) ℝ k) ^ 2 := by
    intro k
    simp [sq]
  have h2 : {k : Fin 1 → ℝ | sq k ≤ Λ ^ 2} =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' {x : ℝ | x ^ 2 ≤ Λ ^ 2} := by
    ext k
    simp only [mem_ofPred_eq, mem_preimage, hsq]
  have h3 : (fun k : Fin 1 → ℝ => f (√(sq k))) = fun k => f |MeasurableEquiv.funUnique (Fin 1) ℝ k| := by
    funext k
    rw [hsq, Real.sqrt_sq_eq_abs]
  rw [h2, h3]
  refine h1.trans ?_
  rw [← integral_indicator (measurableSet_le (by fun_prop) (by fun_prop))]
  have h4 : ({x : ℝ | x ^ 2 ≤ Λ ^ 2}.indicator fun x => f |x|) = fun x => (Iic Λ).indicator f |x| := by
    funext x
    have : x ^ 2 ≤ Λ ^ 2 ↔ |x| ≤ Λ := by rw [sq_le_sq, abs_of_pos hΛ]
    simp only [indicator_apply, mem_ofPred_eq, mem_Iic, this]
  rw [h4, integral_comp_abs, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]

end NoneqMW.ClosedOne
