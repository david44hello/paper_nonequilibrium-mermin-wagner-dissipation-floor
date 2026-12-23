-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Proofs.Law
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Second moments of the Fourier observables, and Theorem 3.1(1)-(3)
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

namespace NoneqMW.Model

variable {p d : ℕ} {ι W : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace W] {X : Model p d ι W}

/-- The phase `k · r_j`. -/
def ph (X : Model p d ι W) (k : Fin d → ℝ) (w : W) (j : ι) : ℝ := ∑ c, k c * X.pos w j c

theorem measurable_ph (hX : X.Admissible) (k : Fin d → ℝ) (j : ι) :
    Measurable fun q : Conf p ι × W => X.ph k q.2 j := by
  unfold ph
  exact Finset.measurable_sum _ fun c _ => ((hX.pos_meas j c).comp measurable_snd).const_mul _

theorem ph_neg (k : Fin d → ℝ) (w : W) (j : ι) : X.ph (-k) w j = -X.ph k w j := by
  simp [ph, Finset.sum_neg_distrib]

theorem N_nonneg : 0 ≤ X.N := by unfold N; positivity

theorem invN_sq : ((√X.N)⁻¹ * (√X.N)⁻¹ : ℝ) = 1 / X.N := by
  rw [← mul_inv, Real.mul_self_sqrt N_nonneg, one_div]

theorem four_neg (g : ι → Conf p ι × W → ℝ) (k : Fin d → ℝ) (q : Conf p ι × W) :
    X.four g (-k) q = conj (X.four g k q) := by
  simp only [four, map_mul, map_sum, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib, Complex.ofReal_neg, mul_neg]

/-- A product of Fourier sums at opposite wavevectors is a double sum. -/
theorem four_mul_neg (g g' : ι → Conf p ι × W → ℝ) (k : Fin d → ℝ) (q : Conf p ι × W) :
    X.four g k q * X.four g' (-k) q = ((1 / X.N : ℝ) : ℂ) *
      ∑ i, ∑ j, Complex.exp (((X.ph k q.2 i - X.ph k q.2 j : ℝ) : ℂ) * Complex.I) * ((g i q * g' j q : ℝ) : ℂ) := by
  rw [← invN_sq, four, four, mul_mul_mul_comm, Finset.sum_mul_sum, Complex.ofReal_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change Complex.exp (Complex.I * (X.ph k q.2 i : ℝ)) * _ * (Complex.exp (Complex.I * (X.ph (-k) q.2 j : ℝ)) * _) = _
  rw [mul_mul_mul_comm, ← Complex.exp_add, ph_neg, ← Complex.ofReal_mul]
  congr 2
  push_cast; ring

/-- The real part of a product of Fourier sums is a double sum with cosines. -/
theorem four_mul_neg_re (g g' : ι → Conf p ι × W → ℝ) (k : Fin d → ℝ) (q : Conf p ι × W) :
    (X.four g k q * X.four g' (-k) q).re =
      1 / X.N * ∑ i, ∑ j, Real.cos (X.ph k q.2 i - X.ph k q.2 j) * (g i q * g' j q) := by
  rw [four_mul_neg, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]

theorem norm_four_sq (g : ι → Conf p ι × W → ℝ) (k : Fin d → ℝ) (q : Conf p ι × W) :
    ‖X.four g k q‖ ^ 2 = (X.four g k q * X.four g (-k) q).re := by
  rw [four_neg, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-! ## Integrability -/

theorem aesm_four (hX : X.Admissible) {g : ι → Conf p ι × W → ℝ} (hg : ∀ j, AEStronglyMeasurable (g j) X.law)
    (k : Fin d → ℝ) : AEStronglyMeasurable (X.four g k) X.law := by
  unfold four
  refine (Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_).const_mul _
  refine AEStronglyMeasurable.mul ?_ (Complex.continuous_ofReal.comp_aestronglyMeasurable (hg j))
  have h := measurable_ph hX k j
  exact (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h).const_mul Complex.I)).aestronglyMeasurable

theorem memLp_four (hX : X.Admissible) {g : ι → Conf p ι × W → ℝ} (hg : ∀ j, MemLp (g j) 2 X.law)
    (k : Fin d → ℝ) : MemLp (X.four g k) 2 X.law := by
  have h1 : ∀ j, MemLp (fun q : Conf p ι × W => Complex.exp (Complex.I * (X.ph k q.2 j : ℝ)) * (g j q : ℂ)) 2 X.law := by
    intro j
    refine (hg j).mono ?_ (Eventually.of_forall fun q => ?_)
    · have h := measurable_ph hX k j
      exact (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h).const_mul
        Complex.I)).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable (hg j).aestronglyMeasurable)
    · rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have h2 : MemLp (fun q : Conf p ι × W =>
      ∑ j, Complex.exp (Complex.I * (X.ph k q.2 j : ℝ)) * (g j q : ℂ)) 2 X.law :=
    memLp_finsetSum Finset.univ fun j _ => h1 j
  exact h2.const_mul (((√X.N)⁻¹ : ℝ) : ℂ)

theorem integrable_cos_mul (hX : X.Admissible) (k : Fin d → ℝ) (i j : ι) {f : Conf p ι × W → ℝ}
    (hf : Integrable f X.law) :
    Integrable (fun q => Real.cos (X.ph k q.2 i - X.ph k q.2 j) * f q) X.law := by
  refine hf.bdd_mul (c := 1) ?_ (Eventually.of_forall fun q => ?_)
  · exact (Real.measurable_cos.comp ((measurable_ph hX k i).sub (measurable_ph hX k j))).aestronglyMeasurable
  · simpa using Real.abs_cos_le_one _

theorem integrable_four_mul (hX : X.Admissible) {g g' : ι → Conf p ι × W → ℝ}
    (h : ∀ i j, Integrable (fun q => g i q * g' j q) X.law) (k : Fin d → ℝ) :
    Integrable (fun q => X.four g k q * X.four g' (-k) q) X.law := by
  simp only [four_mul_neg]
  refine (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_).const_mul _
  refine (h i j).ofReal.bdd_mul (c := 1) ?_ (Eventually.of_forall fun q => ?_)
  · have h1 := (measurable_ph hX k i).sub (measurable_ph hX k j)
    exact (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h1).mul_const Complex.I)).aestronglyMeasurable
  · rw [Complex.norm_exp_ofReal_mul_I]

/-- The real part of the expectation of a product of Fourier sums. -/
theorem re_ex_four_mul (hX : X.Admissible) {g g' : ι → Conf p ι × W → ℝ}
    (h : ∀ i j, Integrable (fun q => g i q * g' j q) X.law) (k : Fin d → ℝ) :
    (X.ex fun q => X.four g k q * X.four g' (-k) q).re =
      1 / X.N * ∑ i, ∑ j, X.ex fun q => Real.cos (X.ph k q.2 i - X.ph k q.2 j) * (g i q * g' j q) := by
  have h1 := Complex.reCLM.integral_comp_comm (integrable_four_mul hX h k)
  simp only [Complex.reCLM_apply] at h1
  rw [ex, ← h1]
  simp only [four_mul_neg_re]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_cos_mul hX k i j (h i j)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_cos_mul hX k i j (h i j)]
  rfl

theorem ex_norm_four_sq (hX : X.Admissible) {g : ι → Conf p ι × W → ℝ}
    (h : ∀ i j, Integrable (fun q => g i q * g j q) X.law) (k : Fin d → ℝ) :
    X.ex (fun q => ‖X.four g k q‖ ^ 2) = (X.ex fun q => X.four g k q * X.four g (-k) q).re := by
  have h1 := Complex.reCLM.integral_comp_comm (integrable_four_mul hX h k)
  simp only [Complex.reCLM_apply] at h1
  rw [ex, ex, ← h1]
  simp only [norm_four_sq]

/-! ## The three basic observables are square integrable -/

theorem aesm_kill (a : Fin (p + 1)) (j : ι) : AEStronglyMeasurable (fun q : Conf p ι × W => kill a (q.1 j)) X.law :=
  ((continuous_kill a).comp_stronglyMeasurable
    ((measurable_pi_apply j).comp measurable_fst).stronglyMeasurable).aestronglyMeasurable

theorem memLp_inner_kill (hX : X.Admissible) (a : Fin (p + 1)) (j : ι) {u : Conf p ι × W → E p} (hu : MemLp u 2 X.law) :
    MemLp (fun q => ⟪kill a (q.1 j), u q⟫) 2 X.law := by
  refine hu.mono ((aesm_kill a j).inner hu.aestronglyMeasurable) ?_
  filter_upwards [ae_onSph_law hX] with q hq
  exact abs_inner_kill_le a (hq j) _

theorem memLp_score (hX : X.Admissible) (a : Fin (p + 1)) (j : ι) : MemLp (X.score a j) 2 X.law :=
  memLp_inner_kill hX a j (hX.score_memLp j)

theorem memLp_vel (hX : X.Admissible) (a : Fin (p + 1)) (j : ι) : MemLp (X.vel a j) 2 X.law :=
  memLp_inner_kill hX a j (hX.v_memLp j)

theorem abs_coord_le {s : E p} (hs : ‖s‖ = 1) (c : Fin (p + 2)) : |s c| ≤ 1 := by
  have := PiLp.norm_apply_le s c
  rwa [hs, Real.norm_eq_abs] at this

theorem measurable_coord (j : ι) (c : Fin (p + 2)) : Measurable fun q : Conf p ι × W => q.1 j c :=
  (EuclideanSpace.proj c : E p →L[ℝ] ℝ).continuous.measurable.comp ((measurable_pi_apply j).comp measurable_fst)

theorem memLp_coord (hX : X.Admissible) (j : ι) (c : Fin (p + 2)) :
    MemLp (fun q : Conf p ι × W => q.1 j c) 2 X.law := by
  have := hX.total
  refine MemLp.of_bound (measurable_coord j c).aestronglyMeasurable 1 ?_
  filter_upwards [ae_onSph_law hX] with q hq
  exact abs_coord_le (hq j) c

theorem integrable_coord (hX : X.Admissible) (j : ι) (c : Fin (p + 2)) :
    Integrable (fun q : Conf p ι × W => q.1 j c) X.law := by
  have := hX.total
  exact (memLp_coord hX j c).integrable (by norm_num)

/-! ## Theorem 3.1(1) -/

/-- The pointwise relation between score, drift and velocity in one spin. -/
theorem score_drift_vel (hX : X.Admissible) (a : Fin (p + 1)) (j : ι) (q : Conf p ι × W) (hq : OnSph q.1) :
    X.D * X.score a j q = X.drift a j q - X.h * q.1 j a.succ - X.vel a j q := by
  have h0 := (hX.dens_pos q.1 q.2 hq).ne'
  have h1 : ⟪kill a (q.1 j), sGrad j (fun s => X.dens s q.2) q.1⟫ = Lk j a (fun s => X.dens s q.2) q.1 := rfl
  rw [score_eq hX a j q hq, vel, v, J, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_add_right, inner_smul_right, inner_kill_proj, h1, drift]
  field_simp
  ring

theorem score_drift_current_aux (hX : X.Admissible) (a : Fin (p + 1)) (k : Fin d → ℝ) (q : Conf p ι × W)
    (hq : OnSph q.1) : (X.D : ℂ) * X.S a k q = X.Fh a k q - X.V a k q := by
  simp only [S, Fh, V, four]
  rw [← mul_sub, ← Finset.sum_sub_distrib, mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := score_drift_vel hX a j q hq
  have h' : (X.D : ℂ) * (X.score a j q : ℂ) = ((X.drift a j q - X.h * q.1 j a.succ : ℝ) : ℂ) - (X.vel a j q : ℂ) := by
    exact_mod_cast h
  rw [mul_left_comm, h', mul_sub]

/-! ## Theorem 3.1(2) -/

/-- The Cauchy-Schwarz inequality for expectations. -/
theorem sq_integral_mul_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have hfg : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have h : ∀ t : ℝ, 0 ≤ (∫ x, f x ^ 2 ∂μ) * (t * t) + (-2 * ∫ x, f x * g x ∂μ) * t + ∫ x, g x ^ 2 ∂μ := by
    intro t
    have h1 : ∫ x, (t * f x - g x) ^ 2 ∂μ =
        (∫ x, f x ^ 2 ∂μ) * (t * t) + (-2 * ∫ x, f x * g x ∂μ) * t + ∫ x, g x ^ 2 ∂μ := by
      have : ∀ x, (t * f x - g x) ^ 2 = ((t * t) * f x ^ 2 + (-2 * t) * (f x * g x)) + g x ^ 2 := fun x => by ring
      simp only [this]
      have i1 := hf.integrable_sq.const_mul (t * t)
      have i2 := hfg.const_mul (-2 * t)
      have e1 := integral_add (i1.add i2) hg.integrable_sq
      have e2 := integral_add i1 i2
      simp only [Pi.add_apply] at e1
      rw [e1, e2, integral_const_mul, integral_const_mul]
      ring
    rw [← h1]
    exact integral_nonneg fun x => sq_nonneg _
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith

/-- Cauchy-Schwarz for Fourier sums. -/
theorem sq_re_ex_le (hX : X.Admissible) {g g' : ι → Conf p ι × W → ℝ} (hg : ∀ j, MemLp (g j) 2 X.law)
    (hg' : ∀ j, MemLp (g' j) 2 X.law) (k : Fin d → ℝ) :
    (X.ex fun q => X.four g k q * X.four g' (-k) q).re ^ 2 ≤
      X.ex (fun q => ‖X.four g k q‖ ^ 2) * X.ex fun q => ‖X.four g' k q‖ ^ 2 := by
  refine le_trans ?_ (sq_integral_mul_le (memLp_four hX hg k).norm (memLp_four hX hg' k).norm)
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)) 2
  refine le_of_eq (integral_congr_ae (Eventually.of_forall fun q => ?_))
  simp only [norm_mul, four_neg, RCLike.norm_conj]

/-- `𝔼 [A_{k,α} S_{-k,α}] = -m` -/
theorem re_ex_A_S (hX : X.Admissible) (a : Fin (p + 1)) (k : Fin d → ℝ) :
    (X.ex fun q => X.A a k q * X.S a (-k) q).re = -X.mag := by
  have hint : ∀ i j, Integrable (fun q : Conf p ι × W => q.1 i a.succ * X.score a j q) X.law :=
    fun i j => (memLp_coord hX i a.succ).integrable_mul (memLp_score hX a j)
  have hij : ∀ i j, X.ex (fun q => Real.cos (X.ph k q.2 i - X.ph k q.2 j) * (q.1 i a.succ * X.score a j q)) =
      if i = j then -X.ex (fun q => q.1 j 0) else 0 := by
    intro i j
    have hL : ∀ q : Conf p ι × W, OnSph q.1 →
        Lk j a (fun s : Conf p ι => Real.cos (X.ph k q.2 i - X.ph k q.2 j) * s i a.succ) q.1 =
          if i = j then q.1 j 0 else 0 := by
      intro q hq
      rw [Lk_const_mul (sphC_coord 1 i a.succ) _ hq, Lk_coord i a.succ hq]
      by_cases h : i = j
      · subst h; simp [kill_succ]
      · simp [h]
    have hLae : (fun q : Conf p ι × W => Lk j a (fun s : Conf p ι =>
        Real.cos (X.ph k q.2 i - X.ph k q.2 j) * s i a.succ) q.1) =ᵐ[X.law] fun q => if i = j then q.1 j 0 else 0 := by
      filter_upwards [ae_onSph_law hX] with q hq using hL q hq
    have h := ex_mul_score hX (g := fun q => Real.cos (X.ph k q.2 i - X.ph k q.2 j) * q.1 i a.succ)
      (fun w => (sphC_coord 1 i a.succ).const_mul (Real.cos (X.ph k w i - X.ph k w j))) j a
      (by simpa only [mul_assoc] using integrable_cos_mul hX k i j (hint i j))
      (by
        refine (integrable_congr hLae).2 ?_
        by_cases h : i = j
        · simpa [h] using integrable_coord hX j 0
        · simp [h])
    simp only [mul_assoc] at h
    rw [h, ex, integral_congr_ae hLae]
    by_cases h : i = j
    · simp [h, ex]
    · simp [h]
  have h := re_ex_four_mul hX (g := fun j q => q.1 j a.succ) (g' := X.score a) hint k
  rw [show (fun q => X.A a k q * X.S a (-k) q) = fun q => X.four (fun j q => q.1 j a.succ) k q * X.four (X.score a) (-k) q
    from rfl, h]
  simp only [hij, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_neg_distrib, mag, mul_neg]

/-- **`m² ≤ χ_α(k) I_α(k)`.** -/
theorem cramer_rao_aux (hX : X.Admissible) (a : Fin (p + 1)) (k : Fin d → ℝ) :
    X.mag ^ 2 ≤ X.chi a k * X.I a k := by
  have h := sq_re_ex_le hX (fun j => memLp_coord hX j a.succ) (fun j => memLp_score hX a j) k
  have h2 := re_ex_A_S hX a k
  rw [A, S] at h2
  rw [h2, neg_sq] at h
  exact h

end NoneqMW.Model
