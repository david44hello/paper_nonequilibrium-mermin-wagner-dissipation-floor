-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Defs
public import NoneqMW.Proofs.Parseval
public import NoneqMW.Proofs.WaterFilling
public import NoneqMW.Analysis.Kernel
public import NoneqMW.Analysis.Riemann

/-!
# The weighted infrared inequality for one finite system of particles

The bound for one mode is multiplied by the Gaussian window and summed over the wavevectors in a ball. The weighted
Parseval inequality turns the sums of the structure factors into averages with the local packing density.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace NoneqMW

/-! ## The kernel is continuous and maximal at the origin -/

theorem continuous_wHat {d : ℕ} {L Λ : ℝ} (hL : 0 < L) (hΛ : 0 < Λ) : Continuous (wHat (d := d) L Λ) := by
  have h : wHat (d := d) L Λ = fun r => ∑' z : Fin d → ℤ,
      1 / L ^ d * (wG Λ (mode L z) * Real.cos (∑ c, mode L z c * r c)) := by
    ext r
    exact (hasSum_wHat hL hΛ r).tsum_eq.symm
  rw [h]
  refine continuous_tsum (u := fun z => 1 / L ^ d * wG Λ (mode L z)) (fun z => by fun_prop)
    ((summable_wG hL hΛ).mul_left _) fun z r => ?_
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / L ^ d), Real.norm_of_nonneg (wG_pos _ _).le]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact mul_le_of_le_one_right (wG_pos _ _).le (Real.abs_cos_le_one _)

theorem wHat_le_zero {d : ℕ} {L Λ : ℝ} (hL : 0 < L) (hΛ : 0 < Λ) (r : Fin d → ℝ) :
    wHat L Λ r ≤ wHat L Λ (fun _ : Fin d => (0 : ℝ)) := by
  refine hasSum_le (fun z => ?_) (hasSum_wHat hL hΛ r) (hasSum_wHat hL hΛ _)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (wG_pos _ _).le) (by positivity)
  simpa using Real.cos_le_one _

/-- The window is at least `e^{-1/2}` on the ball of radius `Λ`. -/
theorem exp_le_wG {d : ℕ} {Λ : ℝ} (hΛ : 0 < Λ) {k : Fin d → ℝ} (hk : sq k ≤ Λ ^ 2) : Real.exp (-1 / 2) ≤ wG Λ k := by
  unfold wG
  refine Real.exp_le_exp.2 ?_
  rw [div_le_div_iff₀ two_pos (by positivity)]
  linarith

namespace Model

variable {p d : ℕ} {ι W : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace W] {X : Model p d ι W}

/-! ## The local packing density -/

theorem packing_nonneg (hX : X.Admissible) {Λ : ℝ} (hΛ : 0 < Λ) (i : ι) (w : W) : 0 ≤ X.packing Λ i w :=
  Finset.sum_nonneg fun _ _ => (wHat_pos hX.Len_pos hΛ _).le

theorem packing_le_card (hX : X.Admissible) {Λ : ℝ} (hΛ : 0 < Λ) (i : ι) (w : W) :
    X.packing Λ i w ≤ X.N * wHat X.Len Λ (fun _ : Fin d => (0 : ℝ)) := by
  refine (Finset.sum_le_sum fun j _ => wHat_le_zero hX.Len_pos hΛ _).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]

theorem measurable_packing (hX : X.Admissible) {Λ : ℝ} (hΛ : 0 < Λ) (i : ι) : Measurable (X.packing Λ i) := by
  unfold packing
  refine Finset.measurable_sum _ fun j _ => (continuous_wHat hX.Len_pos hΛ).measurable.comp ?_
  exact measurable_pi_iff.2 fun c => (hX.pos_meas i c).sub (hX.pos_meas j c)

theorem integrable_packing_mul (hX : X.Admissible) {Λ : ℝ} (hΛ : 0 < Λ) (i : ι) {f : Conf p ι × W → ℝ}
    (hf : Integrable f X.law) : Integrable (fun q => X.packing Λ i q.2 * f q) X.law := by
  refine hf.bdd_mul (c := X.N * wHat X.Len Λ (fun _ : Fin d => (0 : ℝ)))
    ((measurable_packing hX hΛ i).comp measurable_snd).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (packing_nonneg hX hΛ i q.2)]
  exact packing_le_card hX hΛ i q.2

/-- A statement about almost all positions holds almost surely under the law. -/
theorem ae_law_of_base (hX : X.Admissible) {P : W → Prop} (h : ∀ᵐ w ∂X.base, P w) : ∀ᵐ q ∂X.law, P q.2 := by
  have := hX.sigmaFinite
  exact law_ac (Measure.quasiMeasurePreserving_snd.ae h)

/-! ## Weighted sums over finitely many modes -/

theorem norm_four_eq (g : ι → Conf p ι × W → ℝ) (k : Fin d → ℝ) (q : Conf p ι × W) :
    ‖X.four g k q‖ ^ 2 =
      1 / X.N * ‖∑ j, Complex.exp (Complex.I * (∑ c, k c * X.pos q.2 j c : ℝ)) * (g j q : ℂ)‖ ^ 2 := by
  rw [four, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_two (√X.N)⁻¹, invN_sq]

/-- The weighted Parseval inequality for a finite set of modes, in one state. -/
theorem sum_norm_four_le_packing (hX : X.Admissible) {Λ : ℝ} (hΛ : 0 < Λ) (g : ι → Conf p ι × W → ℝ)
    (T : Finset (Fin d → ℤ)) (q : Conf p ι × W) :
    1 / X.Len ^ d * ∑ z ∈ T, wG Λ (mode X.Len z) * ‖X.four g (mode X.Len z) q‖ ^ 2 ≤
      1 / X.N * ∑ i, X.packing Λ i q.2 * g i q ^ 2 := by
  have hL := hX.Len_pos
  have hN : 0 ≤ 1 / X.N := one_div_nonneg.2 N_nonneg
  obtain ⟨h1, h2⟩ := weighted_parseval hL hΛ (X.pos q.2) fun j => g j q
  have h3 := h1.sum_le_tsum T fun z _ => mul_nonneg (wG_pos _ _).le (sq_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 / X.Len ^ d)).trans h2) hN
  refine le_trans (le_of_eq ?_) h4
  simp only [norm_four_eq]
  rw [mul_left_comm, Finset.mul_sum (a := 1 / X.N)]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- The weighted Parseval inequality for a finite set of modes, in expectation. -/
theorem sum_ex_four_le_packing (hX : X.Admissible) {Λ : ℝ} (hΛ : 0 < Λ) {g : ι → Conf p ι × W → ℝ}
    (hg : ∀ j, MemLp (g j) 2 X.law) (T : Finset (Fin d → ℤ)) :
    1 / X.Len ^ d * ∑ z ∈ T, wG Λ (mode X.Len z) * X.ex (fun q => ‖X.four g (mode X.Len z) q‖ ^ 2) ≤
      1 / X.N * ∑ i, X.ex fun q => X.packing Λ i q.2 * g i q ^ 2 := by
  have i1 : ∀ z : Fin d → ℤ, Integrable (fun q => wG Λ (mode X.Len z) * ‖X.four g (mode X.Len z) q‖ ^ 2) X.law :=
    fun z => (memLp_four hX hg _).norm.integrable_sq.const_mul _
  have i2 : ∀ i, Integrable (fun q => X.packing Λ i q.2 * g i q ^ 2) X.law :=
    fun i => integrable_packing_mul hX hΛ i (hg i).integrable_sq
  simp only [ex]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun z _ => i1 z, ← integral_finsetSum _ fun i _ => i2 i, ← integral_const_mul,
    ← integral_const_mul]
  exact integral_mono ((integrable_finsetSum _ fun z _ => i1 z).const_mul _)
    ((integrable_finsetSum _ fun i _ => i2 i).const_mul _) fun q => sum_norm_four_le_packing hX hΛ g T q

theorem sum_coord_sq (s : E p) (hs : ‖s‖ = 1) : ∑ a : Fin (p + 1), s a.succ ^ 2 = 1 - s 0 ^ 2 := by
  have h := EuclideanSpace.real_norm_sq_eq s
  rw [hs, Fin.sum_univ_succ] at h
  linarith

/-- The transverse weight of one particle, summed over the channels. -/
theorem sum_ex_packing_coord (hX : X.Admissible) {Λ : ℝ} (hΛ : 0 < Λ) (i : ι) :
    ∑ a : Fin (p + 1), X.ex (fun q => X.packing Λ i q.2 * q.1 i a.succ ^ 2) =
      X.ex fun q => X.packing Λ i q.2 * (1 - q.1 i 0 ^ 2) := by
  have i1 : ∀ a : Fin (p + 1), Integrable (fun q : Conf p ι × W => X.packing Λ i q.2 * q.1 i a.succ ^ 2) X.law :=
    fun a => integrable_packing_mul hX hΛ i (f := fun q => q.1 i a.succ ^ 2) (memLp_coord hX i a.succ).integrable_sq
  unfold ex
  refine (integral_finsetSum Finset.univ fun a _ => i1 a).symm.trans (integral_congr_ae ?_)
  filter_upwards [ae_onSph_law hX] with q hq
  rw [← Finset.mul_sum, sum_coord_sq _ (hq i)]

theorem sum_chi_le_one (hX : X.Admissible) {Λ : ℝ} (hΛ : 0 < Λ) (T : Finset (Fin d → ℤ)) (a : Fin (p + 1)) :
    1 / X.Len ^ d * ∑ z ∈ T, wG Λ (mode X.Len z) * X.chi a (mode X.Len z) ≤
      1 / X.N * ∑ i, X.ex fun q => X.packing Λ i q.2 * q.1 i a.succ ^ 2 :=
  sum_ex_four_le_packing hX hΛ (g := fun j q => q.1 j a.succ) (fun j => memLp_coord hX j a.succ) T

/-- The weighted sum of the transverse structure factors is at most the transverse local density. -/
theorem sum_chi_le (hX : X.Admissible) {Λ : ℝ} (hΛ : 0 < Λ) (T : Finset (Fin d → ℤ)) :
    ∑ a, 1 / X.Len ^ d * ∑ z ∈ T, wG Λ (mode X.Len z) * X.chi a (mode X.Len z) ≤ X.Mperp Λ := by
  refine (Finset.sum_le_sum fun a _ => sum_chi_le_one hX hΛ T a).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_comm, Mperp]
  simp only [sum_ex_packing_coord hX hΛ]

/-- The weighted sum of the current spectra is at most the density-weighted dissipation. -/
theorem sum_Sv_le (hX : X.Admissible) {Λ : ℝ} (hΛ : 0 < Λ) (T : Finset (Fin d → ℤ)) :
    ∑ a, 1 / X.Len ^ d * ∑ z ∈ T, wG Λ (mode X.Len z) * X.Sv a (mode X.Len z) ≤ X.D * X.sigW Λ := by
  have hD := hX.D_pos
  have h0 : ∀ a : Fin (p + 1), 1 / X.Len ^ d * ∑ z ∈ T, wG Λ (mode X.Len z) * X.Sv a (mode X.Len z) ≤
      1 / X.N * ∑ i, X.ex fun q => X.packing Λ i q.2 * X.vel a i q ^ 2 := by
    intro a
    have h1 := sum_ex_four_le_packing hX hΛ (g := X.vel a) (fun j => memLp_vel hX a j) T
    simpa only [Sv, V] using h1
  refine (Finset.sum_le_sum fun a _ => h0 a).trans ?_
  have h1 : X.D * X.sigW Λ = 1 / X.N * ∑ i, X.ex fun q => X.packing Λ i q.2 * ‖X.v i q‖ ^ 2 := by
    rw [sigW, ← mul_assoc]
    congr 1
    rw [one_div, mul_inv, one_div]
    field_simp
  rw [h1, ← Finset.mul_sum, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (one_div_nonneg.2 N_nonneg)
  have i1 : ∀ a, Integrable (fun q => X.packing Λ i q.2 * X.vel a i q ^ 2) X.law :=
    fun a => integrable_packing_mul hX hΛ i (memLp_vel hX a i).integrable_sq
  simp only [ex]
  rw [← integral_finsetSum _ fun a _ => i1 a]
  refine integral_mono_ae (integrable_finsetSum _ fun a _ => i1 a)
    (integrable_packing_mul hX hΛ i (hX.v_memLp i).norm.integrable_sq) ?_
  filter_upwards [ae_onSph_law hX] with q hq
  have h := killing_norm_aux (q.1 i) (X.v i q) (hq i) (inner_v hX i q hq)
  simp only [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h.1.le.trans h.2) (packing_nonneg hX hΛ i q.2)

/-! ## The inequality in finite volume -/

theorem isMode_mode (L : ℝ) (z : Fin d → ℤ) : IsMode L (mode L z) := ⟨z, fun _ => rfl⟩

/-- One wavevector of the ball, summed over the channels. -/
theorem mode_window_le (hX : X.Admissible) {Λ C y : ℝ} (hΛ : 0 < Λ) (hC : 0 < C) (hy : 0 < y) (hm : 0 < X.mag)
    (hh : 0 < X.h) (k : Fin d → ℝ) (hk : IsMode X.Len k) (hk0 : 0 < sq k) (hkΛ : sq k ≤ Λ ^ 2)
    (hK : ∀ a, X.K a k ≤ C * sq k) :
    Real.exp (-1 / 2) * ((p + 1) * wf ((C * sq k + X.h) / X.D) y) ≤
      wG Λ k * ∑ a, (X.chi a k / X.mag ^ 2 + X.Sv a k / (X.D ^ 2 * y ^ 2)) := by
  have hD := hX.D_pos
  have hm1 : X.mag ≤ 1 := (abs_le.1 (abs_mag_le hX)).2
  have h1 : ∀ a, wf ((C * sq k + X.h) / X.D) y ≤ X.chi a k / X.mag ^ 2 + X.Sv a k / (X.D ^ 2 * y ^ 2) := by
    intro a
    refine mode_bound hX a k hk (by positivity) hy hm ?_
    refine div_le_div_of_nonneg_right (add_le_add (max_le (hK a) (by positivity)) ?_) hD.le
    exact mul_le_of_le_one_right hh.le hm1
  have h2 : (p + 1) * wf ((C * sq k + X.h) / X.D) y ≤
      ∑ a, (X.chi a k / X.mag ^ 2 + X.Sv a k / (X.D ^ 2 * y ^ 2)) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun a _ => h1 a)
    simp
  exact mul_le_mul (exp_le_wG hΛ hkΛ) h2 (mul_nonneg (by positivity) (Riem.wf_nonneg _)) (wG_pos _ _).le

/-- **The weighted infrared inequality in finite volume.** -/
theorem finite_volume (hX : X.Admissible) {Λ C y : ℝ} (hΛ : 0 < Λ) (hC : 0 < C) (hy : 0 < y) (hm : 0 < X.mag)
    (hh : 0 < X.h) (hK : ∀ a k, IsMode X.Len k → 0 < sq k → sq k ≤ Λ ^ 2 → X.K a k ≤ C * sq k) :
    Real.exp (-1 / 2) * ((p + 1) * (1 / X.Len ^ d * ∑' z : Fin d → ℤ,
        if 0 < sq (mode X.Len z) ∧ sq (mode X.Len z) ≤ Λ ^ 2 then wf ((C * sq (mode X.Len z) + X.h) / X.D) y else 0)) ≤
      X.Mperp Λ / X.mag ^ 2 + X.sigW Λ / (X.D * y ^ 2) := by
  have hD := hX.D_pos
  have hL := hX.Len_pos
  set T := (Riem.finite_modes (d := d) hL hΛ.le).toFinset with hT
  rw [tsum_eq_sum (s := T) fun z hz => ite_eq_right fun h => hz (by rw [hT, Set.Finite.mem_toFinset]; exact h.2)]
  have h1 : ∀ z ∈ T, Real.exp (-1 / 2) * ((p + 1) * (if 0 < sq (mode X.Len z) ∧ sq (mode X.Len z) ≤ Λ ^ 2 then
      wf ((C * sq (mode X.Len z) + X.h) / X.D) y else 0)) ≤ wG Λ (mode X.Len z) *
        ∑ a, (X.chi a (mode X.Len z) / X.mag ^ 2 + X.Sv a (mode X.Len z) / (X.D ^ 2 * y ^ 2)) := by
    intro z _
    by_cases h : 0 < sq (mode X.Len z) ∧ sq (mode X.Len z) ≤ Λ ^ 2
    · rw [ite_eq_left h]
      exact mode_window_le hX hΛ hC hy hm hh _ (isMode_mode _ z) h.1 h.2 fun a => hK a _ (isMode_mode _ z) h.1 h.2
    · rw [ite_eq_right h, mul_zero, mul_zero]
      refine mul_nonneg (wG_pos _ _).le (Finset.sum_nonneg fun a _ => add_nonneg ?_ ?_)
      · exact div_nonneg (chi_nonneg _ _) (by positivity)
      · exact div_nonneg (Sv_nonneg _ _) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1) (by positivity : 0 ≤ 1 / X.Len ^ d)
  have e1 : Real.exp (-1 / 2) * ((p + 1) * (1 / X.Len ^ d * ∑ z ∈ T,
      if 0 < sq (mode X.Len z) ∧ sq (mode X.Len z) ≤ Λ ^ 2 then wf ((C * sq (mode X.Len z) + X.h) / X.D) y else 0)) =
      1 / X.Len ^ d * ∑ z ∈ T, Real.exp (-1 / 2) * ((p + 1) *
        (if 0 < sq (mode X.Len z) ∧ sq (mode X.Len z) ≤ Λ ^ 2 then wf ((C * sq (mode X.Len z) + X.h) / X.D) y else 0)) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have e2 : 1 / X.Len ^ d * ∑ z ∈ T, wG Λ (mode X.Len z) *
        ∑ a, (X.chi a (mode X.Len z) / X.mag ^ 2 + X.Sv a (mode X.Len z) / (X.D ^ 2 * y ^ 2)) =
      (∑ a, 1 / X.Len ^ d * ∑ z ∈ T, wG Λ (mode X.Len z) * X.chi a (mode X.Len z)) / X.mag ^ 2 +
      (∑ a, 1 / X.Len ^ d * ∑ z ∈ T, wG Λ (mode X.Len z) * X.Sv a (mode X.Len z)) / (X.D ^ 2 * y ^ 2) := by
    simp only [Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  have e3 : X.sigW Λ / (X.D * y ^ 2) = X.D * X.sigW Λ / (X.D ^ 2 * y ^ 2) := by
    field_simp
  rw [e1]
  refine h2.trans ?_
  rw [e2, e3]
  gcongr
  · exact sum_chi_le hX hΛ T
  · exact sum_Sv_le hX hΛ T

/-! ## Averages over the particles -/

theorem Mperp_nonneg (hX : X.Admissible) {Λ : ℝ} (hΛ : 0 < Λ) : 0 ≤ X.Mperp Λ := by
  refine mul_nonneg (one_div_nonneg.2 N_nonneg) (Finset.sum_nonneg fun i _ => integral_nonneg_of_ae ?_)
  filter_upwards [ae_onSph_law hX] with q hq
  have h := sum_coord_sq _ (hq i)
  exact mul_nonneg (packing_nonneg hX hΛ i q.2) (h ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem sigW_nonneg (hX : X.Admissible) {Λ : ℝ} (hΛ : 0 < Λ) : 0 ≤ X.sigW Λ := by
  refine mul_nonneg (one_div_nonneg.2 (mul_nonneg N_nonneg hX.D_pos.le)) (Finset.sum_nonneg fun i _ => ?_)
  exact integral_nonneg fun q => mul_nonneg (packing_nonneg hX hΛ i q.2) (sq_nonneg _)

theorem sigS_nonneg (hX : X.Admissible) : 0 ≤ X.sigS :=
  mul_nonneg (one_div_nonneg.2 (mul_nonneg N_nonneg hX.D_pos.le))
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)

theorem integrable_perp (hX : X.Admissible) (i : ι) : Integrable (fun q : Conf p ι × W => 1 - q.1 i 0 ^ 2) X.law := by
  have := hX.total
  exact (integrable_const _).sub (memLp_coord hX i 0).integrable_sq

/-- The average transverse weight is at most `1 - m²`. -/
theorem avg_perp_le (hX : X.Admissible) (hN : 0 < X.N) :
    1 / X.N * ∑ i, X.ex (fun q => 1 - q.1 i 0 ^ 2) ≤ 1 - X.mag ^ 2 := by
  have := hX.total
  have h1 : ∀ i, X.ex (fun q => 1 - q.1 i 0 ^ 2) = 1 - X.ex fun q => q.1 i 0 ^ 2 := by
    intro i
    rw [ex, integral_sub (integrable_const _) (memLp_coord hX i 0).integrable_sq]
    simp [ex]
  have h2 := N_mul_mag_sq_le hX hN
  have h3 : ∑ _i : ι, (1 : ℝ) = X.N := by simp [N]
  simp only [h1]
  rw [Finset.sum_sub_distrib, h3, one_div, inv_mul_le_iff₀ hN]
  linarith

/-- A uniform bound on the packing density bounds the transverse local density. -/
theorem Mperp_le_of_packing (hX : X.Admissible) (hN : 0 < X.N) {Λ M : ℝ} (hΛ : 0 < Λ) (hM : 0 ≤ M)
    (hp : ∀ᵐ w ∂X.base, ∀ j, X.packing Λ j w ≤ M) : X.Mperp Λ ≤ M * (1 - X.mag ^ 2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (avg_perp_le hX hN) hM)
  rw [Mperp, mul_left_comm, Finset.mul_sum (a := M)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (one_div_nonneg.2 N_nonneg)
  simp only [ex]
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_packing_mul hX hΛ i (integrable_perp hX i)) ((integrable_perp hX i).const_mul _) ?_
  filter_upwards [ae_onSph_law hX, ae_law_of_base hX hp] with q hq hq'
  have h := sum_coord_sq _ (hq i)
  exact mul_le_mul_of_nonneg_right (hq' i) (h ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- A uniform bound on the packing density bounds the density-weighted dissipation. -/
theorem sigW_le_of_packing (hX : X.Admissible) {Λ M : ℝ} (hΛ : 0 < Λ)
    (hp : ∀ᵐ w ∂X.base, ∀ j, X.packing Λ j w ≤ M) : X.sigW Λ ≤ M * X.sigS := by
  rw [sigW, sigS, mul_left_comm, Finset.mul_sum (a := M)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
    (one_div_nonneg.2 (mul_nonneg N_nonneg hX.D_pos.le))
  simp only [ex]
  rw [← integral_const_mul]
  have i1 := (hX.v_memLp i).norm.integrable_sq
  refine integral_mono_ae (integrable_packing_mul hX hΛ i i1) (i1.const_mul _) ?_
  filter_upwards [ae_law_of_base hX hp] with q hq'
  exact mul_le_mul_of_nonneg_right (hq' i) (sq_nonneg _)

end Model

end NoneqMW
