-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Defs
public import NoneqMW.Theorems.Stiffness
public import NoneqMW.Proofs.Equivariance
public import NoneqMW.Proofs.WaterFilling
public import NoneqMW.Analysis.Kernel
public import NoneqMW.Analysis.Riemann
public import NoneqMW.Analysis.ClosedTwo
public import NoneqMW.Analysis.ClosedOne
public import NoneqMW.Theorems.FluidLimit

/-!
# Lower bounds for the entropy production of off-lattice fluids

`n - 1` is `p + 1`. All limits of dissipation rates are taken in the extended real numbers.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace NoneqMW

section Fluid

variable {p : ℕ} {D : ℝ} {Ns : ℕ → ℕ} {Lb : ℕ → ℝ} {W : ℕ → Type} [∀ i, MeasurableSpace (W i)]

/-- **Theorem 3.3(4), hard core, packing.** Hard-core exclusion bounds the local packing density uniformly. -/
theorem hardCore_packing {d : ℕ} {X : ∀ i, ℝ → Model p d (Fin (Ns i)) (W i)} (hX : FluidFamily D Ns Lb W X)
    {rhc Λ : ℝ} (hr : 0 < rhc) (hΛ : 0 < Λ)
    (hhc : ∀ i h, 0 < h → (X i h).HardCore rhc) :
    ∃ MΛ : ℝ, 0 < MΛ ∧ ∀ i h, 0 < h → ∀ᵐ w ∂(X i h).base, ∀ j, (X i h).packing Λ j w ≤ MΛ := by
  obtain ⟨L0, hL0, hL⟩ := hX.exists_side_ge
  obtain ⟨MΛ, hM, h⟩ := packing (d := d) hr hΛ hL0
  refine ⟨MΛ, hM, fun i h' hh => ?_⟩
  filter_upwards [hhc i h' hh] with w hw j
  exact h (X i h').Len (by rw [hX.len i h' hh]; exact hL i) (Fin (Ns i)) ((X i h').pos w) hw j

/-- **Theorem 3.3(4), hard core, `d = 2`.** -/
theorem bound_hardCore_two {X : ∀ i, ℝ → Model p 2 (Fin (Ns i)) (W i)} (hX : FluidFamily D Ns Lb W X)
    {m CF Λ MΛ : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hCF : 0 < CF) (hΛ : 0 < Λ) (hMΛ : 0 < MΛ)
    (hpack : ∀ i h, 0 < h → ∀ᵐ w ∂(X i h).base, ∀ j, (X i h).packing Λ j w ≤ MΛ) (hK : FluidStiff X Λ CF) :
    (((p + 1) * CF * Λ ^ 4 / (2 * Real.pi * Real.exp (1 / 2) * MΛ) *
      (1 / (Real.exp (8 * Real.pi * Real.exp (1 / 2) * MΛ * CF * (1 - m ^ 2) / ((p + 1) * D * m ^ 2)) - 1)) : ℝ) :
        EReal) ≤ sigLim fun i h => (X i h).sigS := by
  have hD := hX.D_pos
  have hm0 := hm.1
  have hm2 : 0 < 1 - m ^ 2 := by nlinarith [hm.2.1]
  refine le_sigLim_of_real (fun i h hh => Model.sigS_nonneg (hX.admissible i h hh)) fun σ hσ => ?_
  have h := closed_two (M := Real.exp (1 / 2) * MΛ) (n1 := (p : ℝ) + 1) (B := (1 - m ^ 2) / ((p + 1) * m ^ 2))
    (by positivity) (by positivity) hCF hD hΛ (by positivity)
    fun y hy => hardCore_limit two_pos hX hm hCF hΛ hMΛ hpack hK hσ hy
  refine le_trans (le_of_eq ?_) h
  have e : 8 * Real.pi * Real.exp (1 / 2) * MΛ * CF * (1 - m ^ 2) / ((p + 1) * D * m ^ 2) =
      8 * Real.pi * (Real.exp (1 / 2) * MΛ) * CF * ((1 - m ^ 2) / ((p + 1) * m ^ 2)) / D := by field_simp
  rw [e, mul_assoc (2 * Real.pi) (Real.exp (1 / 2)) MΛ]

/-- **Theorem 3.3(4), hard core, `d = 1`.** -/
theorem bound_hardCore_one {X : ∀ i, ℝ → Model p 1 (Fin (Ns i)) (W i)} (hX : FluidFamily D Ns Lb W X)
    {m CF Λ MΛ : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hCF : 0 < CF) (hΛ : 0 < Λ) (hMΛ : 0 < MΛ)
    (hpack : ∀ i h, 0 < h → ∀ᵐ w ∂(X i h).base, ∀ j, (X i h).packing Λ j w ≤ MΛ) (hK : FluidStiff X Λ CF) :
    ((27 * c1inf ^ 4 / (256 * Real.pi ^ 4 * Real.exp 2) * (D ^ 3 / (MΛ ^ 4 * CF ^ 2)) * (p + 1) *
      ((1 - m ^ 2) / ((p + 1) * m ^ 2) + D / (Real.pi * Real.exp (1 / 2) * MΛ * CF * Λ)) ^ (-3 : ℤ) : ℝ) : EReal) ≤
      sigLim fun i h => (X i h).sigS := by
  have hD := hX.D_pos
  have hm0 := hm.1
  have hm2 : 0 < 1 - m ^ 2 := by nlinarith [hm.2.1]
  refine le_sigLim_of_real (fun i h hh => Model.sigS_nonneg (hX.admissible i h hh)) fun σ hσ => ?_
  have h := closed_one (M := Real.exp (1 / 2) * MΛ) (n1 := (p : ℝ) + 1) (B := (1 - m ^ 2) / ((p + 1) * m ^ 2))
    (by positivity) (by positivity) hCF hD hΛ (by positivity)
    fun y hy => hardCore_limit one_pos hX hm hCF hΛ hMΛ hpack hK hσ hy
  refine le_trans (le_of_eq ?_) h
  have e : Real.exp 2 = Real.exp (1 / 2) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e, ← mul_assoc Real.pi (Real.exp (1 / 2)) MΛ, zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast,
    mul_pow (Real.exp (1 / 2)) MΛ]
  have hpi := Real.pi_pos
  have hS : 0 < (1 - m ^ 2) / ((p + 1) * m ^ 2) + D / (Real.pi * Real.exp (1 / 2) * MΛ * CF * Λ) := by positivity
  generalize (1 - m ^ 2) / ((p + 1) * m ^ 2) + D / (Real.pi * Real.exp (1 / 2) * MΛ * CF * Λ) = S at hS
  field_simp

/-- **Theorem 3.3(4), soft core, moments.** `M̄_Λ^⊥ ≤ ‖D_Λ‖_{L^r} (1 - m²)^{1 - 1/r}` for `r > 1`, where the norm is
taken over the law and the uniform average over particles. -/
theorem Mperp_le {d : ℕ} {ι W : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace W]
    {X : Model p d ι W} (hX : X.Admissible) {Λ r : ℝ} (hΛ : 0 < Λ) (hr : 1 < r) :
    X.Mperp Λ ≤ (1 / X.N * ∑ i, X.ex fun q => X.packing Λ i q.2 ^ r) ^ (1 / r) * (1 - X.mag ^ 2) ^ (1 - 1 / r) := by
  have hP := hX.total
  have hr0 : 0 < r := one_pos.trans hr
  by_cases hN0 : X.N = 0
  · simp [Model.Mperp, Model.mag, hN0, hr0.ne']
  have hN : 0 < X.N := lt_of_le_of_ne Model.N_nonneg (Ne.symm hN0)
  obtain ⟨t, hrt⟩ : ∃ t, r.HolderConjugate t := ⟨_, Real.HolderConjugate.conjExponent hr⟩
  have ht0 : 0 < t := hrt.symm.pos
  have ht1 : 1 ≤ t := hrt.symm.lt.le
  have hsum : 1 / r + 1 / t = 1 := by simpa only [one_div] using hrt.inv_add_inv_eq_one
  have hu : ∀ i, ∀ᵐ q ∂X.law, 0 ≤ 1 - q.1 i 0 ^ 2 ∧ 1 - q.1 i 0 ^ 2 ≤ 1 := by
    intro i
    filter_upwards [Model.ae_onSph_law hX] with q hq
    have h := Model.sum_coord_sq _ (hq i)
    exact ⟨h ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _, sub_le_self _ (sq_nonneg _)⟩
  have hPm : ∀ i, MemLp (fun q : Conf p ι × W => X.packing Λ i q.2) (ENNReal.ofReal r) X.law := by
    intro i
    refine MemLp.of_bound ((Model.measurable_packing hX hΛ i).comp measurable_snd).aestronglyMeasurable
      (X.N * wHat X.Len Λ (fun _ : Fin d => (0 : ℝ))) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (Model.packing_nonneg hX hΛ i q.2)]
    exact Model.packing_le_card hX hΛ i q.2
  have hum : ∀ i (e : ℝ≥0∞), MemLp (fun q : Conf p ι × W => 1 - q.1 i 0 ^ 2) e X.law := by
    intro i e
    refine MemLp.of_bound (Model.integrable_perp hX i).aestronglyMeasurable 1 ?_
    filter_upwards [hu i] with q hq
    rw [Real.norm_of_nonneg hq.1]
    exact hq.2
  set A : ι → ℝ := fun i => X.ex fun q => X.packing Λ i q.2 ^ r with hA
  set B : ι → ℝ := fun i => X.ex fun q => (1 - q.1 i 0 ^ 2) ^ t with hB
  have hA0 : ∀ i, 0 ≤ A i := fun i =>
    integral_nonneg fun q => Real.rpow_nonneg (Model.packing_nonneg hX hΛ i q.2) _
  have hB0 : ∀ i, 0 ≤ B i := fun i => integral_nonneg_of_ae (by
    filter_upwards [hu i] with q hq using Real.rpow_nonneg hq.1 _)
  -- Hölder under the law, for every particle
  have h1 : ∀ i, X.ex (fun q => X.packing Λ i q.2 * (1 - q.1 i 0 ^ 2)) ≤ A i ^ (1 / r) * B i ^ (1 / t) := by
    intro i
    refine integral_mul_le_Lp_mul_Lq_of_nonneg hrt (Eventually.of_forall fun q => Model.packing_nonneg hX hΛ i q.2) ?_
      (hPm i) (hum i _)
    filter_upwards [hu i] with q hq using hq.1
  -- Hölder for the sum over the particles
  have h2 : ∑ i, A i ^ (1 / r) * B i ^ (1 / t) ≤ (∑ i, A i) ^ (1 / r) * (∑ i, B i) ^ (1 / t) := by
    have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hrt (f := fun i => A i ^ (1 / r))
      (g := fun i => B i ^ (1 / t)) (fun i _ => Real.rpow_nonneg (hA0 i) _) fun i _ => Real.rpow_nonneg (hB0 i) _
    have e1 : ∀ i, (A i ^ (1 / r)) ^ r = A i := fun i => by
      rw [← Real.rpow_mul (hA0 i), one_div_mul_cancel hr0.ne', Real.rpow_one]
    have e2 : ∀ i, (B i ^ (1 / t)) ^ t = B i := fun i => by
      rw [← Real.rpow_mul (hB0 i), one_div_mul_cancel ht0.ne', Real.rpow_one]
    simpa only [e1, e2] using h
  have h3 : 1 / X.N * ∑ i, B i ≤ 1 - X.mag ^ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity))
      (Model.avg_perp_le hX hN)
    have i1 : Integrable (fun q : Conf p ι × W => (1 - q.1 i 0 ^ 2) ^ t) X.law := by
      refine (Model.integrable_perp hX i).mono
        ((Model.integrable_perp hX i).aestronglyMeasurable.aemeasurable.pow_const t).aestronglyMeasurable ?_
      filter_upwards [hu i] with q hq
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hq.1 _), Real.norm_of_nonneg hq.1]
      exact Real.rpow_le_self_of_le_one hq.1 hq.2 ht1
    refine integral_mono_ae i1 (Model.integrable_perp hX i) ?_
    filter_upwards [hu i] with q hq
    exact Real.rpow_le_self_of_le_one hq.1 hq.2 ht1
  have hSA : 0 ≤ ∑ i, A i := Finset.sum_nonneg fun i _ => hA0 i
  have hSB : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => hB0 i
  have hinv : 0 < 1 / X.N := by positivity
  have e3 : 1 / X.N * ((∑ i, A i) ^ (1 / r) * (∑ i, B i) ^ (1 / t)) =
      (1 / X.N * ∑ i, A i) ^ (1 / r) * (1 / X.N * ∑ i, B i) ^ (1 / t) := by
    have h : (1 / X.N) ^ (1 / r) * (1 / X.N) ^ (1 / t) = 1 / X.N := by
      rw [← Real.rpow_add hinv, hsum, Real.rpow_one]
    rw [Real.mul_rpow hinv.le hSA, Real.mul_rpow hinv.le hSB, mul_mul_mul_comm, h]
  have e4 : 1 - 1 / r = 1 / t := by linarith
  rw [e4]
  calc X.Mperp Λ ≤ 1 / X.N * ((∑ i, A i) ^ (1 / r) * (∑ i, B i) ^ (1 / t)) :=
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => h1 i).trans h2) hinv.le
    _ = (1 / X.N * ∑ i, A i) ^ (1 / r) * (1 / X.N * ∑ i, B i) ^ (1 / t) := e3
    _ ≤ (1 / X.N * ∑ i, A i) ^ (1 / r) * (1 - X.mag ^ 2) ^ (1 / t) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hinv.le hSB) h3 (by positivity))
          (Real.rpow_nonneg (mul_nonneg hinv.le hSA) _)

/-- **Theorem 3.3(4), soft core, `d = 2`.** The bound for the density-weighted dissipation. -/
theorem bound_softCore_two {X : ∀ i, ℝ → Model p 2 (Fin (Ns i)) (W i)} (hX : FluidFamily D Ns Lb W X)
    {m CF Λ Mp : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hCF : 0 < CF) (hΛ : 0 < Λ) (hMp : 0 < Mp)
    (hK : FluidStiff X Λ CF) (hperp : sigLim (fun i h => (X i h).Mperp Λ) ≤ Mp) :
    let b : ℝ := (p + 1) * CF * Λ ^ 4 / (2 * Real.pi * Real.exp (1 / 2)) *
      (1 / (Real.exp (8 * Real.pi * Real.exp (1 / 2) * CF * Mp / ((p + 1) * D * m ^ 2)) - 1))
    0 < b ∧ (b : EReal) ≤ sigLim fun i h => (X i h).sigW Λ := by
  intro b
  have hD := hX.D_pos
  have hm0 := hm.1
  have hpi := Real.pi_pos
  refine ⟨?_, ?_⟩
  · have h1 : 0 < 8 * Real.pi * Real.exp (1 / 2) * CF * Mp / ((p + 1) * D * m ^ 2) := by positivity
    have h2 : 0 < Real.exp (8 * Real.pi * Real.exp (1 / 2) * CF * Mp / ((p + 1) * D * m ^ 2)) - 1 :=
      sub_pos.2 (Real.one_lt_exp_iff.2 h1)
    exact mul_pos (by positivity) (one_div_pos.2 h2)
  · refine le_sigLim_of_real (fun i h hh => Model.sigW_nonneg (hX.admissible i h hh) hΛ) fun σ hσ => ?_
    have h := closed_two (M := Real.exp (1 / 2)) (n1 := (p : ℝ) + 1) (B := Mp / ((p + 1) * m ^ 2))
      (by positivity) (by positivity) hCF hD hΛ (by positivity)
      fun y hy => softCore_limit two_pos hX hm hCF hΛ hMp hK hperp hσ hy
    refine le_trans (le_of_eq ?_) h
    have e : 8 * Real.pi * Real.exp (1 / 2) * CF * Mp / ((p + 1) * D * m ^ 2) =
        8 * Real.pi * Real.exp (1 / 2) * CF * (Mp / ((p + 1) * m ^ 2)) / D := by field_simp
    simp only [b, e]

/-- **Theorem 3.3(4), soft core, with the printed hypotheses.** The stiffness hypothesis is
`limsup_{h → 0⁺} limsup_{N → ∞} C_F^avg ≤ C_F`. -/
theorem bound_softCore_two_avg {X : ∀ i, ℝ → Model p 2 (Fin (Ns i)) (W i)} (hX : FluidFamily D Ns Lb W X)
    {m CF Λ Mp : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hCF : 0 < CF) (hΛ : 0 < Λ) (hMp : 0 < Mp)
    (hK : sigLim (fun i h => (X i h).CFavg) ≤ CF) (hperp : sigLim (fun i h => (X i h).Mperp Λ) ≤ Mp) :
    let b : ℝ := (p + 1) * CF * Λ ^ 4 / (2 * Real.pi * Real.exp (1 / 2)) *
      (1 / (Real.exp (8 * Real.pi * Real.exp (1 / 2) * CF * Mp / ((p + 1) * D * m ^ 2)) - 1))
    0 < b ∧ (b : EReal) ≤ sigLim fun i h => (X i h).sigW Λ :=
  bound_softCore_two hX hm hCF hΛ hMp (fluidStiff_of_CFavg hX hCF hK) hperp

end Fluid

end NoneqMW
