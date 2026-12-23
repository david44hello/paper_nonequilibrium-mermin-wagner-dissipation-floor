-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Theorems.Thm36FluidCalc
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Arctan

/-!
# The balance of the information flow

The logarithm of the density is unbounded in general. The integration by parts in the positions is therefore done with
the bounded function `arctan (ε ln π) / ε`, and the limit `ε → 0` is taken by dominated convergence.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace NoneqMW

/-! ## Truncation of the logarithm -/

section Trunc

theorem abs_arctan_div_le (x : ℝ) : |Real.arctan x / x| ≤ 1 := by
  rw [abs_div]
  exact div_le_one_of_le₀ Real.abs_arctan_le_abs (abs_nonneg x)

theorem tendsto_arctan_div : Tendsto (fun t : ℝ => Real.arctan t / t) (𝓝[≠] 0) (𝓝 1) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.1 (Real.hasDerivAt_arctan 0)
  simp only [zero_add, Real.arctan_zero, sub_zero, smul_eq_mul] at h
  refine (h.congr fun t => ?_).trans (by simp)
  rw [div_eq_inv_mul]

theorem abs_inv_one_add_sq_le (x : ℝ) : |(1 + x ^ 2)⁻¹| ≤ 1 := by
  rw [abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])

theorem trunc_factor {ε : ℝ} (hε : 0 < ε) (l H : ℝ) :
    Real.arctan (ε * l) / ε * H = Real.arctan (ε * l) / (ε * l) * (l * H) := by
  by_cases h : l = 0
  · simp [h]
  · field_simp

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {l G H : α → ℝ}

theorem integrable_trunc (hl : AEStronglyMeasurable l μ) (hG : Integrable G μ) (hH : Integrable (fun a => l a * H a) μ)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun a => (1 + (ε * l a) ^ 2)⁻¹ * G a + Real.arctan (ε * l a) / ε * H a) μ := by
  simp only [trunc_factor hε]
  have h1 : AEMeasurable (fun a => ε * l a) μ := hl.aemeasurable.const_mul ε
  refine (hG.bdd_mul (c := 1) ?_ (Eventually.of_forall fun a => abs_inv_one_add_sq_le _)).add
    (hH.bdd_mul (c := 1) ?_ (Eventually.of_forall fun a => abs_arctan_div_le _))
  · exact ((h1.pow_const 2).const_add 1).inv.aestronglyMeasurable
  · exact ((Real.measurable_arctan.comp_aemeasurable h1).div h1).aestronglyMeasurable

/-- If all truncated integrals are zero, the full integral is zero. -/
theorem integral_eq_zero_of_trunc (hl : AEStronglyMeasurable l μ) (hG : Integrable G μ)
    (hH : Integrable (fun a => l a * H a) μ)
    (h0 : ∀ ε > 0, ∫ a, ((1 + (ε * l a) ^ 2)⁻¹ * G a + Real.arctan (ε * l a) / ε * H a) ∂μ = 0) :
    ∫ a, G a ∂μ + ∫ a, l a * H a ∂μ = 0 := by
  rw [← integral_add hG hH]
  have h1 : Tendsto (fun ε : ℝ => ∫ a, ((1 + (ε * l a) ^ 2)⁻¹ * G a + Real.arctan (ε * l a) / ε * H a) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ a, G a + l a * H a ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun a => ‖G a‖ + ‖l a * H a‖) ?_ ?_
      (hG.norm.add hH.norm) (Eventually.of_forall fun a => ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε hε using (integrable_trunc hl hG hH hε).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Eventually.of_forall fun a => ?_
      rw [trunc_factor hε]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_inv_one_add_sq_le _)
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_arctan_div_le _)
    · refine Tendsto.add ?_ ?_
      · have h2 : ContinuousAt (fun ε : ℝ => (1 + (ε * l a) ^ 2)⁻¹ * G a) 0 := by
          refine ContinuousAt.mul (ContinuousAt.inv₀ (by fun_prop) ?_) continuousAt_const
          positivity
        have h3 := h2.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using h3
      · by_cases h : l a = 0
        · simp [h]
        · have h2 : Tendsto (fun ε : ℝ => ε * l a) (𝓝[>] 0) (𝓝[≠] 0) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
            · have h3 : ContinuousAt (fun ε : ℝ => ε * l a) 0 := by fun_prop
              have h4 := h3.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
              simpa using h4
            · filter_upwards [self_mem_nhdsWithin] with ε hε using mul_ne_zero (ne_of_gt hε) h
          have h5 := (tendsto_arctan_div.comp h2).mul_const (l a * H a)
          rw [one_mul] at h5
          refine h5.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ε hε
          exact (trunc_factor hε _ _).symm
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε using (h0 ε hε).symm

/-- The integral of a positive function is positive. -/
theorem integral_pos_of_ae_pos (hμ : μ ≠ 0) (hG : Integrable G μ) (h0 : ∀ᵐ a ∂μ, 0 < G a) : 0 < ∫ a, G a ∂μ := by
  have h1 : 0 ≤ᵐ[μ] G := h0.mono fun a ha => ha.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae h1) fun h => hμ ?_
  have h2 := (integral_eq_zero_iff_of_nonneg_ae h1 hG).1 h.symm
  have h3 : ∀ᵐ a ∂μ, False := by
    filter_upwards [h0, h2] with a ha ha'
    rw [ha'] at ha
    exact lt_irrefl _ ha
  exact ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 h3)

end Trunc

/-! ## Integration by parts with a truncated function -/

section NoFluxProp

variable {L : ℝ} [Fact (0 < L)] {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Set (Tor L d ι)}

/-- The integration by parts in `Ω` holds for the vector field `U` and all bounded `C¹` functions. -/
def NoFlux (Ω : Set (Tor L d ι)) (U : ι → Fin d → Tor L d ι → ℝ) : Prop :=
  ∀ φ : Tor L d ι → ℝ, TorC 1 Ω φ → (∃ B, ∀ r ∈ Ω, |φ r| ≤ B) →
    IntegrableOn (fun r => ∑ i, ∑ c, (U i c r * dR i c φ r + φ r * dR i c (U i c) r)) Ω →
      ∫ r in Ω, ∑ i, ∑ c, (U i c r * dR i c φ r + φ r * dR i c (U i c) r) = 0

theorem hasDerivAt_trunc {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (fun x => Real.arctan (ε * x) / ε) (1 + (ε * x) ^ 2)⁻¹ x := by
  have h := (((hasDerivAt_id x).const_mul ε).arctan).div_const ε
  refine h.congr_deriv ?_
  simp only [id]
  have : 0 < 1 + (ε * x) ^ 2 := by positivity
  field_simp

theorem contDiff_trunc (ε : ℝ) : ContDiff ℝ 1 fun x => Real.arctan (ε * x) / ε :=
  ((contDiff_const.mul contDiff_id).arctan).div_const ε

theorem trunc_zero (hΩ : MeasurableSet Ω) {U : ι → Fin d → Tor L d ι → ℝ} (hU : NoFlux Ω U) {l : Tor L d ι → ℝ}
    (hl : TorC 1 Ω l) {ε : ℝ} (hε : 0 < ε)
    (hint : IntegrableOn (fun r => (1 + (ε * l r) ^ 2)⁻¹ * (∑ i, ∑ c, U i c r * dR i c l r) +
      Real.arctan (ε * l r) / ε * ∑ i, ∑ c, dR i c (U i c) r) Ω) :
    ∫ r in Ω, ((1 + (ε * l r) ^ 2)⁻¹ * (∑ i, ∑ c, U i c r * dR i c l r) +
      Real.arctan (ε * l r) / ε * ∑ i, ∑ c, dR i c (U i c) r) = 0 := by
  have h : Set.EqOn (fun r => (1 + (ε * l r) ^ 2)⁻¹ * (∑ i, ∑ c, U i c r * dR i c l r) +
      Real.arctan (ε * l r) / ε * ∑ i, ∑ c, dR i c (U i c) r)
      (fun r => ∑ i, ∑ c, (U i c r * dR i c (fun r => Real.arctan (ε * l r) / ε) r +
        Real.arctan (ε * l r) / ε * dR i c (U i c) r)) Ω := by
    intro r hr
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
    rw [dR_comp i c hl hr (hasDerivAt_trunc hε (l r))]
    ring
  rw [setIntegral_congr_fun hΩ h]
  refine hU _ (hl.comp fun r _ => (contDiff_trunc ε).contDiffAt) ⟨Real.pi / 2 / ε, fun r _ => ?_⟩
    ((integrableOn_congr_fun h hΩ).1 hint)
  rw [abs_div, abs_of_pos hε]
  refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hε.le
  · exact (Real.neg_pi_div_two_lt_arctan _).le
  · exact (Real.arctan_lt_pi_div_two _).le

end NoFluxProp

/-! ## The balance -/

namespace Model

variable {L : ℝ} [Fact (0 < L)] {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : Model 0 d ι (Tor L d ι)}
  {Jr : ι → Fin d → Conf 0 ι × Tor L d ι → ℝ} {Ω : Set (Tor L d ι)}

theorem StationaryFluid.jointC_log (hS : X.StationaryFluid Ω Jr) :
    JointC 1 Ω fun q => Real.log (X.dens q.1 q.2) := by
  intro s x hs hx
  refine ContDiffAt.log ((hS.dens_smooth s x hs hx).of_le (by norm_num)) ?_
  simp only [onSph_normalize hs]
  exact (hS.admissible.dens_pos s _ hs).ne'

theorem StationaryFluid.ref_eq (hS : X.StationaryFluid Ω Jr) :
    X.ref = (sphPi 0 ι).prod ((volume : Measure (Tor L d ι)).restrict Ω) := by rw [ref, hS.base_eq]

theorem StationaryFluid.ae_mem (hS : X.StationaryFluid Ω Jr) (hΩ : MeasurableSet Ω) : ∀ᵐ q ∂X.ref, q.2 ∈ Ω := by
  rw [hS.ref_eq]
  exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hΩ)

theorem aesm_log_dens (hX : X.Admissible) {μ : Measure (Conf 0 ι × Tor L d ι)} :
    AEStronglyMeasurable (fun q : Conf 0 ι × Tor L d ι => Real.log (X.dens q.1 q.2)) μ :=
  (Real.measurable_log.comp hX.dens_meas).aestronglyMeasurable

/-- `∫∫ J^r · ∇_r ln π + ∫∫ ln π ∇_r · J^r = 0` -/
theorem flow_add_div (hS : X.StationaryFluid Ω Jr) (hΩ : MeasurableSet Ω)
    (hJ : ∀ s, OnSph s → NoFlux Ω fun i c r => Jr i c (s, r)) :
    ∫ q, ∑ i, ∑ c, Jr i c q * dR i c (fun r => Real.log (X.dens q.1 r)) q.2 ∂X.ref +
      ∫ q, Real.log (X.dens q.1 q.2) * ∑ i, ∑ c, dR i c (fun r => Jr i c (q.1, r)) q.2 ∂X.ref = 0 := by
  refine integral_eq_zero_of_trunc (aesm_log_dens hS.admissible) hS.int_grad hS.int_div fun ε hε => ?_
  have hint := integrable_trunc (aesm_log_dens hS.admissible) hS.int_grad hS.int_div hε
  rw [hS.ref_eq] at hint ⊢
  rw [integral_prod _ hint]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [ae_onSph, hint.prod_right_ae] with s hs hs1
  exact trunc_zero hΩ (hJ s hs) (hS.jointC_log.torC hs) hε hs1

/-- The projected angular current is `(e_j · F_j - h s_{j,2}) π - D ℒ_j π`. -/
theorem kill_current (j : ι) (s : Conf 0 ι) (r : Tor L d ι) : ⟪kill 0 (s j), X.J j (s, r)⟫ =
    X.dens s r * (X.drift 0 j (s, r) - X.h * s j (Fin.succ 0)) - X.D * Lk j 0 (fun s => X.dens s r) s := by
  have h1 : ⟪kill 0 (s j), sGrad j (fun s => X.dens s r) s⟫ = Lk j 0 (fun s => X.dens s r) s := rfl
  rw [J, inner_sub_right, inner_smul_right, inner_smul_right, inner_add_right, inner_smul_right, inner_kill_proj, h1,
    drift]
  ring

theorem StationaryFluid.sphC_J (hS : X.StationaryFluid Ω Jr) {r : Tor L d ι} (hr : r ∈ Ω) (j : ι) :
    SphC 1 fun s => ⟪kill 0 (s j), X.J j (s, r)⟫ := by
  simp only [kill_current]
  have h1 : SphC 2 fun s => X.dens s r := hS.dens_smooth.sphC hr
  exact ((h1.of_le (by norm_num)).mul ((sphC_drift hS.admissible 0 j r).sub
    ((sphC_coord 1 j (Fin.succ 0)).const_mul X.h))).sub ((h1.Lk j 0).const_mul X.D)

theorem kill_current_eq (hX : X.Admissible) (j : ι) {s : Conf 0 ι} (hs : OnSph s) (r : Tor L d ι) :
    ⟪kill 0 (s j), X.J j (s, r)⟫ = X.dens s r * X.vel 0 j (s, r) := by
  have h := (hX.dens_pos s r hs).ne'
  rw [vel, v, inner_smul_right]
  field_simp

/-- At fixed positions the divergence of the positional current has integral zero. -/
theorem StationaryFluid.integral_div (hS : X.StationaryFluid Ω Jr) {r : Tor L d ι} (hr : r ∈ Ω) :
    ∫ s, ∑ i, ∑ c, dR i c (fun r' => Jr i c (s, r')) r ∂(sphPi 0 ι) = 0 := by
  have h1 : ∀ j, Integrable (Lk j 0 fun s' : Conf 0 ι => ⟪kill 0 (s' j), X.J j (s', r)⟫) (sphPi 0 ι) :=
    fun j => integrable_of_continuousOn (continuousOn_Lk (hS.sphC_J hr j) j 0)
  have h2 : ∫ s, -∑ j, Lk j 0 (fun s' : Conf 0 ι => ⟪kill 0 (s' j), X.J j (s', r)⟫) s ∂(sphPi 0 ι) = 0 := by
    rw [integral_neg, integral_finsetSum _ fun j _ => h1 j]
    simp only [integral_Lk (hS.sphC_J hr _), Finset.sum_const_zero, neg_zero]
  refine (integral_congr_ae ?_).trans h2
  filter_upwards [ae_onSph] with s hs
  linarith [hS.stationary s r hs hr]

/-- At fixed positions `∫ ln π ∇_r · J^r = ∑_j ∫ J_j ℒ_j ln π`. -/
theorem StationaryFluid.integral_log_div (hS : X.StationaryFluid Ω Jr) {r : Tor L d ι} (hr : r ∈ Ω) :
    ∫ s, Real.log (X.dens s r) * ∑ i, ∑ c, dR i c (fun r' => Jr i c (s, r')) r ∂(sphPi 0 ι) =
      ∫ s, X.dens s r * ∑ j, X.vel 0 j (s, r) * X.score 0 j (s, r) ∂(sphPi 0 ι) := by
  have hl : SphC 1 fun s => Real.log (X.dens s r) := hS.jointC_log.sphC hr
  have h1 : ∀ j, Integrable (Lk j 0 fun s : Conf 0 ι => Real.log (X.dens s r) * ⟪kill 0 (s j), X.J j (s, r)⟫)
      (sphPi 0 ι) := fun j => integrable_of_continuousOn (continuousOn_Lk (hl.mul (hS.sphC_J hr j)) j 0)
  have h2 : ∫ s, ∑ j, Lk j 0 (fun s : Conf 0 ι => Real.log (X.dens s r) * ⟪kill 0 (s j), X.J j (s, r)⟫) s
      ∂(sphPi 0 ι) = 0 := by
    rw [integral_finsetSum _ fun j _ => h1 j]
    simp only [integral_Lk (hl.mul (hS.sphC_J hr _)), Finset.sum_const_zero]
  have hdiv : Integrable (fun s => Real.log (X.dens s r) * ∑ i, ∑ c, dR i c (fun r' => Jr i c (s, r')) r)
      (sphPi 0 ι) := by
    refine integrable_of_continuousOn ((continuousOn_of_sphC hl).mul ?_)
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun c _ =>
      continuousOn_dR_slice (hS.current_smooth i c) hr i c
  have h3 := integral_add hdiv (integrable_finsetSum Finset.univ fun j _ => h1 j)
  rw [h2, add_zero] at h3
  rw [← h3]
  refine integral_congr_ae ?_
  filter_upwards [ae_onSph] with s hs
  simp only [Finset.mul_sum]
  have h4 := hS.stationary s r hs hr
  have h5 : ∑ i, ∑ c, Real.log (X.dens s r) * dR i c (fun r' => Jr i c (s, r')) r =
      -∑ j, Real.log (X.dens s r) * Lk j 0 (fun s' : Conf 0 ι => ⟪kill 0 (s' j), X.J j (s', r)⟫) s := by
    simp only [← Finset.mul_sum]
    rw [← mul_neg]
    congr 1
    linarith
  rw [h5, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Lk_mul hl (hS.sphC_J hr j) hs, kill_current_eq hS.admissible j hs]
  change _ + _ - _ = X.dens s r * (X.vel 0 j (s, r) * Lk j 0 (fun s => Real.log (X.dens s r)) s)
  ring

/-- `∫∫ ln π ∇_r · J^r = ∑_j 𝔼 [v_j ℒ_j ln π]` -/
theorem StationaryFluid.integral_log_div_ref (hS : X.StationaryFluid Ω Jr) (hΩ : MeasurableSet Ω) :
    ∫ q, Real.log (X.dens q.1 q.2) * ∑ i, ∑ c, dR i c (fun r => Jr i c (q.1, r)) q.2 ∂X.ref =
      ∑ j, X.ex fun q => X.vel 0 j q * X.score 0 j q := by
  have hX := hS.admissible
  have h1 : ∀ j, Integrable (fun q => X.vel 0 j q * X.score 0 j q) X.law :=
    fun j => (memLp_vel hX 0 j).integrable_mul (memLp_score hX 0 j)
  have h2 : Integrable (fun q => X.dens q.1 q.2 * ∑ j, X.vel 0 j q * X.score 0 j q) X.ref := by
    simpa only [smul_eq_mul] using (integrable_law_iff hX _).1 (integrable_finsetSum Finset.univ fun j _ => h1 j)
  have h3 : ∑ j, X.ex (fun q => X.vel 0 j q * X.score 0 j q) =
      ∫ q, X.dens q.1 q.2 * ∑ j, X.vel 0 j q * X.score 0 j q ∂X.ref := by
    simp only [ex]
    rw [← integral_finsetSum _ fun j _ => h1 j]
    simpa only [smul_eq_mul, ex] using ex_eq_ref hX fun q => ∑ j, X.vel 0 j q * X.score 0 j q
  have hd := hS.int_div
  rw [h3]
  rw [hS.ref_eq] at hd h2 ⊢
  rw [integral_prod_symm _ hd, integral_prod_symm _ h2]
  refine setIntegral_congr_fun hΩ fun r hr => ?_
  exact hS.integral_log_div hr

/-- **The real-space sum is the information flow**, if the integration by parts in the positions holds for the
positional current at all angles. -/
theorem StationaryFluid.sum_eq_Idot (hS : X.StationaryFluid Ω Jr) (hΩ : MeasurableSet Ω)
    (hJ : ∀ s, OnSph s → NoFlux Ω fun i c r => Jr i c (s, r)) :
    -(1 / X.N * ∑ j, X.ex fun q => X.vel 0 j q * X.score 0 j q) = X.Idot Jr := by
  have h := flow_add_div hS hΩ hJ
  rw [hS.integral_log_div_ref hΩ] at h
  rw [Idot, eq_neg_of_add_eq_zero_left h]
  ring

/-! ### The marginal densities -/

theorem integrable_dens (hX : X.Admissible) : Integrable (fun q => X.dens q.1 q.2) X.ref := by
  have := hX.total
  simpa using (integrable_law_iff hX fun _ => (1 : ℝ)).1 (integrable_const 1)

theorem ref_ne_zero (hX : X.Admissible) : X.ref ≠ 0 := by
  have := hX.total
  intro h
  have h1 : X.law = 0 := Measure.absolutelyContinuous_zero_iff.1 (h ▸ law_ac)
  exact IsProbabilityMeasure.ne_zero X.law h1

theorem sphPi_ne_zero (hX : X.Admissible) : sphPi 0 ι ≠ 0 := by
  intro h
  exact ref_ne_zero hX (by rw [ref, h, Measure.zero_prod])

theorem base_ne_zero (hX : X.Admissible) : X.base ≠ 0 := by
  intro h
  exact ref_ne_zero hX (by rw [ref, h, Measure.prod_zero])

theorem ae_pth_pos (hX : X.Admissible) : ∀ᵐ s ∂(sphPi 0 ι), 0 < X.pth s := by
  have := hX.sigmaFinite
  have h := integrable_dens hX
  rw [ref] at h
  filter_upwards [ae_onSph, h.prod_right_ae] with s hs hs1
  exact integral_pos_of_ae_pos (base_ne_zero hX) hs1 (Eventually.of_forall fun r => hX.dens_pos s r hs)

theorem StationaryFluid.pr_pos (hS : X.StationaryFluid Ω Jr) {r : Tor L d ι} (hr : r ∈ Ω) : 0 < X.pr r := by
  refine integral_pos_of_ae_pos (sphPi_ne_zero hS.admissible)
    (integrable_of_continuousOn (continuousOn_of_sphC ((hS.dens_smooth.of_le (m := 1) (by norm_num)).sphC hr))) ?_
  filter_upwards [ae_onSph] with s hs using hS.admissible.dens_pos s r hs

theorem StationaryFluid.torC_pr (hS : X.StationaryFluid Ω Jr) (hΩ : IsOpen Ω) : TorC 1 Ω X.pr :=
  (integral_slice hΩ (hS.dens_smooth.of_le (m := 1) (by norm_num))).1

theorem StationaryFluid.torC_log_pr (hS : X.StationaryFluid Ω Jr) (hΩ : IsOpen Ω) :
    TorC 1 Ω fun r => Real.log (X.pr r) :=
  (hS.torC_pr hΩ).comp fun _ hr => Real.contDiffAt_log.2 (hS.pr_pos hr).ne'

/-- The marginal current has divergence zero. -/
theorem StationaryFluid.div_Jbar (hS : X.StationaryFluid Ω Jr) (hΩ : IsOpen Ω) {r : Tor L d ι} (hr : r ∈ Ω) :
    ∑ i, ∑ c, dR i c (Jbar Jr i c) r = 0 := by
  have h1 : ∀ i c, dR i c (Jbar Jr i c) r = ∫ s, dR i c (fun r' => Jr i c (s, r')) r ∂(sphPi 0 ι) :=
    fun i c => (integral_slice hΩ (hS.current_smooth i c)).2 r hr i c
  have h2 : ∀ i c, Integrable (fun s => dR i c (fun r' => Jr i c (s, r')) r) (sphPi 0 ι) :=
    fun i c => integrable_of_continuousOn (continuousOn_dR_slice (hS.current_smooth i c) hr i c)
  simp only [h1]
  rw [← hS.integral_div hr, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun c _ => h2 i c]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun c _ => h2 i c]

/-- `∫ J̄^r · ∇_r ln p_r = 0` -/
theorem StationaryFluid.integral_marginal (hS : X.StationaryFluid Ω Jr) (hΩ : IsOpen Ω) (hJ : NoFlux Ω (Jbar Jr)) :
    ∫ r in Ω, ∑ i, ∑ c, Jbar Jr i c r * dR i c (fun r' => Real.log (X.pr r')) r = 0 := by
  have hl : AEStronglyMeasurable (fun r => Real.log (X.pr r)) (volume.restrict Ω) :=
    (hS.torC_log_pr hΩ).continuousOn.aestronglyMeasurable hΩ.measurableSet
  have hG := hS.int_marginal
  rw [hS.base_eq] at hG
  have h0 : Set.EqOn (fun r => Real.log (X.pr r) * ∑ i, ∑ c, dR i c (Jbar Jr i c) r) (fun _ => 0) Ω := by
    intro r hr
    simp only [hS.div_Jbar hΩ hr, mul_zero]
  have hH : IntegrableOn (fun r => Real.log (X.pr r) * ∑ i, ∑ c, dR i c (Jbar Jr i c) r) Ω :=
    (integrableOn_congr_fun h0 hΩ.measurableSet).2 integrableOn_zero
  have h := integral_eq_zero_of_trunc hl hG hH fun ε hε =>
    trunc_zero hΩ.measurableSet hJ (hS.torC_log_pr hΩ) hε (integrable_trunc hl hG hH hε)
  rwa [setIntegral_congr_fun hΩ.measurableSet h0, integral_zero, add_zero] at h

/-! ### The mutual-information form -/

theorem StationaryFluid.sum_log_div (hS : X.StationaryFluid Ω Jr) (hΩ : IsOpen Ω) {s : Conf 0 ι} (hs : OnSph s)
    (h0 : 0 < X.pth s) {r : Tor L d ι} (hr : r ∈ Ω) :
    ∑ i, ∑ c, Jr i c (s, r) * dR i c (fun r' => Real.log (X.dens s r' / (X.pr r' * X.pth s))) r =
      ∑ i, ∑ c, Jr i c (s, r) * dR i c (fun r' => Real.log (X.dens s r')) r -
        ∑ i, ∑ c, Jr i c (s, r) * dR i c (fun r' => Real.log (X.pr r')) r := by
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
  rw [dR_log_div i c ((hS.dens_smooth.of_le (m := 1) (by norm_num)).torC hs) (hS.torC_pr hΩ) hr
    (hS.admissible.dens_pos s r hs).ne' (hS.pr_pos hr).ne' h0.ne']

theorem StationaryFluid.integrable_Jr (hS : X.StationaryFluid Ω Jr) {r : Tor L d ι} (hr : r ∈ Ω) (i : ι) (c : Fin d) :
    Integrable (fun s => Jr i c (s, r)) (sphPi 0 ι) :=
  integrable_of_continuousOn (continuousOn_of_sphC ((hS.current_smooth i c).sphC hr))

theorem StationaryFluid.integral_Jr_log_pr (hS : X.StationaryFluid Ω Jr) {r : Tor L d ι} (hr : r ∈ Ω) :
    Integrable (fun s => ∑ i, ∑ c, Jr i c (s, r) * dR i c (fun r' => Real.log (X.pr r')) r) (sphPi 0 ι) ∧
      ∫ s, ∑ i, ∑ c, Jr i c (s, r) * dR i c (fun r' => Real.log (X.pr r')) r ∂(sphPi 0 ι) =
        ∑ i, ∑ c, Jbar Jr i c r * dR i c (fun r' => Real.log (X.pr r')) r := by
  have h1 : ∀ i c, Integrable (fun s => Jr i c (s, r) * dR i c (fun r' => Real.log (X.pr r')) r) (sphPi 0 ι) :=
    fun i c => (hS.integrable_Jr hr i c).mul_const _
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun c _ => h1 i c, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun c _ => h1 i c]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun c _ => h1 i c]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_mul_const, Jbar]

/-- The mutual-information form of the flow, with the integral over the angles taken first. -/
theorem StationaryFluid.Idot_eq_iterated (hS : X.StationaryFluid Ω Jr) (hΩ : IsOpen Ω) (hJ : NoFlux Ω (Jbar Jr)) :
    X.Idot Jr = 1 / X.N * ∫ r in Ω, ∫ s, ∑ i, ∑ c,
        Jr i c (s, r) * dR i c (fun r' => Real.log (X.dens s r' / (X.pr r' * X.pth s))) r ∂(sphPi 0 ι) := by
  have hg := hS.int_grad
  rw [Idot]
  rw [hS.ref_eq] at hg ⊢
  rw [integral_prod_symm _ hg]
  congr 1
  have hm := hS.int_marginal
  rw [hS.base_eq] at hm
  have h1 := integral_sub hg.integral_prod_right hm
  rw [hS.integral_marginal hΩ hJ, sub_zero] at h1
  rw [← h1]
  refine setIntegral_congr_fun hΩ.measurableSet fun r hr => ?_
  have h2 := hS.integral_Jr_log_pr hr
  have h3 : Integrable (fun s => ∑ i, ∑ c, Jr i c (s, r) * dR i c (fun r' => Real.log (X.dens s r')) r) (sphPi 0 ι) :=
    integrable_of_continuousOn (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun c _ =>
      (continuousOn_of_sphC ((hS.current_smooth i c).sphC hr)).mul (continuousOn_dR_slice hS.jointC_log hr i c))
  simp only
  rw [← h2.2, ← integral_sub h3 h2.1]
  refine integral_congr_ae ?_
  filter_upwards [ae_onSph, ae_pth_pos hS.admissible] with s hs hs1
  exact (hS.sum_log_div hΩ hs hs1 hr).symm

end Model

end NoneqMW
