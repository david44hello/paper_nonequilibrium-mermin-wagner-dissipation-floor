-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Defs
public import NoneqMW.Proofs.Law
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# The hypotheses of the lattice bounds of Theorem 3.3 hold together

Independent spins with density proportional to `exp(s_{j,1})` and zero drift form an admissible lattice family with
spontaneous order, zero stiffness and finite dissipation.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace NoneqMW

/-! ## Integrals over one sphere -/

section OneSphere

variable {p : ℕ}

theorem norm_e1 : ‖e1 p‖ = 1 := by simp [e1]

theorem e1_zero : e1 p 0 = 1 := by simp [e1]

theorem continuous_coord_zero : Continuous fun x : E p => x 0 := by fun_prop

/-- An open set that contains a unit vector has positive surface measure. -/
theorem sph_pos_of_isOpen {U : Set (E p)} (hU : IsOpen U) {x : E p} (hx : x ∈ U) (hn : ‖x‖ = 1) : 0 < sph p U := by
  rw [sph, Measure.map_apply measurable_subtype_coe hU.measurableSet]
  exact (hU.preimage continuous_subtype_val).measure_pos _ ⟨⟨x, by simpa using hn⟩, hx⟩

theorem integrable_sph {f : E p → ℝ} (hf : Continuous f) : Integrable f (sph p) := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E p) 1).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_norm_sph] with x hx using hC x (by simpa using hx)

/-- A continuous function that is nonnegative on the sphere and positive at one unit vector has positive integral. -/
theorem integral_sph_pos {f : E p → ℝ} (hf : Continuous f) (h0 : ∀ x, ‖x‖ = 1 → 0 ≤ f x) {x : E p} (hn : ‖x‖ = 1)
    (hx : 0 < f x) : 0 < ∫ y, f y ∂(sph p) := by
  rw [integral_pos_iff_support_of_nonneg_ae (ae_norm_sph.mono fun y hy => h0 y hy) (integrable_sph hf)]
  refine (sph_pos_of_isOpen (isOpen_lt continuous_const hf) (x := x) hx hn).trans_le (measure_mono ?_)
  intro y hy
  exact (ne_of_gt hy : f y ≠ 0)

/-- The partition function `Z = ∫ exp(x₁)` of one spin. -/
def witZ (p : ℕ) : ℝ := ∫ x : E p, Real.exp (x 0) ∂(sph p)

/-- The magnetization `m = Z⁻¹ ∫ x₁ exp(x₁)` of one spin. -/
def witM (p : ℕ) : ℝ := ∫ x : E p, Real.exp (x 0) / witZ p * x 0 ∂(sph p)

theorem witZ_pos : 0 < witZ p :=
  integral_sph_pos (by fun_prop) (fun x _ => (Real.exp_pos _).le) norm_e1 (Real.exp_pos _)

theorem integral_witZ : ∫ x : E p, Real.exp (x 0) / witZ p ∂(sph p) = 1 := by
  rw [integral_div]; exact div_self witZ_pos.ne'

theorem integral_neg_sph (f : E p → ℝ) : ∫ x, f (-x) ∂(sph p) = ∫ x, f x ∂(sph p) :=
  (measurePreserving_sph (LinearIsometryEquiv.neg ℝ : E p ≃ₗᵢ[ℝ] E p)).integral_comp
    (LinearIsometryEquiv.neg ℝ : E p ≃ₗᵢ[ℝ] E p).toHomeomorph.measurableEmbedding f

theorem mul_exp_sub_nonneg (t : ℝ) : 0 ≤ t * (Real.exp t - Real.exp (-t)) := by
  rcases le_total 0 t with h | h
  · exact mul_nonneg h (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))
  · exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.2 (Real.exp_le_exp.2 (by linarith)))

/-- The density `exp(x₁)/Z` orders the spin. -/
theorem witM_pos : 0 < witM p := by
  have hZ := witZ_pos (p := p)
  have h1 : Integrable (fun x : E p => Real.exp (x 0) / witZ p * x 0) (sph p) := integrable_sph (by fun_prop)
  have h2 : Integrable (fun x : E p => Real.exp ((-x) 0) / witZ p * (-x) 0) (sph p) := integrable_sph (by fun_prop)
  have h3 : witM p + witM p = ∫ x : E p, (witZ p)⁻¹ * (x 0 * (Real.exp (x 0) - Real.exp (-x 0))) ∂(sph p) := by
    conv_lhs => rw [witM]; arg 2; rw [← integral_neg_sph]
    rw [← integral_add h1 h2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [PiLp.neg_apply]
    ring
  have h4 : 0 < witM p + witM p := by
    rw [h3]
    refine integral_sph_pos (by fun_prop) (fun x _ => mul_nonneg (inv_pos.2 hZ).le (mul_exp_sub_nonneg _))
      (norm_e1 (p := p)) (mul_pos (inv_pos.2 hZ) ?_)
    rw [e1_zero, one_mul, sub_pos]
    exact Real.exp_lt_exp.2 (by norm_num)
  linarith

theorem witM_lt_one : witM p < 1 := by
  have hZ := witZ_pos (p := p)
  have h1 : Integrable (fun x : E p => Real.exp (x 0) / witZ p * x 0) (sph p) := integrable_sph (by fun_prop)
  have h2 : Integrable (fun x : E p => Real.exp (x 0) / witZ p) (sph p) := integrable_sph (by fun_prop)
  have h3 : 1 - witM p = ∫ x : E p, Real.exp (x 0) / witZ p * (1 - x 0) ∂(sph p) := by
    have h := integral_sub h2 h1
    rw [integral_witZ] at h
    refine h.symm.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
    ring
  have h4 : 0 < 1 - witM p := by
    rw [h3]
    refine integral_sph_pos (by fun_prop) (fun x hx => mul_nonneg (div_pos (Real.exp_pos _) hZ).le ?_)
      (x := -e1 p) (by rw [norm_neg, norm_e1]) (mul_pos (div_pos (Real.exp_pos _) hZ) ?_)
    · have h5 : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0
      linarith [le_abs_self (x 0)]
    · rw [PiLp.neg_apply, e1_zero]; norm_num
  linarith

/-! ## The sphere gradient of a function of the first coordinate -/

theorem inner_e1 (s : E p) : ⟪s, e1 p⟫ = s 0 := by simp [e1, EuclideanSpace.inner_single_right]

theorem norm_proj_e1_le {s : E p} (hs : ‖s‖ = 1) : ‖proj s (e1 p)‖ ≤ 1 := by
  have h : ‖proj s (e1 p)‖ ^ 2 = 1 - s 0 ^ 2 := by
    have h1 : ⟪e1 p, s⟫ = s 0 := by rw [real_inner_comm, inner_e1]
    rw [proj, norm_sub_sq_real, norm_e1, inner_smul_right, h1, inner_e1, norm_smul, hs, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [norm_nonneg (proj s (e1 p)), sq_nonneg (s 0)]

theorem continuous_proj_e1 : Continuous fun s : E p => proj s (e1 p) := by
  unfold proj; fun_prop

theorem hasFDerivAt_norm_unit {s : E p} (hs : ‖s‖ = 1) : HasFDerivAt (fun x : E p => ‖x‖) (innerSL ℝ s) s := by
  have h := (hasStrictFDerivAt_norm_sq s).hasFDerivAt.sqrt (by simp [hs])
  have hf : (fun x : E p => √(‖x‖ ^ 2)) = fun x => ‖x‖ := by
    ext x; exact Real.sqrt_sq (norm_nonneg x)
  rw [hf] at h
  refine h.congr_fderiv ?_
  ext y
  simp [hs]

/-- At a unit vector `s` the gradient of `x ↦ x₁/|x|` is `P_s ê₁`. -/
theorem hasGradientAt_normalize_zero {s : E p} (hs : ‖s‖ = 1) :
    HasGradientAt (fun x : E p => NormedSpace.normalize x 0) (proj s (e1 p)) s := by
  have hne : ‖s‖ ≠ 0 := by simp [hs]
  have h1 := (hasDerivAt_inv hne).comp_hasFDerivAt s (hasFDerivAt_norm_unit hs)
  have h2 : HasFDerivAt (fun x : E p => x 0) (EuclideanSpace.proj 0 : E p →L[ℝ] ℝ) s :=
    (EuclideanSpace.proj 0 : E p →L[ℝ] ℝ).hasFDerivAt
  have h3 := h1.mul h2
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_fderiv ?_
  · simp [NormedSpace.normalize]
  · ext y
    have hy : ⟪e1 p, y⟫ = y 0 := by rw [real_inner_comm, inner_e1]
    simp [hs, proj, inner_e1, hy]
    ring

end OneSphere

/-! ## The product density -/

section Product

variable {p d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- If `f` depends on the spin `j` through `φ(s_{j,1})`, then `∇_{𝕊,j} f = φ'(s_{j,1}) P_{s_j} ê₁`. -/
theorem sGrad_of_coord {f : Conf p ι → ℝ} {φ : ℝ → ℝ} {φ' : ℝ} {s : Conf p ι} (hs : OnSph s) (j : ι)
    (h : ∀ x : E p, rad f (Function.update s j x) = φ (NormedSpace.normalize x 0)) (hφ : HasDerivAt φ φ' (s j 0)) :
    sGrad j f s = φ' • proj (s j) (e1 p) := by
  have hn : NormedSpace.normalize (s j) 0 = s j 0 := by simp [NormedSpace.normalize, hs j]
  have h1 := (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_normalize_zero (hs j)))
  have h2 := (hn.symm ▸ hφ : HasDerivAt φ φ' (NormedSpace.normalize (s j) 0)).comp_hasFDerivAt (s j) h1
  have h3 : HasGradientAt (fun x => rad f (Function.update s j x)) (φ' • proj (s j) (e1 p)) (s j) := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun x => h x)).congr_fderiv ?_
    ext y
    simp
  exact h3.gradient

/-- The density `∏_j exp(s_{j,1})/Z` of independent spins. -/
def witDens (s : Conf p ι) : ℝ := ∏ j, Real.exp (s j 0) / witZ p

theorem witDens_pos (s : Conf p ι) : 0 < witDens s :=
  Finset.prod_pos fun _ _ => div_pos (Real.exp_pos _) witZ_pos

theorem continuous_witDens : Continuous (witDens : Conf p ι → ℝ) := by
  unfold witDens; fun_prop

theorem sphC_witDens (r : ℕ) : SphC r (witDens : Conf p ι → ℝ) := by
  intro s hs
  refine contDiffAt_prod fun j _ => ?_
  exact (Real.contDiff_exp.contDiffAt.comp s (sphC_coord r j 0 s hs)).div_const _

/-- The factor of the density that does not contain the spin `j`. -/
def witRest (j : ι) (s : Conf p ι) : ℝ := ∏ i ∈ Finset.univ.erase j, Real.exp (s i 0) / witZ p

theorem witDens_eq (j : ι) (s : Conf p ι) : witDens s = Real.exp (s j 0) / witZ p * witRest j s :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm

theorem rad_witDens_update {s : Conf p ι} (hs : OnSph s) (j : ι) (x : E p) :
    rad witDens (Function.update s j x) = Real.exp (NormedSpace.normalize x 0) / witZ p * witRest j s := by
  rw [rad, witDens_eq j]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp [Finset.ne_of_mem_erase hi, NormedSpace.normalize, hs i]

theorem hasDerivAt_witDens (j : ι) (s : Conf p ι) :
    HasDerivAt (fun t => Real.exp t / witZ p * witRest j s) (witDens s) (s j 0) := by
  rw [witDens_eq j]
  exact ((Real.hasDerivAt_exp _).div_const _).mul_const _

theorem sGrad_witDens {s : Conf p ι} (hs : OnSph s) (j : ι) :
    sGrad j witDens s = witDens s • proj (s j) (e1 p) :=
  sGrad_of_coord hs j (rad_witDens_update hs j) (hasDerivAt_witDens j s)

theorem sGrad_log_witDens {s : Conf p ι} (hs : OnSph s) (j : ι) :
    sGrad j (fun s => Real.log (witDens s)) s = proj (s j) (e1 p) := by
  have h := (hasDerivAt_witDens j s).log (by rw [← witDens_eq j]; exact (witDens_pos s).ne')
  rw [← witDens_eq j, div_self (witDens_pos s).ne'] at h
  have h1 (x : E p) : rad (fun s => Real.log (witDens s)) (Function.update s j x)
      = Real.log (Real.exp (NormedSpace.normalize x 0) / witZ p * witRest j s) :=
    congrArg Real.log (rad_witDens_update hs j x)
  have h2 := sGrad_of_coord (φ := fun t => Real.log (Real.exp t / witZ p * witRest j s)) hs j h1 h
  rwa [one_smul] at h2

theorem integral_witDens : ∫ s : Conf p ι, witDens s ∂(sphPi p ι) = 1 := by
  have h := integral_fintype_prod_eq_prod (ι := ι) (𝕜 := ℝ) (fun (_ : ι) (x : E p) => Real.exp (x 0) / witZ p)
    (μ := fun _ => sph p)
  simp only [integral_witZ, Finset.prod_const_one] at h
  exact h

theorem integral_witDens_coord (j : ι) : ∫ s : Conf p ι, witDens s * s j 0 ∂(sphPi p ι) = witM p := by
  have h := integral_fintype_prod_eq_prod (ι := ι) (𝕜 := ℝ)
    (fun (i : ι) (x : E p) => Real.exp (x 0) / witZ p * if i = j then x 0 else 1) (μ := fun _ => sph p)
  have h1 : ∀ i, ∫ x : E p, Real.exp (x 0) / witZ p * (if i = j then x 0 else 1) ∂(sph p)
      = if i = j then witM p else 1 := by
    intro i
    by_cases hi : i = j
    · simp only [hi, ite_true]; rfl
    · simp only [hi, ite_false, mul_one]; exact integral_witZ
  simp only [h1, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h
  exact h

/-! ## The model of independent spins -/

/-- Independent spins with density `∏_j exp(s_{j,1})/Z` and zero drift, at fixed positions. -/
def witModel (p : ℕ) (D h L : ℝ) (pos : ι → Fin d → ℝ) : Model p d ι Unit where
  base := Measure.dirac ()
  Len := L
  pos := fun _ => pos
  F := fun _ _ _ => 0
  dens := fun s _ => witDens s
  D := D
  h := h

variable (D h L : ℝ) (pos : ι → Fin d → ℝ)

theorem witModel_ref : (witModel p D h L pos).ref = (sphPi p ι).map fun s => (s, ()) :=
  Measure.prod_dirac ()

theorem witModel_ae_onSph : ∀ᵐ q ∂(witModel p D h L pos).law, OnSph q.1 := by
  refine Model.law_ac ?_
  have : SFinite (witModel p D h L pos).base := inferInstanceAs (SFinite (Measure.dirac ()))
  exact Measure.quasiMeasurePreserving_fst.ae ae_onSph

theorem witModel_prob : IsProbabilityMeasure (witModel p D h L pos).law := by
  refine ⟨?_⟩
  have hc := continuous_witDens (p := p) (ι := ι)
  have hm : Measurable fun q : Conf p ι × Unit => ENNReal.ofReal (witDens q.1) :=
    (hc.measurable.comp measurable_fst).ennreal_ofReal
  rw [Model.law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, witModel_ref]
  refine (lintegral_map hm measurable_prodMk_right).trans ?_
  change ∫⁻ s : Conf p ι, ENNReal.ofReal (witDens s) ∂(sphPi p ι) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_continuousOn hc.continuousOn)
    (Eventually.of_forall fun s => (witDens_pos s).le), integral_witDens, ENNReal.ofReal_one]

/-- The mean velocity is `(h - D) P_{s_j} ê₁`. -/
theorem witModel_v (j : ι) {q : Conf p ι × Unit} (hq : OnSph q.1) :
    (witModel p D h L pos).v j q = (h - D) • proj (q.1 j) (e1 p) := by
  have h0 := (witDens_pos q.1).ne'
  change (witDens q.1)⁻¹ • (witDens q.1 • ((0 : E p) + h • proj (q.1 j) (e1 p)) - D • sGrad j witDens q.1) = _
  rw [sGrad_witDens hq, zero_add, smul_comm D, ← smul_sub, smul_smul, inv_mul_cancel₀ h0, one_smul, sub_smul]

theorem witModel_dF (a : Fin (p + 1)) (i j : ι) (q : Conf p ι × Unit) : (witModel p D h L pos).dF a i j q = 0 := by
  have h1 : (fun s => (witModel p D h L pos).drift a i (s, q.2)) = fun _ => 0 := by
    ext s; exact inner_zero_right _
  have h2 : sGrad j (fun _ : Conf p ι => (0 : ℝ)) q.1 = 0 := gradient_fun_const _ _
  rw [Model.dF, h1, Lk, h2, inner_zero_right]

theorem memLp_proj (j : ι) :
    MemLp (fun q : Conf p ι × Unit => proj (q.1 j) (e1 p)) 2 (witModel p D h L pos).law := by
  have := witModel_prob (p := p) D h L pos
  have h1 : Measurable fun s : E p => proj s (e1 p) := continuous_proj_e1.measurable
  have h2 : Measurable fun q : Conf p ι × Unit => q.1 j := (measurable_pi_apply j).comp measurable_fst
  have h3 : Measurable fun q : Conf p ι × Unit => proj (q.1 j) (e1 p) := h1.comp h2
  refine MemLp.of_bound h3.aestronglyMeasurable 1 ?_
  · filter_upwards [witModel_ae_onSph D h L pos] with q hq using norm_proj_e1_le (hq j)

variable {D L}

theorem witModel_admissible (hD : 0 < D) (hL : 0 < L) : (witModel p D h L pos).Admissible where
  D_pos := hD
  Len_pos := hL
  sigmaFinite := inferInstanceAs (SigmaFinite (Measure.dirac ()))
  pos_meas _ _ := measurable_const
  dens_meas := continuous_witDens.measurable.comp measurable_fst
  dens_pos s _ _ := witDens_pos s
  dens_smooth _ := sphC_witDens 1
  total := witModel_prob D h L pos
  F_tangent _ _ _ _ := inner_zero_right _
  F_smooth _ _ _ := sphC_const 1 0
  F_equivariant _ _ _ _ _ _ := (map_zero _).symm
  score_memLp j := by
    refine (memLp_congr_ae ?_).2 (memLp_proj D h L pos j)
    filter_upwards [witModel_ae_onSph D h L pos] with q hq using sGrad_log_witDens hq j
  v_memLp j := by
    refine (memLp_congr_ae ?_).2 ((memLp_proj D h L pos j).const_smul (h - D))
    filter_upwards [witModel_ae_onSph D h L pos] with q hq using witModel_v D h L pos j hq
  dF_integrable a i j := by
    have h0 : (witModel p D h L pos).dF a i j = fun _ => 0 := funext fun q => witModel_dF D h L pos a i j q
    rw [h0]; exact integrable_zero _ _ _
  drift_score_integrable a i j := by
    have h0 : (fun q => (witModel p D h L pos).drift a i q * (witModel p D h L pos).score a j q) = fun _ => 0 := by
      ext q
      have h1 : (witModel p D h L pos).drift a i q = 0 := inner_zero_right _
      rw [h1, zero_mul]
    rw [h0]; exact integrable_zero _ _ _

theorem witModel_K (a : Fin (p + 1)) (k : Fin d → ℝ) : (witModel p D h L pos).K a k = 0 := by
  simp [Model.K, witModel_dF, Model.ex]

theorem witModel_ex_coord (hD : 0 < D) (hL : 0 < L) (j : ι) :
    ((witModel p D h L pos).ex fun q => q.1 j 0) = witM p := by
  have hc : Continuous fun s : Conf p ι => witDens s * s j 0 := continuous_witDens.mul (by fun_prop)
  have hm : Measurable fun q : Conf p ι × Unit => witDens q.1 * q.1 j 0 := hc.measurable.comp measurable_fst
  rw [Model.ex_eq_ref (witModel_admissible h pos hD hL), witModel_ref]
  exact (integral_map measurable_prodMk_right.aemeasurable hm.aestronglyMeasurable).trans (integral_witDens_coord j)

theorem witModel_mag [Nonempty ι] (hD : 0 < D) (hL : 0 < L) : (witModel p D h L pos).mag = witM p := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Model.mag, witModel_ex_coord h pos hD hL, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Model.N]
  field_simp

theorem witModel_ex_v_le (hD : 0 < D) (hL : 0 < L) (j : ι) :
    ((witModel p D h L pos).ex fun q => ‖(witModel p D h L pos).v j q‖ ^ 2) ≤ (h - D) ^ 2 := by
  have hX := witModel_admissible (p := p) h pos hD hL
  have := hX.total
  refine (integral_mono_ae (hX.v_memLp j).integrable_norm_pow' (integrable_const ((h - D) ^ 2)) ?_).trans ?_
  · filter_upwards [witModel_ae_onSph D h L pos] with q hq
    have h1 := norm_proj_e1_le (hq j)
    have h2 := norm_nonneg (proj (q.1 j) (e1 p))
    rw [witModel_v D h L pos j hq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ h2 h1)
  · simp

theorem witModel_sigS_le [Nonempty ι] (hD : 0 < D) (hL : 0 < L) :
    (witModel p D h L pos).sigS ≤ (h - D) ^ 2 / D := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset ι)) =>
    witModel_ex_v_le (p := p) h pos hD hL j
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have h2 : (witModel p D h L pos).sigS ≤ 1 / (Fintype.card ι * D) * (Fintype.card ι * (h - D) ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (one_div_pos.2 (mul_pos hN hD)).le
  refine h2.trans_eq ?_
  field_simp

theorem witModel_sigFluct_le [Nonempty ι] (hD : 0 < D) (hL : 0 < L) :
    (witModel p D h L pos).sigFluct ≤ (h - D) ^ 2 / D := by
  refine (sub_le_self _ (mul_nonneg (one_div_pos.2 hD).le (Finset.sum_nonneg fun a _ => ?_))).trans
    (witModel_sigS_le (p := p) h pos hD hL)
  exact integral_nonneg fun q => sq_nonneg _

end Product

/-! ## The family -/

/-- For every number `p + 2` of spin components, every dimension, every positive number of layers and every positive
noise strength there is an admissible lattice family with order `m ∈ (0, 1)`, with `K = 0` at every wavevector and
with finite limiting dissipation. -/
theorem lattice_hypotheses_hold (p d M : ℕ) (hM : 0 < M) {D : ℝ} (hD : 0 < D) :
    ∃ (m : ℝ) (X : ∀ i : ℕ, ℝ → Model p d (Site d (i + 1) M) Unit),
      LatticeFamily D (fun i => i + 1) (fun _ => M) (fun _ => Unit) X ∧ HasOrder (fun i h => (X i h).mag) m ∧
        (∀ i h, 0 < h → ∀ a k, (X i h).K a k = 0) ∧ sigLim (fun i h => (X i h).sigFluct) < ⊤ := by
  have hL : ∀ i : ℕ, (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := fun i => by positivity
  have hne : ∀ i : ℕ, Nonempty (Site d (i + 1) M) := fun i => ⟨(0, ⟨0, hM⟩)⟩
  refine ⟨witM p, fun i h => witModel p D h ((i + 1 : ℕ) : ℝ) fun j c => ((j.1 c).val : ℝ), ?_, ?_, ?_, ?_⟩
  · exact
      { side := tendsto_add_atTop_nat 1
        layers := fun _ => hM
        admissible := fun i h _ => witModel_admissible h _ hD (hL i)
        lattice := fun i h _ => ⟨rfl, fun _ _ _ => rfl⟩
        noise := fun _ _ _ => rfl
        field := fun _ _ _ => rfl }
  · refine ⟨witM_pos, witM_lt_one, ?_⟩
    have h1 : ∀ (i : ℕ) (h : ℝ),
        (witModel p D h ((i + 1 : ℕ) : ℝ) fun (j : Site d (i + 1) M) c => ((j.1 c).val : ℝ)).mag = witM p :=
      fun i h => witModel_mag h _ hD (hL i)
    simp only [h1, liminf_const]
    exact tendsto_const_nhds
  · exact fun i h _ a k => witModel_K h _ a k
  · refine lt_of_le_of_lt ?_ (EReal.coe_lt_top ((D + 1) ^ 2 / D))
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with h hh
    refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun i => ?_)
    refine EReal.coe_le_coe_iff.2 ((witModel_sigFluct_le h _ hD (hL i)).trans ?_)
    have h2 : (h - D) ^ 2 ≤ (D + 1) ^ 2 := by nlinarith [hh.1, hh.2, mul_pos hD hh.1]
    gcongr

end NoneqMW

end
