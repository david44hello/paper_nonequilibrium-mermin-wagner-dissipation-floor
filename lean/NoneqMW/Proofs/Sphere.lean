-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Defs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Integration by parts on products of spheres
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal Pointwise

noncomputable section

set_option linter.unusedSectionVars false

namespace NoneqMW

variable {p : ℕ}

/-! ## The rotation in the plane `(1, α)` -/

/-- The rotation by the angle `t` in the plane `(1, α)`. -/
def rotFun (a : Fin (p + 1)) (t : ℝ) (s : E p) : E p :=
  s + ((Real.cos t - 1) * s 0 - Real.sin t * s a.succ) • EuclideanSpace.single 0 (1 : ℝ)
    + (Real.sin t * s 0 + (Real.cos t - 1) * s a.succ) • EuclideanSpace.single a.succ (1 : ℝ)

theorem rotFun_zero_coord (a : Fin (p + 1)) (t : ℝ) (s : E p) :
    rotFun a t s 0 = Real.cos t * s 0 - Real.sin t * s a.succ := by
  simp [rotFun, (Fin.succ_ne_zero a).symm]; ring

theorem rotFun_succ_coord (a : Fin (p + 1)) (t : ℝ) (s : E p) :
    rotFun a t s a.succ = Real.sin t * s 0 + Real.cos t * s a.succ := by
  simp [rotFun, Fin.succ_ne_zero a]; ring

theorem rotFun_other (a : Fin (p + 1)) (t : ℝ) (s : E p) {i : Fin (p + 2)} (h0 : i ≠ 0) (ha : i ≠ a.succ) :
    rotFun a t s i = s i := by
  simp [rotFun, h0, ha]

theorem rotFun_add (a : Fin (p + 1)) (t u : ℝ) (s : E p) : rotFun a t (rotFun a u s) = rotFun a (t + u) s := by
  ext i
  by_cases h0 : i = 0
  · subst h0
    simp only [rotFun_zero_coord, rotFun_succ_coord, Real.cos_add, Real.sin_add]; ring
  by_cases ha : i = a.succ
  · subst ha
    simp only [rotFun_zero_coord, rotFun_succ_coord, Real.cos_add, Real.sin_add]; ring
  · simp only [rotFun_other a _ _ h0 ha]

theorem rotFun_zero (a : Fin (p + 1)) (s : E p) : rotFun a 0 s = s := by simp [rotFun]

theorem rotFun_two_pi (a : Fin (p + 1)) (s : E p) : rotFun a (2 * Real.pi) s = s := by simp [rotFun]

theorem norm_rotFun (a : Fin (p + 1)) (t : ℝ) (s : E p) : ‖rotFun a t s‖ = ‖s‖ := by
  have key : ∑ i, (rotFun a t s i) ^ 2 = ∑ i, (s i) ^ 2 := by
    rw [Fin.sum_univ_succ (fun i => (rotFun a t s i) ^ 2), Fin.sum_univ_succ (fun i => (s i) ^ 2),
      ← Finset.add_sum_erase _ (fun i : Fin (p + 1) => (rotFun a t s i.succ) ^ 2) (Finset.mem_univ a),
      ← Finset.add_sum_erase _ (fun i : Fin (p + 1) => (s i.succ) ^ 2) (Finset.mem_univ a)]
    have h : ∑ i ∈ Finset.univ.erase a, (rotFun a t s i.succ) ^ 2 = ∑ i ∈ Finset.univ.erase a, (s i.succ) ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [rotFun_other a t s (Fin.succ_ne_zero i)
        (fun h => (Finset.ne_of_mem_erase hi) (Fin.succ_injective _ h))]
    rw [h, rotFun_zero_coord, rotFun_succ_coord]
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs, key]

/-- The rotation as a linear isometry equivalence. -/
def rot (a : Fin (p + 1)) (t : ℝ) : E p ≃ₗᵢ[ℝ] E p where
  toFun := rotFun a t
  invFun := rotFun a (-t)
  left_inv s := by rw [rotFun_add]; simp [rotFun_zero]
  right_inv s := by rw [rotFun_add]; simp [rotFun_zero]
  map_add' x y := by
    ext i; simp only [rotFun, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  map_smul' c x := by
    ext i; simp only [rotFun, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  norm_map' s := norm_rotFun a t s

@[simp] theorem rot_apply (a : Fin (p + 1)) (t : ℝ) (s : E p) : rot a t s = rotFun a t s := rfl

theorem hasDerivAt_rotFun (a : Fin (p + 1)) (t : ℝ) (s : E p) :
    HasDerivAt (fun u => rotFun a u s) (kill a (rotFun a t s)) t := by
  have h1 : HasDerivAt (fun u => (Real.cos u - 1) * s 0 - Real.sin u * s a.succ)
      (-(rotFun a t s a.succ)) t := by
    have := (((Real.hasDerivAt_cos t).sub_const 1).mul_const (s 0)).sub ((Real.hasDerivAt_sin t).mul_const (s a.succ))
    convert this using 1
    rw [rotFun_succ_coord]; ring
  have h2 : HasDerivAt (fun u => Real.sin u * s 0 + (Real.cos u - 1) * s a.succ) (rotFun a t s 0) t := by
    have := ((Real.hasDerivAt_sin t).mul_const (s 0)).add
      (((Real.hasDerivAt_cos t).sub_const 1).mul_const (s a.succ))
    convert this using 1
    rw [rotFun_zero_coord]; ring
  have := ((hasDerivAt_const t s).add (h1.smul_const (EuclideanSpace.single 0 (1 : ℝ)))).add
    (h2.smul_const (EuclideanSpace.single a.succ (1 : ℝ)))
  exact this.congr_deriv (by simp only [kill]; module)

/-! ## Rotation invariance of the sphere measure -/

instance : IsFiniteMeasure (sph p) := by unfold sph; infer_instance

theorem ae_norm_sph : ∀ᵐ s ∂(sph p), ‖s‖ = 1 := by
  rw [sph, ae_map_iff measurable_subtype_coe.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)]
  exact Eventually.of_forall fun s => by simp

theorem sph_apply {A : Set (E p)} (hA : MeasurableSet A) :
    sph p A = (Module.finrank ℝ (E p)) * volume (Set.Ioo (0 : ℝ) 1 • (A ∩ Metric.sphere 0 1)) := by
  rw [sph, Measure.map_apply measurable_subtype_coe hA,
    Measure.toSphere_apply' _ (measurable_subtype_coe hA), Subtype.image_preimage_coe, Set.inter_comm]

theorem measurePreserving_sph (R : E p ≃ₗᵢ[ℝ] E p) : MeasurePreserving R (sph p) (sph p) := by
  refine ⟨R.continuous.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply R.continuous.measurable hA, sph_apply hA, sph_apply (R.continuous.measurable hA)]
  congr 1
  have : Set.Ioo (0 : ℝ) 1 • (R ⁻¹' A ∩ Metric.sphere 0 1) = R ⁻¹' (Set.Ioo (0 : ℝ) 1 • (A ∩ Metric.sphere 0 1)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_inter_iff, Set.mem_preimage, mem_sphere_iff_norm, sub_zero]
    constructor
    · rintro ⟨r, hr, y, ⟨hy, hn⟩, rfl⟩
      exact ⟨r, hr, R y, ⟨hy, by simpa using hn⟩, by simp⟩
    · rintro ⟨r, hr, y, ⟨hy, hn⟩, h⟩
      refine ⟨r, hr, R.symm y, ⟨by simpa using hy, by simpa using hn⟩, ?_⟩
      apply R.injective; simpa using h
  rw [this]
  exact R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding _

/-! ## Rotating one spin -/

variable {ι : Type} [DecidableEq ι]

/-- Rotate the spin `j` by the angle `t` in the plane `(1, α)`. -/
def rotAt (j : ι) (a : Fin (p + 1)) (t : ℝ) (s : Conf p ι) : Conf p ι := Function.update s j (rotFun a t (s j))

theorem onSph_rotAt {s : Conf p ι} (hs : OnSph s) (j : ι) (a : Fin (p + 1)) (t : ℝ) : OnSph (rotAt j a t s) := by
  intro i
  by_cases h : i = j
  · subst h; simp [rotAt, norm_rotFun, hs i]
  · simp [rotAt, h, hs i]

theorem rotAt_zero (j : ι) (a : Fin (p + 1)) (s : Conf p ι) : rotAt j a 0 s = s := by simp [rotAt, rotFun_zero]

theorem rad_eq {f : Conf p ι → ℝ} {s : Conf p ι} (hs : OnSph s) : rad f s = f s := by
  unfold rad; congr 1; ext1 i; simp [NormedSpace.normalize, hs i]

variable [Fintype ι]

theorem measurePreserving_rotAt (j : ι) (a : Fin (p + 1)) (t : ℝ) :
    MeasurePreserving (rotAt j a t) (sphPi p ι) (sphPi p ι) := by
  have h := measurePreserving_pi (fun _ : ι => sph p) (fun _ : ι => sph p)
    (f := fun i => if i = j then (rot a t : E p → E p) else id) (fun i => by
      by_cases h : i = j
      · simpa [h] using measurePreserving_sph (rot a t)
      · simpa [h] using MeasurePreserving.id _)
  have h' : MeasurePreserving _ (sphPi p ι) (sphPi p ι) := h
  convert h' using 1
  ext s i : 2
  by_cases h : i = j
  · subst h; simp [rotAt]
  · simp [rotAt, h]

/-- On the spheres `ℒ_{j,α} f` is a partial derivative of the extension of `f`. -/
theorem Lk_eq_fderiv {f : Conf p ι → ℝ} (hf : SphC 1 f) {s : Conf p ι} (hs : OnSph s) (j : ι) (a : Fin (p + 1)) :
    Lk j a f s = fderiv ℝ (rad f) s (Pi.single j (kill a (s j))) := by
  have hd : DifferentiableAt ℝ (rad f) s := (hf s hs).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ (rad f) (Function.update s j (s j)) := by simpa using hd
  have h1 := hd'.hasFDerivAt.comp (s j) (hasFDerivAt_update s (s j))
  have h2 : HasFDerivAt (fun x => rad f (Function.update s j x)) _ (s j) := h1
  rw [Lk, sGrad, real_inner_comm, inner_gradient_left, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Function.update_eq_self]
  congr 1
  ext1 i
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem hasDerivAt_rotAt {f : Conf p ι → ℝ} (hf : SphC 1 f) {s : Conf p ι} (hs : OnSph s) (j : ι)
    (a : Fin (p + 1)) (t : ℝ) : HasDerivAt (fun u => f (rotAt j a u s)) (Lk j a f (rotAt j a t s)) t := by
  have hon := onSph_rotAt hs j a t
  have hd : DifferentiableAt ℝ (rad f) (rotAt j a t s) := (hf _ hon).differentiableAt (by simp)
  have hc : HasDerivAt (fun u => rotAt j a u s) (Pi.single j (kill a (rotFun a t (s j)))) t := by
    rw [hasDerivAt_pi]
    intro i
    by_cases h : i = j
    · subst h; simpa [rotAt] using hasDerivAt_rotFun a t (s i)
    · simpa [rotAt, h] using hasDerivAt_const t (s i)
  have h := hd.hasFDerivAt.comp_hasDerivAt t hc
  rw [Lk_eq_fderiv hf hon]
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)).congr_deriv ?_
  · exact (rad_eq (onSph_rotAt hs j a u)).symm
  · simp [rotAt]

/-! ## Compactness -/

theorem isCompact_onSph : IsCompact {s : Conf p ι | OnSph s} := by
  have : {s : Conf p ι | OnSph s} = Set.pi Set.univ fun _ => Metric.sphere (0 : E p) 1 := by
    ext s; simp [OnSph, Set.mem_pi]
  rw [this]; exact isCompact_univ_pi fun _ => isCompact_sphere _ _

instance : IsFiniteMeasure (sphPi p ι) := by unfold sphPi; infer_instance

theorem ae_onSph : ∀ᵐ s ∂(sphPi p ι), OnSph s := by
  rw [sphPi]
  exact ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun _ : ι => sph p) i).ae ae_norm_sph

theorem restrict_onSph : (sphPi p ι).restrict {s | OnSph s} = sphPi p ι :=
  Measure.restrict_eq_self_of_ae_mem ae_onSph

theorem continuousOn_of_sphC {f : Conf p ι → ℝ} (hf : SphC 1 f) : ContinuousOn f {s | OnSph s} := by
  have h : ContinuousOn (rad f) {s | OnSph s} := fun s hs => (hf s hs).continuousAt.continuousWithinAt
  exact h.congr fun s hs => (rad_eq hs).symm

theorem continuous_kill (a : Fin (p + 1)) : Continuous (kill a : E p → E p) := by
  unfold kill; fun_prop

theorem continuousOn_Lk {f : Conf p ι → ℝ} (hf : SphC 1 f) (j : ι) (a : Fin (p + 1)) :
    ContinuousOn (Lk j a f) {s | OnSph s} := by
  have h : ContinuousOn (fun s : Conf p ι => fderiv ℝ (rad f) s (Pi.single j (kill a (s j)))) {s | OnSph s} := by
    intro s hs
    have h1 : ContinuousAt (fderiv ℝ (rad f)) s :=
      ((hf s hs).fderiv_right (m := 0) (by simp)).continuousAt
    have h2 : Continuous fun s : Conf p ι => (Pi.single j (kill a (s j)) : Conf p ι) :=
      (continuous_single j).comp ((continuous_kill a).comp (continuous_apply j))
    exact (h1.clm_apply h2.continuousAt).continuousWithinAt
  exact h.congr fun s hs => Lk_eq_fderiv hf hs j a

theorem integrable_of_continuousOn {G : Type} [NormedAddCommGroup G] {f : Conf p ι → G}
    (hf : ContinuousOn f {s | OnSph s}) : Integrable f (sphPi p ι) := by
  have h := hf.integrableOn_compact (μ := sphPi p ι) isCompact_onSph
  rwa [IntegrableOn, restrict_onSph] at h

/-- **Integration by parts.** The Killing derivative of a `C¹` function on a product of spheres has integral zero. -/
theorem integral_Lk {f : Conf p ι → ℝ} (hf : SphC 1 f) (j : ι) (a : Fin (p + 1)) :
    ∫ s, Lk j a f s ∂(sphPi p ι) = 0 := by
  obtain ⟨C, hC⟩ := isCompact_onSph.exists_bound_of_continuousOn (continuousOn_Lk hf j a)
  have hfi := integrable_of_continuousOn (continuousOn_of_sphC hf)
  have hLi := integrable_of_continuousOn (continuousOn_Lk hf j a)
  have hrot (t : ℝ) := measurePreserving_rotAt (ι := ι) j a t
  have hconst : ∀ t, ∫ s, f (rotAt j a t s) ∂(sphPi p ι) = ∫ s, f s ∂(sphPi p ι) := by
    intro t
    have h := integral_map (μ := sphPi p ι) (hrot t).measurable.aemeasurable (f := f)
      (by rw [(hrot t).map_eq]; exact hfi.aestronglyMeasurable)
    rw [(hrot t).map_eq] at h; exact h.symm
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := sphPi p ι) (x₀ := (0 : ℝ))
    (F := fun t s => f (rotAt j a t s)) (F' := fun t s => Lk j a f (rotAt j a t s)) (bound := fun _ => C)
    (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun t => ((hrot t).integrable_comp_of_integrable hfi).aestronglyMeasurable)
    ((hrot 0).integrable_comp_of_integrable hfi)
    ((hrot 0).integrable_comp_of_integrable hLi).aestronglyMeasurable
    (by filter_upwards [ae_onSph] with s hs t _ using hC _ (onSph_rotAt hs j a t))
    (integrable_const C)
    (by filter_upwards [ae_onSph] with s hs t _ using hasDerivAt_rotAt hf hs j a t)
  have h0 := hder.2.unique (by simpa only [hconst] using hasDerivAt_const (0 : ℝ) (∫ s, f s ∂(sphPi p ι)))
  simpa only [rotAt_zero] using h0

end NoneqMW
