-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Defs
public import Mathlib.Data.Pi.Interval
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Riemann sums over wavevectors and passage to the thermodynamic limit

A Riemann sum over the wavevectors `2π z / L` equals the integral of a step function that is constant on the cells
of side `2π / L`. Dominated convergence on a bounded box then gives the limit `L → ∞`. The terms that may be kept or
dropped lie on the sphere `|k| = Λ` and at `k = 0`; both sets are null sets.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Pointwise

noncomputable section

namespace NoneqMW

namespace Riem

/-! ## Balls in the space of wavevectors -/

lemma continuous_sq {d : ℕ} : Continuous (sq : (Fin d → ℝ) → ℝ) := by unfold sq; fun_prop

lemma sq_nonneg {d : ℕ} (k : Fin d → ℝ) : 0 ≤ sq k := Finset.sum_nonneg fun _ _ => _root_.sq_nonneg _

lemma sq_smul {d : ℕ} (a : ℝ) (k : Fin d → ℝ) : sq (a • k) = a ^ 2 * sq k := by
  simp only [sq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma isClosed_ball (d : ℕ) (r : ℝ) : IsClosed {k : Fin d → ℝ | sq k ≤ r} :=
  isClosed_le continuous_sq continuous_const

lemma coord_sq_le {d : ℕ} (k : Fin d → ℝ) (c : Fin d) : k c ^ 2 ≤ sq k :=
  Finset.single_le_sum (f := fun c => k c ^ 2) (fun i _ => _root_.sq_nonneg (k i)) (Finset.mem_univ c)

lemma abs_coord_le {d : ℕ} {k : Fin d → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hk : sq k ≤ Λ ^ 2) (c : Fin d) : |k c| ≤ Λ :=
  abs_le_of_sq_le_sq ((coord_sq_le k c).trans hk) hΛ

lemma isCompact_ball (d : ℕ) (Λ : ℝ) : IsCompact {k : Fin d → ℝ | sq k ≤ Λ ^ 2} := by
  refine (isCompact_Icc (a := fun _ : Fin d => -|Λ|) (b := fun _ => |Λ|)).of_isClosed_subset (isClosed_ball d _) ?_
  intro k hk
  have hk' : sq k ≤ |Λ| ^ 2 := by rw [sq_abs]; exact hk
  exact ⟨fun c => (abs_le.1 (abs_coord_le (abs_nonneg _) hk' c)).1,
    fun c => (abs_le.1 (abs_coord_le (abs_nonneg _) hk' c)).2⟩

/-- The sphere `|k|² = r²` is a null set. -/
lemma volume_sphere {d : ℕ} (hd : 0 < d) (r : ℝ) : volume {k : Fin d → ℝ | sq k = r ^ 2} = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' Metric.sphere 0 |r| =
      {k : Fin d → ℝ | sq k = r ^ 2} := by
    ext k
    simp only [Set.mem_preimage, mem_sphere_zero_iff_norm, Set.mem_ofPred_eq, EuclideanSpace.norm_eq, sq,
      Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_eq_iff_mul_self_eq (Finset.sum_nonneg fun _ _ => _root_.sq_nonneg _) (abs_nonneg _),
      abs_mul_abs_self, ← pow_two, eq_comm]
  rw [← h1, (PiLp.volume_preserving_toLp (Fin d)).measure_preimage Metric.isClosed_sphere.nullMeasurableSet]
  exact Measure.addHaar_sphere _ _ _

/-! ## Step functions -/

/-- The integer vector below `x`. -/
def flo {d : ℕ} (x : Fin d → ℝ) : Fin d → ℤ := fun c => ⌊x c⌋

lemma measurable_flo {d : ℕ} : Measurable (flo : (Fin d → ℝ) → Fin d → ℤ) :=
  measurable_pi_iff.2 fun c => Int.measurable_floor.comp (measurable_pi_apply c)

lemma volume_flo_preimage {d : ℕ} (z : Fin d → ℤ) : volume (flo ⁻¹' {z}) = 1 := by
  have h : flo ⁻¹' {z} = Set.pi Set.univ fun c : Fin d => Set.Ico (z c : ℝ) (z c + 1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, flo, funext_iff, Int.floor_eq_iff, Set.mem_pi, Set.mem_univ,
      true_implies, Set.mem_Ico]
  rw [h, volume_pi_pi]
  simp

lemma map_flo (d : ℕ) : (volume : Measure (Fin d → ℝ)).map flo = Measure.count := by
  refine Measure.ext_of_singleton fun z => ?_
  rw [Measure.map_apply measurable_flo (measurableSet_singleton z), volume_flo_preimage, Measure.count_singleton]

/-- The integral of a step function on unit cells is the sum of its values. -/
lemma integral_flo {d : ℕ} (φ : (Fin d → ℤ) → ℝ) (hφ : (Function.support φ).Finite) :
    ∫ x : Fin d → ℝ, φ (flo x) = ∑' z, φ z := by
  have hi : Integrable φ (Measure.count : Measure (Fin d → ℤ)) := by
    rw [integrable_count_iff]
    exact summable_of_hasFiniteSupport (Set.Finite.subset hφ fun z hz h0 => hz (by simp [h0]))
  rw [← integral_map (φ := flo) measurable_flo.aemeasurable (Measurable.of_discrete).aestronglyMeasurable, map_flo,
    integral_countable hi]
  simp [measureReal_def]

/-- A Riemann sum as the integral of a step function on cells of side `2π / L`. -/
lemma sum_eq_integral {d : ℕ} {L : ℝ} (hL : 0 < L) (φ : (Fin d → ℤ) → ℝ) (hφ : (Function.support φ).Finite) :
    1 / L ^ d * ∑' z, φ z = 1 / (2 * Real.pi) ^ d * ∫ k : Fin d → ℝ, φ (flo ((L / (2 * Real.pi)) • k)) := by
  have hpi := Real.pi_pos
  rw [Measure.integral_comp_smul volume (fun x => φ (flo x)), integral_flo φ hφ, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, abs_of_pos (by positivity), smul_eq_mul, div_pow, inv_div]
  field_simp

/-- The grid point `(2π/L) ⌊L k / 2π⌋` of the cell of `k`. -/
def gridPt {d : ℕ} (L : ℝ) (k : Fin d → ℝ) : Fin d → ℝ := mode L (flo ((L / (2 * Real.pi)) • k))

lemma gridPt_near {d : ℕ} {L : ℝ} (hL : 0 < L) (k : Fin d → ℝ) (c : Fin d) :
    |gridPt L k c - k c| ≤ 2 * Real.pi / L := by
  have hpi := Real.pi_pos
  have ha : 0 < 2 * Real.pi / L := by positivity
  have h1 := Int.floor_le (L / (2 * Real.pi) * k c)
  have h2 := Int.lt_floor_add_one (L / (2 * Real.pi) * k c)
  have h3 : gridPt L k c = 2 * Real.pi / L * ⌊L / (2 * Real.pi) * k c⌋ := by
    simp only [gridPt, mode, flo, Pi.smul_apply, smul_eq_mul]; ring
  have h4 : k c = 2 * Real.pi / L * (L / (2 * Real.pi) * k c) := by field_simp
  have h5 : gridPt L k c - k c = 2 * Real.pi / L * (⌊L / (2 * Real.pi) * k c⌋ - L / (2 * Real.pi) * k c) := by
    rw [mul_sub, ← h4, h3]
  rw [h5, abs_mul, abs_of_pos ha]
  refine mul_le_of_le_one_right ha.le (abs_le.2 ⟨?_, ?_⟩) <;> linarith

lemma tendsto_gridPt {d : ℕ} (k : Fin d → ℝ) : Tendsto (fun L : ℝ => gridPt L k) atTop (𝓝 k) := by
  refine tendsto_pi_nhds.2 fun c => ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun L : ℝ => 2 * Real.pi / L) atTop (𝓝 0))
  filter_upwards [eventually_gt_atTop 0] with L hL using gridPt_near hL k c

/-- Only finitely many wavevectors of a box lie in a ball. -/
lemma finite_modes {d : ℕ} {L Λ : ℝ} (hL : 0 < L) (hΛ : 0 ≤ Λ) :
    {z : Fin d → ℤ | sq (mode L z) ≤ Λ ^ 2}.Finite := by
  have hpi := Real.pi_pos
  refine (Set.finite_Icc (fun _ : Fin d => -⌈L * Λ / (2 * Real.pi)⌉) (fun _ => ⌈L * Λ / (2 * Real.pi)⌉)).subset ?_
  intro z hz
  have h : ∀ c, |(z c : ℝ)| ≤ ⌈L * Λ / (2 * Real.pi)⌉ := fun c => by
    refine le_trans ?_ (Int.le_ceil _)
    have h1 := abs_coord_le hΛ hz c
    have h2 : mode L z c = 2 * Real.pi / L * z c := by simp only [mode]; ring
    rw [h2, abs_mul, abs_of_pos (by positivity)] at h1
    rw [le_div_iff₀ (by positivity)]
    calc |(z c : ℝ)| * (2 * Real.pi) = L * (2 * Real.pi / L * |(z c : ℝ)|) := by field_simp
      _ ≤ L * Λ := by gcongr
  exact ⟨fun c => by have := (abs_le.1 (h c)).1; exact_mod_cast this,
    fun c => by have := (abs_le.1 (h c)).2; exact_mod_cast this⟩

/-! ## The common Riemann sum -/

/-- Riemann sums over any family of wavevectors that contains the open ball without `k = 0` and lies in the closed
ball. -/
theorem tendsto_core {d : ℕ} (hd : 0 < d) {Λ : ℝ} (hΛ : 0 < Λ) (G : (Fin d → ℝ) → ℝ) (hG : Continuous G)
    (P : ℝ → (Fin d → ℤ) → Prop) [∀ L, DecidablePred (P L)]
    (h1 : ∀ L z, 0 < L → P L z → sq (mode L z) ≤ Λ ^ 2)
    (h2 : ∀ L z, 0 < L → 0 < sq (mode L z) → sq (mode L z) < Λ ^ 2 → P L z) :
    Tendsto (fun L : ℝ => 1 / L ^ d * ∑' z : Fin d → ℤ, if P L z then G (mode L z) else 0) atTop
      (𝓝 (1 / (2 * Real.pi) ^ d * ∫ k in {k : Fin d → ℝ | sq k ≤ Λ ^ 2}, G k)) := by
  have hpi := Real.pi_pos
  have hmeas : MeasurableSet {k : Fin d → ℝ | sq k ≤ Λ ^ 2} := (isClosed_ball d _).measurableSet
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := fun _ : Fin d => -Λ) (b := fun _ => Λ)).exists_bound_of_continuousOn
    hG.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (fun _ => 0) ⟨fun _ => by simpa using hΛ.le, fun _ => hΛ.le⟩)
  have hev : ∀ᶠ L : ℝ in atTop, 1 / (2 * Real.pi) ^ d * ∫ k : Fin d → ℝ,
        (if P L (flo ((L / (2 * Real.pi)) • k)) then G (gridPt L k) else 0) =
      1 / L ^ d * ∑' z : Fin d → ℤ, if P L z then G (mode L z) else 0 := by
    filter_upwards [eventually_gt_atTop 0] with L hL
    refine (sum_eq_integral hL (fun z => if P L z then G (mode L z) else 0) ?_).symm
    refine (finite_modes hL hΛ.le).subset fun z hz => ?_
    by_contra hcon
    exact hz (ite_eq_right fun hP => hcon (h1 L z hL hP))
  refine Tendsto.congr' hev (Tendsto.const_mul _ ?_)
  rw [← integral_indicator hmeas]
  refine tendsto_integral_filter_of_dominated_convergence
    ((Set.Icc (fun _ : Fin d => -(Λ + 1)) (fun _ => Λ + 1)).indicator fun _ => M) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun L => Measurable.aestronglyMeasurable ?_
    exact (Measurable.of_discrete (f := fun z => if P L z then G (mode L z) else 0)).comp
      (measurable_flo.comp (measurable_const_smul (L / (2 * Real.pi))))
  · filter_upwards [eventually_ge_atTop (2 * Real.pi)] with L hL
    have hL0 : 0 < L := by linarith
    refine Eventually.of_forall fun k => ?_
    by_cases hP : P L (flo ((L / (2 * Real.pi)) • k))
    · have h3 : ∀ c, |gridPt L k c| ≤ Λ := fun c => abs_coord_le hΛ.le (h1 L _ hL0 hP) c
      have h4 : ∀ c, |k c| ≤ Λ + 1 := fun c => by
        have h5 := gridPt_near hL0 k c
        have h6 : 2 * Real.pi / L ≤ 1 := (div_le_one hL0).2 hL
        have h7 := abs_sub_abs_le_abs_sub (k c) (gridPt L k c)
        rw [abs_sub_comm] at h7
        linarith [h3 c]
      have h8 : k ∈ Set.Icc (fun _ : Fin d => -(Λ + 1)) (fun _ => Λ + 1) :=
        ⟨fun c => (abs_le.1 (h4 c)).1, fun c => (abs_le.1 (h4 c)).2⟩
      rw [ite_eq_left hP, Set.indicator_of_mem h8]
      exact hM _ ⟨fun c => (abs_le.1 (h3 c)).1, fun c => (abs_le.1 (h3 c)).2⟩
    · rw [ite_eq_right hP, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hM0) _
  · exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  · have hz : ∀ᵐ k : Fin d → ℝ, sq k ≠ 0 ^ 2 := measure_eq_zero_iff_ae_notMem.1 (volume_sphere hd 0)
    have hs : ∀ᵐ k : Fin d → ℝ, sq k ≠ Λ ^ 2 := measure_eq_zero_iff_ae_notMem.1 (volume_sphere hd Λ)
    filter_upwards [hz, hs] with k hkz hks
    have hkpos : 0 < sq k := lt_of_le_of_ne (sq_nonneg k) (by simpa using hkz.symm)
    have hg := tendsto_gridPt k
    have hsq : Tendsto (fun L : ℝ => sq (gridPt L k)) atTop (𝓝 (sq k)) := (continuous_sq.tendsto k).comp hg
    rcases lt_or_gt_of_ne hks with hlt | hgt
    · rw [Set.indicator_of_mem (show k ∈ {k : Fin d → ℝ | sq k ≤ Λ ^ 2} from hlt.le)]
      refine Tendsto.congr' ?_ ((hG.tendsto k).comp hg)
      filter_upwards [eventually_gt_atTop 0, hsq.eventually (lt_mem_nhds hkpos), hsq.eventually (gt_mem_nhds hlt)]
        with L hL h5 h6
      exact (ite_eq_left (h2 L _ hL h5 h6)).symm
    · rw [Set.indicator_of_notMem (show k ∉ {k : Fin d → ℝ | sq k ≤ Λ ^ 2} from not_le.2 hgt)]
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [eventually_gt_atTop 0, hsq.eventually (lt_mem_nhds hgt)] with L hL h5
      exact (ite_eq_right fun hP => (h1 L _ hL hP).not_gt h5).symm

/-- The sum over the Brillouin zone as a sum over the integer vectors in `(-L/2, L/2]ᵈ`. -/
lemma lattice_sum_eq {d : ℕ} (L : ℕ) [NeZero L] (Λ : ℝ) (G : (Fin d → ℝ) → ℝ) :
    ∑ z : Fin d → ZMod L with 0 < sq (kBZ L z) ∧ sq (kBZ L z) ≤ Λ ^ 2, G (kBZ L z) =
      ∑' z : Fin d → ℤ, if (∀ c, -(L : ℝ) < z c * 2 ∧ (z c * 2 : ℝ) ≤ L) ∧
        0 < sq (mode (L : ℝ) z) ∧ sq (mode (L : ℝ) z) ≤ Λ ^ 2 then G (mode (L : ℝ) z) else 0 := by
  have hinj : Function.Injective fun (z : Fin d → ZMod L) (c : Fin d) => (z c).valMinAbs := fun z z' h =>
    funext fun c => ZMod.injective_valMinAbs (congrFun h c)
  have hrange : ∀ z : Fin d → ZMod L, ∀ c,
      -(L : ℝ) < ((z c).valMinAbs : ℝ) * 2 ∧ (((z c).valMinAbs : ℝ) * 2 : ℝ) ≤ L := fun z c => by
    have h := ZMod.valMinAbs_mem_Ioc (z c)
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  rw [← hinj.tsum_eq, tsum_fintype, Finset.sum_filter]
  · refine Finset.sum_congr rfl fun z _ => ?_
    have hk : mode (L : ℝ) (fun c => (z c).valMinAbs) = kBZ L z := rfl
    simp only [hk]
    by_cases h : 0 < sq (kBZ L z) ∧ sq (kBZ L z) ≤ Λ ^ 2
    · rw [ite_eq_left h, ite_eq_left ⟨hrange z, h⟩]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.2]
  · intro z hz
    have hP : ∀ c, -(L : ℝ) < z c * 2 ∧ (z c * 2 : ℝ) ≤ L := by
      by_contra hcon
      exact hz (ite_eq_right fun h' => hcon h'.1)
    refine ⟨fun c => (z c : ZMod L), funext fun c => ?_⟩
    refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_, ?_⟩
    · have := (hP c).1; exact_mod_cast this
    · have := (hP c).2; exact_mod_cast this

/-! ## The water-filling function -/

lemma wf_nonneg {s : ℝ} (x : ℝ) : 0 ≤ wf x s := by
  unfold wf
  have h : x ≤ √(x ^ 2 + s ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [_root_.sq_nonneg s])
  exact mul_nonneg (by positivity) (sub_nonneg.2 h)

lemma wf_le {x s : ℝ} (hs : 0 < s) (hx : 0 ≤ x) : wf x s ≤ 2 / s ^ 2 * s := by
  unfold wf
  have h : √(x ^ 2 + s ^ 2) ≤ x + s := (Real.sqrt_le_left (by positivity)).2 (by nlinarith [mul_nonneg hx hs.le])
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma continuous_wf (s : ℝ) : Continuous fun x => wf x s := by unfold wf; fun_prop

/-! ## The infrared integral

Rescaling `k → k/2` shows that the integral `J(t)` satisfies `J(4t) + c ≤ J(t)` for `t ≤ 1`, where `c > 0` is a lower
bound for the integral over the shell `Λ/2 < |k| ≤ Λ`. Hence `J(4⁻ⁿ) ≥ n c`. -/

/-- The infrared integral with regulator `t`. -/
def irInt (d : ℕ) (C Λ t : ℝ) : ℝ := ∫ k in {k : Fin d → ℝ | sq k ≤ Λ ^ 2}, 1 / (C * sq k + t)

lemma ir_den_pos {d : ℕ} {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (k : Fin d → ℝ) : 0 < C * sq k + t := by
  have := mul_nonneg hC (sq_nonneg k); linarith

lemma ir_integrableOn {d : ℕ} {C Λ t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) :
    IntegrableOn (fun k : Fin d → ℝ => 1 / (C * sq k + t)) {k | sq k ≤ Λ ^ 2} := by
  refine ContinuousOn.integrableOn_compact (isCompact_ball d Λ) (Continuous.continuousOn ?_)
  exact continuous_const.div ((continuous_const.mul continuous_sq).add continuous_const)
    fun k => (ir_den_pos hC ht k).ne'

lemma ir_nonneg {d : ℕ} {C Λ t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) : 0 ≤ irInt d C Λ t :=
  integral_nonneg fun k => (one_div_pos.2 (ir_den_pos hC ht k)).le

lemma ir_anti {d : ℕ} {C Λ t t' : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (htt : t ≤ t') : irInt d C Λ t' ≤ irInt d C Λ t := by
  refine integral_mono (ir_integrableOn hC (ht.trans_le htt)) (ir_integrableOn hC ht) fun k => ?_
  exact one_div_le_one_div_of_le (ir_den_pos hC ht k) (by linarith)

/-- The integral over the ball of half the radius is at least the integral over the full ball at regulator `4 t`. -/
lemma ir_half {d : ℕ} (hd : d = 1 ∨ d = 2) {C Λ t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) :
    irInt d C Λ (4 * t) ≤ ∫ k in {k : Fin d → ℝ | sq k ≤ (Λ / 2) ^ 2}, 1 / (C * sq k + t) := by
  have h1 := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Fin d → ℝ))
    (fun k => 1 / (C * sq k + t)) {k | sq k ≤ Λ ^ 2} (R := (1 / 2 : ℝ)) (by norm_num)
  have h2 : (1 / 2 : ℝ) • {k : Fin d → ℝ | sq k ≤ Λ ^ 2} = {k | sq k ≤ (Λ / 2) ^ 2} := by
    ext k
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num)]
    simp only [Set.mem_ofPred_eq, sq_smul]
    constructor <;> intro h <;> nlinarith
  rw [h2] at h1
  have h3 : ∫ k in {k : Fin d → ℝ | sq k ≤ Λ ^ 2}, 1 / (C * sq ((1 / 2 : ℝ) • k) + t) = 4 * irInt d C Λ (4 * t) := by
    rw [irInt, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    have h4 := (ir_den_pos hC (by positivity : 0 < 4 * t) k).ne'
    have h5 := (ir_den_pos hC ht ((1 / 2 : ℝ) • k)).ne'
    simp only [sq_smul] at h5 ⊢
    field_simp
    ring
  rw [h3] at h1
  have h0 : 0 ≤ irInt d C Λ (4 * t) := ir_nonneg hC (by positivity)
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul] at h1
  rcases hd with rfl | rfl <;> norm_num at h1 ⊢ <;> linarith

/-- The volume of the shell `Λ/2 < |k| ≤ Λ` is positive. -/
lemma shell_pos {d : ℕ} (hd : 0 < d) {Λ : ℝ} (hΛ : 0 < Λ) :
    0 < volume.real ({k : Fin d → ℝ | sq k ≤ Λ ^ 2} \ {k | sq k ≤ (Λ / 2) ^ 2}) := by
  have hfin : volume ({k : Fin d → ℝ | sq k ≤ Λ ^ 2} \ {k | sq k ≤ (Λ / 2) ^ 2}) ≠ ⊤ :=
    ((measure_mono Set.sdiff_subset).trans_lt (isCompact_ball d Λ).measure_lt_top).ne
  refine ENNReal.toReal_pos (ne_of_gt ?_) hfin
  have ho : IsOpen {k : Fin d → ℝ | (Λ / 2) ^ 2 < sq k ∧ sq k < Λ ^ 2} :=
    (isOpen_lt continuous_const continuous_sq).inter (isOpen_lt continuous_sq continuous_const)
  have hne : {k : Fin d → ℝ | (Λ / 2) ^ 2 < sq k ∧ sq k < Λ ^ 2}.Nonempty := by
    refine ⟨Pi.single ⟨0, hd⟩ (3 * Λ / 4), ?_⟩
    have : sq (Pi.single ⟨0, hd⟩ (3 * Λ / 4) : Fin d → ℝ) = (3 * Λ / 4) ^ 2 := by
      rw [sq, Finset.sum_eq_single ⟨0, hd⟩]
      · simp
      · intro c _ hc; simp [Pi.single_eq_of_ne hc]
      · simp
    simp only [Set.mem_ofPred_eq, this]
    constructor <;> nlinarith [mul_pos hΛ hΛ]
  exact (ho.measure_pos volume hne).trans_le (measure_mono fun k hk => ⟨hk.2.le, not_le.2 hk.1⟩)

/-- One dyadic step of the infrared divergence. -/
lemma ir_step {d : ℕ} (hd : d = 1 ∨ d = 2) {C Λ : ℝ} (hC : 0 ≤ C) (hΛ : 0 < Λ) :
    ∃ c, 0 < c ∧ ∀ t, 0 < t → t ≤ 1 → irInt d C Λ (4 * t) + c ≤ irInt d C Λ t := by
  have hd0 : 0 < d := by omega
  have hden : 0 < C * Λ ^ 2 + 1 := by positivity
  refine ⟨1 / (C * Λ ^ 2 + 1) * volume.real ({k : Fin d → ℝ | sq k ≤ Λ ^ 2} \ {k | sq k ≤ (Λ / 2) ^ 2}),
    mul_pos (one_div_pos.2 hden) (shell_pos hd0 hΛ), fun t ht ht1 => ?_⟩
  have hsub : {k : Fin d → ℝ | sq k ≤ (Λ / 2) ^ 2} ⊆ {k | sq k ≤ Λ ^ 2} := fun k hk =>
    le_trans (show sq k ≤ (Λ / 2) ^ 2 from hk) (by nlinarith)
  have hint := ir_integrableOn (d := d) (Λ := Λ) hC ht
  have hm : MeasurableSet {k : Fin d → ℝ | sq k ≤ (Λ / 2) ^ 2} := (isClosed_ball d _).measurableSet
  have hmd := ((isClosed_ball d (Λ ^ 2)).measurableSet).diff hm
  have hsplit := setIntegral_sdiff hm hint hsub
  have hlow : 1 / (C * Λ ^ 2 + 1) * volume.real ({k : Fin d → ℝ | sq k ≤ Λ ^ 2} \ {k | sq k ≤ (Λ / 2) ^ 2}) ≤
      ∫ k in {k : Fin d → ℝ | sq k ≤ Λ ^ 2} \ {k | sq k ≤ (Λ / 2) ^ 2}, 1 / (C * sq k + t) := by
    refine setIntegral_ge_of_const_le_real hmd
      ((measure_mono Set.sdiff_subset).trans_lt (isCompact_ball d Λ).measure_lt_top).ne (fun k hk => ?_)
      (hint.mono_set Set.sdiff_subset)
    refine one_div_le_one_div_of_le (ir_den_pos hC ht k) ?_
    have := mul_le_mul_of_nonneg_left (show sq k ≤ Λ ^ 2 from hk.1) hC
    linarith
  have hhalf := ir_half hd (Λ := Λ) hC ht
  have hdef : irInt d C Λ t = ∫ k in {k : Fin d → ℝ | sq k ≤ Λ ^ 2}, 1 / (C * sq k + t) := rfl
  linarith

/-! ## The bound at fixed field -/

/-- At fixed field, `(ρ - φ(μ)) / b ≤ limsup_N s_N` with `μ = liminf_N u_N` and `ρ = lim_N r_N`. -/
lemma limit_passage_inner {u s r : ℕ → ℝ} {φ : ℝ → ℝ} {b ρ : ℝ} (hb : 0 < b) (hbd : ∀ i, |u i| ≤ 1)
    (hu0 : 0 < liminf u atTop) (hφ : AntitoneOn φ (Set.Ioc 0 1)) (hφc : ContinuousOn φ (Set.Ioc 0 1))
    (hineq : ∀ᶠ i in atTop, 0 < u i → r i ≤ φ (u i) + b * s i) (hr : Tendsto r atTop (𝓝 ρ)) :
    (((ρ - φ (liminf u atTop)) / b : ℝ) : EReal) ≤ limsup (fun i => (s i : EReal)) atTop := by
  set μ := liminf u atTop with hμ
  have hbdd : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of ⟨-1, fun i => (abs_le.1 (hbd i)).1⟩
  have hμ1 : μ ≤ 1 := liminf_le_of_frequently_le (Frequently.of_forall fun i => (abs_le.1 (hbd i)).2) hbdd
  have key : ∀ y ∈ Set.Ioo 0 μ, (((ρ - φ y) / b : ℝ) : EReal) ≤ limsup (fun i => (s i : EReal)) atTop := by
    intro y hy
    have h1 : ∀ᶠ i in atTop, y < u i := eventually_lt_of_lt_liminf hy.2 hbdd
    have h2 : ∀ᶠ i in atTop, (((r i - φ y) / b : ℝ) : EReal) ≤ (s i : EReal) := by
      filter_upwards [h1, hineq] with i hi hi'
      have h3 : φ (u i) ≤ φ y :=
        hφ ⟨hy.1, hy.2.le.trans hμ1⟩ ⟨hy.1.trans hi, (abs_le.1 (hbd i)).2⟩ hi.le
      have h4 := hi' (hy.1.trans hi)
      rw [EReal.coe_le_coe_iff, div_le_iff₀ hb]
      linarith
    have h5 : Tendsto (fun i => (((r i - φ y) / b : ℝ) : EReal)) atTop (𝓝 (((ρ - φ y) / b : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp ((hr.sub_const _).div_const _)
    rw [← h5.limsup_eq]
    exact limsup_le_limsup h2
  have hμmem : μ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu0, hμ1⟩
  have h6 : Tendsto φ (𝓝[<] μ) (𝓝 (φ μ)) := by
    refine (hφc μ hμmem).mono_left ?_
    rw [← nhdsWithin_Ioo_eq_nhdsLT hu0]
    exact nhdsWithin_mono _ fun y hy => ⟨hy.1, hy.2.le.trans hμ1⟩
  have h7 : Tendsto (fun y => (((ρ - φ y) / b : ℝ) : EReal)) (𝓝[<] μ) (𝓝 (((ρ - φ μ) / b : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp ((h6.const_sub _).div_const _)
  refine le_of_tendsto h7 ?_
  filter_upwards [Ioo_mem_nhdsLT hu0] with y hy using key y hy

end Riem

open Riem

/-- Riemann sums over all wavevectors of a box with real side `L → ∞`. -/
theorem tendsto_riemann_box {d : ℕ} (hd : 0 < d) {β : Type} {l : Filter β} (Ls : β → ℝ) (hLs : Tendsto Ls l atTop)
    {Λ : ℝ} (hΛ : 0 < Λ) (G : (Fin d → ℝ) → ℝ) (hG : Continuous G) :
    Tendsto (fun i => 1 / Ls i ^ d * ∑' z : Fin d → ℤ,
        if 0 < sq (mode (Ls i) z) ∧ sq (mode (Ls i) z) ≤ Λ ^ 2 then G (mode (Ls i) z) else 0) l
      (𝓝 (1 / (2 * Real.pi) ^ d * ∫ k in {k : Fin d → ℝ | sq k ≤ Λ ^ 2}, G k)) :=
  (tendsto_core hd hΛ G hG (fun L z => 0 < sq (mode L z) ∧ sq (mode L z) ≤ Λ ^ 2)
    (fun _ _ _ h => h.2) (fun _ _ _ h h' => ⟨h, h'.le⟩)).comp hLs

/-- Riemann sums over the Brillouin zone representatives of the lattice `(ℤ/Lℤ)ᵈ`. -/
theorem tendsto_riemann_lattice {d : ℕ} (hd : 0 < d) {β : Type} {l : Filter β} (Ls : β → ℕ) [∀ i, NeZero (Ls i)]
    (hLs : Tendsto Ls l atTop) {Λ : ℝ} (hΛ : 0 < Λ) (hΛ' : Λ ≤ Real.pi) (G : (Fin d → ℝ) → ℝ) (hG : Continuous G) :
    Tendsto (fun i => 1 / (Ls i : ℝ) ^ d * ∑ z : Fin d → ZMod (Ls i) with
        0 < sq (kBZ (Ls i) z) ∧ sq (kBZ (Ls i) z) ≤ Λ ^ 2, G (kBZ (Ls i) z)) l
      (𝓝 (1 / (2 * Real.pi) ^ d * ∫ k in {k : Fin d → ℝ | sq k ≤ Λ ^ 2}, G k)) := by
  have hpi := Real.pi_pos
  have hcore := tendsto_core hd hΛ G hG
    (fun L z => (∀ c, -L < (z c : ℝ) * 2 ∧ ((z c : ℝ) * 2 : ℝ) ≤ L) ∧ 0 < sq (mode L z) ∧ sq (mode L z) ≤ Λ ^ 2)
    (fun _ _ _ h => h.2.2) (fun L z hL h h' => ⟨fun c => ?_, h, h'.le⟩)
  · refine (hcore.comp (tendsto_natCast_atTop_atTop.comp hLs)).congr fun i => ?_
    simp only [Function.comp_apply]
    rw [lattice_sum_eq]
  · have h3 : mode L z c ^ 2 < Real.pi ^ 2 :=
      ((coord_sq_le (mode L z) c).trans_lt h').trans_le (pow_le_pow_left₀ hΛ.le hΛ' 2)
    have h4 := abs_lt.1 (abs_lt_of_sq_lt_sq h3 hpi.le)
    have h5 : mode L z c = Real.pi / L * (z c * 2) := by simp only [mode]; ring
    have h6 : Real.pi = Real.pi / L * L := by field_simp
    have h7 : 0 < Real.pi / L := by positivity
    rw [h5] at h4
    constructor
    · have : Real.pi / L * (-L) < Real.pi / L * (z c * 2) := by rw [mul_neg, ← h6]; exact h4.1
      exact lt_of_mul_lt_mul_left this h7.le
    · have : Real.pi / L * (z c * 2) < Real.pi / L * L := by rw [← h6]; exact h4.2
      exact (lt_of_mul_lt_mul_left this h7.le).le

/-- The integrals of the water-filling function depend continuously on the stiffness. -/
theorem tendsto_integral_wf {d : ℕ} {β : Type} {l : Filter β} [l.IsCountablyGenerated] {Λ s : ℝ} (hs : 0 < s)
    (x : β → (Fin d → ℝ) → ℝ) (x0 : (Fin d → ℝ) → ℝ) (hc : ∀ i, Continuous (x i))
    (h0 : ∀ i, ∀ k, sq k ≤ Λ ^ 2 → 0 ≤ x i k) (hx : ∀ k, sq k ≤ Λ ^ 2 → Tendsto (fun i => x i k) l (𝓝 (x0 k))) :
    Tendsto (fun i => ∫ k in {k : Fin d → ℝ | sq k ≤ Λ ^ 2}, wf (x i k) s) l
      (𝓝 (∫ k in {k : Fin d → ℝ | sq k ≤ Λ ^ 2}, wf (x0 k) s)) := by
  have hms : MeasurableSet {k : Fin d → ℝ | sq k ≤ Λ ^ 2} := (isClosed_ball d _).measurableSet
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 / s ^ 2 * s) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun i => ((continuous_wf s).comp (hc i)).aestronglyMeasurable
  · refine Eventually.of_forall fun i => (ae_restrict_iff' hms).2 (Eventually.of_forall fun k hk => ?_)
    rw [Real.norm_of_nonneg (wf_nonneg _)]
    exact wf_le hs (h0 i k hk)
  · exact integrableOn_const (isCompact_ball d Λ).measure_lt_top.ne
  · refine (ae_restrict_iff' hms).2 (Eventually.of_forall fun k hk => ?_)
    exact ((continuous_wf s).tendsto _).comp (hx k hk)

/-- The infrared integral diverges in one and two dimensions. -/
theorem tendsto_infrared {d : ℕ} (hd : d = 1 ∨ d = 2) {C Λ : ℝ} (hC : 0 ≤ C) (hΛ : 0 < Λ) :
    Tendsto (fun t : ℝ => ∫ k in {k : Fin d → ℝ | sq k ≤ Λ ^ 2}, 1 / (C * sq k + t)) (𝓝[>] 0) atTop := by
  obtain ⟨c, hc, hstep⟩ := ir_step hd hC hΛ
  have hpow : ∀ n : ℕ, n * c ≤ irInt d C Λ ((1 / 4) ^ n) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, pow_zero]
      exact ir_nonneg hC one_pos
    | succ n ih =>
      have h1 := hstep ((1 / 4) ^ (n + 1)) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      have h2 : 4 * (1 / 4 : ℝ) ^ (n + 1) = (1 / 4) ^ n := by rw [pow_succ]; ring
      rw [h2] at h1
      push_cast
      linarith
  refine tendsto_atTop.2 fun B => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (B / c)
  have hn' : B ≤ n * c := (div_le_iff₀ hc).1 hn
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (1 / 4) ^ n by positivity)] with t ht
  exact hn'.trans ((hpow n).trans (ir_anti hC ht.1 ht.2.le))

/-- Passage to the iterated limit in an inequality `R ≤ φ(m) + b σ`. -/
theorem limit_passage {mN sN R : ℕ → ℝ → ℝ} {Rh φ : ℝ → ℝ} {m b R0 : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hb : 0 < b)
    (hbd : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i, |mN i h| ≤ 1)
    (hlim : Tendsto (fun h => liminf (fun i => mN i h) atTop) (𝓝[>] 0) (𝓝 m))
    (hφ : AntitoneOn φ (Set.Ioc 0 1)) (hφc : ContinuousOn φ (Set.Ioc 0 1))
    (hineq : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ i in atTop, 0 < mN i h → R i h ≤ φ (mN i h) + b * sN i h)
    (hR : ∀ᶠ h in 𝓝[>] (0 : ℝ), Tendsto (fun i => R i h) atTop (𝓝 (Rh h)))
    (hRh : Tendsto Rh (𝓝[>] 0) (𝓝 R0)) :
    (((R0 - φ m) / b : ℝ) : EReal) ≤ sigLim sN := by
  have hφm : Tendsto φ (𝓝 m) (𝓝 (φ m)) := hφc.continuousAt (Ioc_mem_nhds hm0 hm1)
  have h1 : Tendsto (fun h => (((Rh h - φ (liminf (fun i => mN i h) atTop)) / b : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 (((R0 - φ m) / b : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp ((hRh.sub (hφm.comp hlim)).div_const _)
  rw [← h1.limsup_eq, sigLim]
  refine limsup_le_limsup ?_
  filter_upwards [hbd, hineq, hR, hlim.eventually (lt_mem_nhds hm0)] with h h2 h3 h4 h5
  exact limit_passage_inner hb h2 h5 hφ hφc h3 h4

end NoneqMW
