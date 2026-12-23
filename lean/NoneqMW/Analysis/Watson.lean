-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Defs
public import NoneqMW.Analysis.Riemann
public import NoneqMW.Analysis.ClosedTwo
public import NoneqMW.Analysis.WatsonGreen
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The square lattice: dispersion of nearest-neighbour exchange on the full Brillouin zone
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace NoneqMW

/-- `g(u) = (2π)^{-2} ∫_{BZ} 2 (√(λ² + u²) - λ)/u² dk` -/
def gZ (u : ℝ) : ℝ := 1 / (2 * Real.pi) ^ 2 * ∫ k in zone, wf (lamSq k) u

/-- The optimized bound on the square lattice in units of `(n - 1) C_F`, as a function of
`α = 4 π C_F (1 - m²)/((n - 1) D m²)`. -/
def PhiZ (α : ℝ) : ℝ := ⨆ u : {u : ℝ // 0 < u}, u.1 ^ 2 * (gZ u.1 - α / (4 * Real.pi))

namespace Watson

/-! ## The dispersion on the zone -/

lemma continuous_lamSq : Continuous lamSq := by unfold lamSq; fun_prop

lemma sq_two (k : Fin 2 → ℝ) : sq k = k 0 ^ 2 + k 1 ^ 2 := by simp [sq, Fin.sum_univ_two]

lemma lamSq_nonneg (k : Fin 2 → ℝ) : 0 ≤ lamSq k := by
  unfold lamSq
  linarith [Real.cos_le_one (k 0), Real.cos_le_one (k 1)]

lemma lamSq_le_sq (k : Fin 2 → ℝ) : lamSq k ≤ sq k := by
  rw [sq_two]
  unfold lamSq
  linarith [Real.one_sub_sq_div_two_le_cos (x := k 0), Real.one_sub_sq_div_two_le_cos (x := k 1)]

lemma sq_le_lamSq {k : Fin 2 → ℝ} (hk : k ∈ zone) : 4 / Real.pi ^ 2 * sq k ≤ lamSq k := by
  have h : ∀ c, Real.cos (k c) ≤ 1 - 2 / Real.pi ^ 2 * k c ^ 2 := fun c =>
    Real.cos_le_one_sub_mul_cos_sq (abs_le.2 ⟨(hk c).1.le, (hk c).2⟩)
  rw [sq_two]
  unfold lamSq
  have h0 := h 0
  have h1 := h 1
  have h2 : 4 / Real.pi ^ 2 * (k 0 ^ 2 + k 1 ^ 2) =
      2 * (2 / Real.pi ^ 2 * k 0 ^ 2 + 2 / Real.pi ^ 2 * k 1 ^ 2) := by ring
  linarith

lemma sq_sub_lamSq_le {k : Fin 2 → ℝ} (hk : sq k ≤ 1) : sq k - lamSq k ≤ sq k ^ 2 := by
  have h : ∀ c, 1 - k c ^ 2 / 2 + k c ^ 4 * (5 / 96) ≥ Real.cos (k c) := fun c => by
    have h1 : |k c| ≤ 1 := Riem.abs_coord_le (Λ := 1) zero_le_one (by simpa using hk) c
    have h2 := (abs_le.1 (Real.cos_bound h1)).2
    have h3 : |k c| ^ 4 = k c ^ 4 := by rw [show 4 = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
    rw [h3] at h2
    linarith
  have h0 := h 0
  have h1 := h 1
  rw [sq_two]
  unfold lamSq
  nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), mul_nonneg (sq_nonneg (k 0)) (sq_nonneg (k 1)),
    sq_nonneg (k 0 ^ 2), sq_nonneg (k 1 ^ 2)]

lemma zone_eq_pi : zone = Set.pi Set.univ fun _ : Fin 2 => Set.Ioc (-Real.pi) Real.pi := by
  ext k; simp [zone, Set.mem_pi]

lemma measurableSet_zone : MeasurableSet zone := by
  rw [zone_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc

lemma zone_subset_Icc : zone ⊆ Set.Icc (fun _ : Fin 2 => -Real.pi) (fun _ => Real.pi) :=
  fun _ hk => ⟨fun c => (hk c).1.le, fun c => (hk c).2⟩

lemma volume_zone_lt_top : volume zone < ⊤ := (measure_mono zone_subset_Icc).trans_lt isCompact_Icc.measure_lt_top

lemma volume_real_zone : volume.real zone = (2 * Real.pi) ^ 2 := by
  have hpi := Real.pi_pos
  rw [zone_eq_pi, Measure.real, volume_pi_pi]
  simp only [Real.volume_Ioc, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  rw [ENNReal.toReal_ofReal (by linarith)]
  ring

lemma integrableOn_zone {f : (Fin 2 → ℝ) → ℝ} (hf : Continuous f) : IntegrableOn f zone :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set zone_subset_Icc

/-- The closed unit disk. -/
def disk : Set (Fin 2 → ℝ) := {k | sq k ≤ 1}

lemma measurableSet_disk : MeasurableSet disk := (Riem.isClosed_ball 2 1).measurableSet

lemma disk_subset_zone : disk ⊆ zone := fun k hk c => by
  have h1 : |k c| ≤ 1 := Riem.abs_coord_le (Λ := 1) zero_le_one (by simpa using (show sq k ≤ 1 from hk)) c
  have h2 := abs_le.1 h1
  constructor <;> linarith [Real.pi_gt_three]

/-- A disk of radius `Λ ≤ π` lies in the zone up to a null set. -/
lemma disk_ae_subset_zone {Λ : ℝ} (hΛ : 0 < Λ) (hΛ' : Λ ≤ Real.pi) :
    {k : Fin 2 → ℝ | sq k ≤ Λ ^ 2} ≤ᵐ[volume] zone := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Riem.volume_sphere (d := 2) two_pos Real.pi)] with k hk hkΛ
  have h1 : sq k < Real.pi ^ 2 :=
    lt_of_le_of_ne (le_trans (show sq k ≤ Λ ^ 2 from hkΛ) (by gcongr)) hk
  intro c
  have h2 := abs_lt.1 (abs_lt_of_sq_lt_sq ((Riem.coord_sq_le k c).trans_lt h1) Real.pi_pos.le)
  exact ⟨h2.1, h2.2.le⟩

/-- Integrals over the zone as iterated integrals. -/
lemma integral_zone {f : (Fin 2 → ℝ) → ℝ} (hf : Continuous f) :
    ∫ k in zone, f k = ∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi, f ![x, y] := by
  have hpi := Real.pi_pos
  have hle : -Real.pi ≤ Real.pi := by linarith
  have h1 := ((volume_preserving_finTwoArrow ℝ).symm).setIntegral_preimage_emb
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurableEmbedding f zone
  have h2 : (MeasurableEquiv.finTwoArrow (α := ℝ)).symm ⁻¹' zone =
      Set.Ioc (-Real.pi) Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi := by
    ext ⟨x, y⟩
    simp [zone, MeasurableEquiv.finTwoArrow, Fin.forall_fin_two]
  have h3 : ∀ z : ℝ × ℝ, (MeasurableEquiv.finTwoArrow (α := ℝ)).symm z = ![z.1, z.2] := fun _ => rfl
  rw [← h1, h2]
  simp only [h3]
  rw [Measure.volume_eq_prod, setIntegral_prod, intervalIntegral.integral_of_le hle]
  · simp only [intervalIntegral.integral_of_le hle]
  · rw [← Measure.volume_eq_prod]
    have hc : Continuous fun z : ℝ × ℝ => f ![z.1, z.2] := hf.comp (by fun_prop)
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

/-! ## The Green's function -/

lemma continuous_green {δ : ℝ} (hδ : 0 < δ) : Continuous fun k => 1 / (lamSq k + δ) :=
  continuous_const.div (continuous_lamSq.add_const δ) fun k => (add_pos_of_nonneg_of_pos (lamSq_nonneg k) hδ).ne'

lemma green_eq {δ : ℝ} (hδ : 0 < δ) : ∫ k in zone, 1 / (lamSq k + δ) = 2 * Real.pi * M (δ / 4) := by
  rw [integral_zone (continuous_green hδ), ← integral_outer hδ]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have h : 2 < 4 + δ - 2 * Real.cos x := by linarith [Real.cos_le_one x]
  rw [← integral_inv_sub_cos h]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [lamSq, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  ring

lemma green_bound {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    |1 / (2 * Real.pi) ^ 2 * (∫ k in zone, 1 / (lamSq k + δ)) - 1 / (4 * Real.pi) * Real.log (32 / δ)| ≤
      δ * -Real.log δ := by
  have hpi := Real.pi_gt_three
  have h1 := M_asymp hδ hδ1
  have h2 : 1 / (2 * Real.pi) ^ 2 * (2 * Real.pi * M (δ / 4)) - 1 / (4 * Real.pi) * Real.log (32 / δ) =
      1 / (2 * Real.pi) * (M (δ / 4) - Real.log (32 / δ) / 2) := by
    field_simp
    ring
  have h3 : 0 ≤ δ * -Real.log δ := by nlinarith [abs_nonneg (M (δ / 4) - Real.log (32 / δ) / 2)]
  rw [green_eq hδ, h2, abs_mul, abs_of_pos (by positivity)]
  calc 1 / (2 * Real.pi) * |M (δ / 4) - Real.log (32 / δ) / 2|
      ≤ 1 / (2 * Real.pi) * (4 * (δ * -Real.log δ)) := by gcongr
    _ = 2 / Real.pi * (δ * -Real.log δ) := by field_simp; ring
    _ ≤ 1 * (δ * -Real.log δ) := by
      gcongr
      rw [div_le_one (by linarith)]
      linarith
    _ = _ := one_mul _

lemma eventually_small : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ ≤ 1 / 4 := by
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with δ hδ using hδ

lemma green_rate' :
    (fun δ : ℝ => 1 / (2 * Real.pi) ^ 2 * (∫ k in zone, 1 / (lamSq k + δ)) - 1 / (4 * Real.pi) * Real.log (32 / δ))
      =O[𝓝[>] 0] fun δ => δ * Real.log δ := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_small] with δ hδ
  rw [Real.norm_eq_abs, one_mul, Real.norm_eq_abs]
  refine (green_bound hδ.1 hδ.2).trans ?_
  rw [mul_neg]
  exact neg_le_abs _

lemma green_limit' :
    Tendsto (fun δ : ℝ => 1 / (2 * Real.pi) ^ 2 * (∫ k in zone, 1 / (lamSq k + δ)) - 1 / (4 * Real.pi) * Real.log (32 / δ))
      (𝓝[>] 0) (𝓝 0) := by
  refine green_rate'.trans_tendsto ?_
  have h := Real.continuous_mul_log.tendsto 0
  simp only [Real.log_zero, mul_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-! ## The water-filling function against `1/(x + u)` and `1/x` -/

lemma sqrt_bounds {x u : ℝ} (hx : 0 ≤ x) (hu : 0 < u) :
    0 < √(x ^ 2 + u ^ 2) ∧ x ≤ √(x ^ 2 + u ^ 2) ∧ √(x ^ 2 + u ^ 2) ≤ x + u ∧ √(x ^ 2 + u ^ 2) ^ 2 = x ^ 2 + u ^ 2 :=
  ⟨Real.sqrt_pos.2 (by positivity), Real.le_sqrt_of_sq_le (by nlinarith),
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩, Real.sq_sqrt (by positivity)⟩

lemma wf_eq {x u : ℝ} (hx : 0 ≤ x) (hu : 0 < u) : wf x u = 2 / (√(x ^ 2 + u ^ 2) + x) := by
  obtain ⟨h1, _, _, h4⟩ := sqrt_bounds hx hu
  unfold wf
  generalize √(x ^ 2 + u ^ 2) = r at *
  field_simp
  linear_combination h4

lemma one_div_le_wf {x u : ℝ} (hx : 0 ≤ x) (hu : 0 < u) : 1 / (x + u) ≤ wf x u := by
  obtain ⟨h1, _, h3, _⟩ := sqrt_bounds hx hu
  rw [wf_eq hx hu, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma wf_le_one_div {x u : ℝ} (hx : 0 < x) (hu : 0 < u) : wf x u ≤ 1 / x := by
  obtain ⟨h1, h2, _, _⟩ := sqrt_bounds hx.le hu
  rw [wf_eq hx.le hu, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma wf_anti {x u v : ℝ} (hx : 0 ≤ x) (hu : 0 < u) (huv : u ≤ v) : wf x v ≤ wf x u := by
  have h1 := (sqrt_bounds hx hu).1
  rw [wf_eq hx hu, wf_eq hx (hu.trans_le huv)]
  gcongr

lemma hasDerivAt_wf {x u : ℝ} (hx : 0 ≤ x) (hu : 0 < u) :
    HasDerivAt (fun x => wf x u) (-(wf x u / √(x ^ 2 + u ^ 2))) x := by
  have h0 := (sqrt_bounds hx hu).1
  have h2 : HasDerivAt (fun x => √(x ^ 2 + u ^ 2)) ((2 * x) / (2 * √(x ^ 2 + u ^ 2))) x := by
    have := (((hasDerivAt_id x).pow 2).add_const (u ^ 2)).sqrt (by simp; positivity)
    simpa using this
  refine ((h2.sub (hasDerivAt_id x)).const_mul (2 / u ^ 2)).congr_deriv ?_
  unfold wf
  field_simp
  ring

/-- `wf x u - 1/(x + u)` decreases in `x`. -/
lemma wf_sub_lower {a b u : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hu : 0 < u) :
    1 / (a + u) - 1 / (b + u) ≤ wf a u - wf b u := by
  have hd : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (fun x => wf x u - 1 / (x + u))
      (-(wf x u / √(x ^ 2 + u ^ 2)) - -1 / (x + u) ^ 2) x := fun x hx => by
    have hx0 : x + u ≠ 0 := (add_pos_of_nonneg_of_pos hx hu).ne'
    have := (((hasDerivAt_id x).add_const u).inv hx0)
    simp only [one_div]
    exact (hasDerivAt_wf hx hu).sub this
  have hanti : AntitoneOn (fun x => wf x u - 1 / (x + u)) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx0 : 0 ≤ x := interior_subset hx
    rw [(hd x hx0).deriv]
    obtain ⟨h1, _, h3, _⟩ := sqrt_bounds hx0 hu
    have h5 : 1 / (x + u) * (1 / (x + u)) ≤ wf x u * (1 / √(x ^ 2 + u ^ 2)) :=
      mul_le_mul (one_div_le_wf hx0 hu) (one_div_le_one_div_of_le h1 h3) (by positivity) (ClosedTwo.wf_nonneg u)
    have h6 : -1 / (x + u) ^ 2 = -(1 / (x + u) * (1 / (x + u))) := by
      have : x + u ≠ 0 := by positivity
      field_simp
    have h7 : wf x u / √(x ^ 2 + u ^ 2) = wf x u * (1 / √(x ^ 2 + u ^ 2)) := by ring
    rw [h6, h7]
    linarith
  have := hanti (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (ha.trans hab)) hab
  simp only at this
  linarith

/-- `1/x - wf x u` decreases in `x`. -/
lemma wf_sub_upper {a b u : ℝ} (ha : 0 < a) (hab : a ≤ b) (hu : 0 < u) : wf a u - wf b u ≤ 1 / a - 1 / b := by
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun x => 1 / x - wf x u)
      (-(x ^ 2)⁻¹ - -(wf x u / √(x ^ 2 + u ^ 2))) x := fun x hx => by
    simp only [one_div]
    exact (hasDerivAt_inv (ne_of_gt hx)).sub (hasDerivAt_wf (le_of_lt hx) hu)
  have hanti : AntitoneOn (fun x => 1 / x - wf x u) (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx0 : 0 < x := interior_subset hx
    rw [(hd x hx0).deriv]
    obtain ⟨h1, h2, _, _⟩ := sqrt_bounds hx0.le hu
    have h5 : wf x u * (1 / √(x ^ 2 + u ^ 2)) ≤ 1 / x * (1 / x) :=
      mul_le_mul (wf_le_one_div hx0 hu) (one_div_le_one_div_of_le hx0 h2) (by positivity) (by positivity)
    have h6 : (x ^ 2)⁻¹ = 1 / x * (1 / x) := by field_simp
    have h7 : wf x u / √(x ^ 2 + u ^ 2) = wf x u * (1 / √(x ^ 2 + u ^ 2)) := by ring
    rw [h6, h7]
    linarith
  have := hanti (Set.mem_Ioi.2 ha) (Set.mem_Ioi.2 (ha.trans_le hab)) hab
  simp only at this
  linarith

end Watson

open Watson

namespace Watson

/-! ## Elementary bounds -/

lemma gZ_le {u : ℝ} (hu : 0 < u) : gZ u ≤ 2 / u := by
  have hpi := Real.pi_pos
  have h1 : ∫ k in zone, wf (lamSq k) u ≤ ∫ _ in zone, 2 / u :=
    setIntegral_mono_on (integrableOn_zone ((ClosedTwo.continuous_wf u).comp continuous_lamSq))
      (integrableOn_const volume_zone_lt_top.ne) measurableSet_zone
      fun k _ => ClosedTwo.wf_le (lamSq_nonneg k) hu
  rw [setIntegral_const, volume_real_zone, smul_eq_mul] at h1
  calc gZ u ≤ 1 / (2 * Real.pi) ^ 2 * ((2 * Real.pi) ^ 2 * (2 / u)) := by unfold gZ; gcongr
    _ = 2 / u := by field_simp

lemma gZ_anti {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : gZ v ≤ gZ u := by
  unfold gZ
  gcongr ?_ * ?_
  exact setIntegral_mono_on (integrableOn_zone ((ClosedTwo.continuous_wf v).comp continuous_lamSq))
    (integrableOn_zone ((ClosedTwo.continuous_wf u).comp continuous_lamSq)) measurableSet_zone
    fun k _ => wf_anti (lamSq_nonneg k) hu huv

end Watson

/-- The supremum is finite for `α > 0`. -/
theorem bddAbove_PhiZ {α : ℝ} (hα : 0 < α) :
    BddAbove (Set.range fun u : {u : ℝ // 0 < u} => u.1 ^ 2 * (gZ u.1 - α / (4 * Real.pi))) := by
  have hpi := Real.pi_pos
  set c := α / (4 * Real.pi) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨1 / c, ?_⟩
  rintro _ ⟨⟨u, hu⟩, rfl⟩
  have h1 := gZ_le hu
  have h2 : u ^ 2 * (gZ u - c) ≤ u ^ 2 * (2 / u - c) := by gcongr
  have h3 : u ^ 2 * (2 / u - c) = 2 * u - c * u ^ 2 := by field_simp
  have h4 : 1 / c - (2 * u - c * u ^ 2) = c * (u - 1 / c) ^ 2 := by field_simp; ring
  have h5 : 0 ≤ c * (u - 1 / c) ^ 2 := by positivity
  simp only
  linarith

/-- The asymptotics of the square-lattice Green's function: the limit of the difference. -/
theorem green_limit :
    Tendsto (fun δ : ℝ => 1 / (2 * Real.pi) ^ 2 * (∫ k in zone, 1 / (lamSq k + δ)) - 1 / (4 * Real.pi) * Real.log (32 / δ))
      (𝓝[>] 0) (𝓝 0) :=
  green_limit'

/-- The asymptotics of the square-lattice Green's function with the rate `O(δ ln δ)`. -/
theorem green_rate :
    (fun δ : ℝ => 1 / (2 * Real.pi) ^ 2 * (∫ k in zone, 1 / (lamSq k + δ)) - 1 / (4 * Real.pi) * Real.log (32 / δ))
      =O[𝓝[>] 0] fun δ => δ * Real.log δ :=
  green_rate'

namespace Watson

/-! ## The difference between the zone and the unit disk -/

lemma lamSq_pos {k : Fin 2 → ℝ} (hk : k ∈ zone) (h0 : 0 < sq k) : 0 < lamSq k :=
  lt_of_lt_of_le (by have := Real.pi_pos; positivity) (sq_le_lamSq hk)

lemma inv_diff_bounds {a b δ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hδ : 0 ≤ δ) :
    0 ≤ 1 / (a + δ) - 1 / (b + δ) ∧ 1 / (a + δ) - 1 / (b + δ) ≤ 1 / a - 1 / b := by
  have hb : 0 < b := ha.trans_le hab
  constructor
  · exact sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) (by linarith))
  · rw [div_sub_div _ _ (by positivity) (by positivity), div_sub_div _ _ ha.ne' hb.ne']
    have h1 : 1 * (b + δ) - (a + δ) * 1 = b - a := by ring
    have h2 : 1 * b - a * 1 = b - a := by ring
    rw [h1, h2]
    have h3 : 0 ≤ b - a := by linarith
    gcongr <;> linarith

/-- On the unit disk `1/λ - 1/|k|²` is bounded. -/
lemma inv_diff_disk {k : Fin 2 → ℝ} (hk : k ∈ disk) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ 1 / (lamSq k + δ) - 1 / (sq k + δ) ∧ 1 / (lamSq k + δ) - 1 / (sq k + δ) ≤ 3 := by
  rcases (Riem.sq_nonneg k).eq_or_lt with h0 | h0
  · have h1 : lamSq k = sq k := le_antisymm (lamSq_le_sq k) (by rw [← h0]; exact lamSq_nonneg k)
    rw [h1, sub_self]
    exact ⟨le_rfl, by norm_num⟩
  · have hz := disk_subset_zone hk
    have h1 := lamSq_pos hz h0
    obtain ⟨h2, h3⟩ := inv_diff_bounds h1 (lamSq_le_sq k) hδ
    refine ⟨h2, h3.trans ?_⟩
    have h4 := sq_sub_lamSq_le hk
    have h5 := sq_le_lamSq hz
    have h6 : Real.pi ^ 2 < 12 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have h7 : 1 / 3 ≤ 4 / Real.pi ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by have := Real.pi_pos; positivity)]
      linarith
    have h8 : 1 / 3 * sq k ≤ lamSq k := (mul_le_mul_of_nonneg_right h7 h0.le).trans h5
    rw [div_sub_div _ _ h1.ne' h0.ne', div_le_iff₀ (by positivity)]
    nlinarith

lemma inv_annulus {k : Fin 2 → ℝ} (hk : k ∈ zone \ disk) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 < lamSq k ∧ 0 ≤ 1 / (lamSq k + δ) ∧ 1 / (lamSq k + δ) ≤ 3 := by
  have h1 : 1 < sq k := not_le.1 hk.2
  have h5 := sq_le_lamSq hk.1
  have h6 : Real.pi ^ 2 < 12 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h7 : 1 / 3 ≤ 4 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by have := Real.pi_pos; positivity)]
    linarith
  have h8 : 1 / 3 ≤ lamSq k := by nlinarith
  have h9 : 0 < lamSq k := by linarith
  refine ⟨h9, by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma volume_disk_ne_top : volume disk ≠ ⊤ := ((measure_mono disk_subset_zone).trans_lt volume_zone_lt_top).ne

lemma volume_annulus_ne_top : volume (zone \ disk) ≠ ⊤ :=
  ((measure_mono Set.sdiff_subset).trans_lt volume_zone_lt_top).ne

lemma continuous_inv_sq {δ : ℝ} (hδ : 0 < δ) : Continuous fun k : Fin 2 → ℝ => 1 / (sq k + δ) :=
  continuous_const.div (Riem.continuous_sq.add_const δ) fun k =>
    (add_pos_of_nonneg_of_pos (Riem.sq_nonneg k) hδ).ne'

lemma measurable_lamSq : Measurable lamSq := continuous_lamSq.measurable

lemma measurable_sq : Measurable (sq : (Fin 2 → ℝ) → ℝ) := Riem.continuous_sq.measurable

lemma measurable_diff (δ : ℝ) : Measurable fun k : Fin 2 → ℝ => 1 / (lamSq k + δ) - 1 / (sq k + δ) :=
  (measurable_const.div (measurable_lamSq.add_const _)).sub (measurable_const.div (measurable_sq.add_const _))

/-- The integral of `1/(|k|² + δ)` over the unit disk. -/
lemma integral_disk_inv {δ : ℝ} (hδ : 0 < δ) :
    ∫ k in disk, 1 / (sq k + δ) = Real.pi * (Real.log (1 + δ) - Real.log δ) := by
  have h1 := ClosedTwo.integral_disk_two (fun x => 1 / (x + δ)) 1 zero_le_one
  rw [disk, h1]
  congr 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.log (x + δ)) (fun x hx => ?_) ?_]
  · simp
  · refine ContinuousOn.intervalIntegrable fun x hx => ContinuousAt.continuousWithinAt ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact continuousAt_const.div (by fun_prop) (by linarith [hx.1])
  · rw [Set.uIcc_of_le zero_le_one] at hx
    exact ((hasDerivAt_id x).add_const δ).log (by simp only [id]; linarith [hx.1])

/-- The regularized comparison of zone and disk. -/
lemma split_green {δ : ℝ} (hδ : 0 < δ) :
    (∫ k in disk, (1 / (lamSq k + δ) - 1 / (sq k + δ))) + ∫ k in zone \ disk, 1 / (lamSq k + δ) =
      (∫ k in zone, 1 / (lamSq k + δ)) - ∫ k in disk, 1 / (sq k + δ) := by
  have h1 := integrableOn_zone (continuous_green hδ)
  have h2 := integrableOn_zone (continuous_inv_sq hδ)
  rw [setIntegral_sdiff measurableSet_disk h1 disk_subset_zone,
    integral_sub (h1.mono_set disk_subset_zone) (h2.mono_set disk_subset_zone)]
  ring

/-- The constant of the square lattice: the limit of the regularized comparison. -/
lemma limit_const :
    (∫ k in disk, (1 / lamSq k - 1 / sq k)) + ∫ k in zone \ disk, 1 / lamSq k = Real.pi * Real.log 32 := by
  have hpi := Real.pi_pos
  have hz : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : ∀ a : ℝ, 0 < a → Tendsto (fun δ : ℝ => 1 / (a + δ)) (𝓝[>] 0) (𝓝 (1 / a)) := fun a ha => by
    have h := (hid.const_add a)
    rw [add_zero] at h
    exact tendsto_const_nhds.div h ha.ne'
  have h1 : Tendsto (fun δ : ℝ => ∫ k in disk, (1 / (lamSq k + δ) - 1 / (sq k + δ))) (𝓝[>] 0)
      (𝓝 (∫ k in disk, (1 / lamSq k - 1 / sq k))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 3) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun δ => (measurable_diff δ).aestronglyMeasurable
    · filter_upwards [hz] with δ hδ
      refine (ae_restrict_iff' measurableSet_disk).2 (Eventually.of_forall fun k hk => ?_)
      obtain ⟨h2, h3⟩ := inv_diff_disk hk hδ.le
      rwa [Real.norm_of_nonneg h2]
    · exact integrableOn_const volume_disk_ne_top
    · refine (ae_restrict_iff' measurableSet_disk).2 (Eventually.of_forall fun k hk => ?_)
      rcases (Riem.sq_nonneg k).eq_or_lt with h0 | h0
      · have h1 : lamSq k = sq k := le_antisymm (lamSq_le_sq k) (by rw [← h0]; exact lamSq_nonneg k)
        simp only [h1, sub_self]
        exact tendsto_const_nhds
      · exact (hlim _ (lamSq_pos (disk_subset_zone hk) h0)).sub (hlim _ h0)
  have h2 : Tendsto (fun δ : ℝ => ∫ k in zone \ disk, 1 / (lamSq k + δ)) (𝓝[>] 0)
      (𝓝 (∫ k in zone \ disk, 1 / lamSq k)) := by
    have hm : MeasurableSet (zone \ disk) := measurableSet_zone.diff measurableSet_disk
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 3) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun δ =>
        (measurable_const.div (measurable_lamSq.add_const _)).aestronglyMeasurable
    · filter_upwards [hz] with δ hδ
      refine (ae_restrict_iff' hm).2 (Eventually.of_forall fun k hk => ?_)
      obtain ⟨_, h2, h3⟩ := inv_annulus hk hδ.le
      rwa [Real.norm_of_nonneg h2]
    · exact integrableOn_const volume_annulus_ne_top
    · exact (ae_restrict_iff' hm).2 (Eventually.of_forall fun k hk => hlim _ (inv_annulus hk le_rfl).1)
  refine tendsto_nhds_unique (h1.add h2) ?_
  have h3 : Tendsto (fun δ : ℝ => (2 * Real.pi) ^ 2 * (1 / (2 * Real.pi) ^ 2 * (∫ k in zone, 1 / (lamSq k + δ)) -
      1 / (4 * Real.pi) * Real.log (32 / δ)) + Real.pi * (Real.log 32 - Real.log (1 + δ))) (𝓝[>] 0)
      (𝓝 ((2 * Real.pi) ^ 2 * 0 + Real.pi * (Real.log 32 - Real.log (1 + 0)))) := by
    refine (green_limit'.const_mul _).add (Tendsto.const_mul _ (tendsto_const_nhds.sub ?_))
    exact (hid.const_add 1).log (by norm_num)
  simp only [mul_zero, zero_add, add_zero, Real.log_one, sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [hz] with δ hδ
  rw [split_green hδ, integral_disk_inv hδ, Real.log_div (by norm_num) hδ.ne']
  field_simp
  ring

lemma continuous_wf_lamSq (u : ℝ) : Continuous fun k => wf (lamSq k) u :=
  (ClosedTwo.continuous_wf u).comp continuous_lamSq

lemma continuous_wf_sq (u : ℝ) : Continuous fun k : Fin 2 → ℝ => wf (sq k) u :=
  (ClosedTwo.continuous_wf u).comp Riem.continuous_sq

/-- The comparison of zone and disk for `wf` is at most its limit. -/
lemma wf_upper {u : ℝ} (hu : 0 < u) :
    ∫ k in zone, wf (lamSq k) u ≤ (∫ k in disk, wf (sq k) u) + Real.pi * Real.log 32 := by
  have h1 := integrableOn_zone (continuous_wf_lamSq u)
  have h2 := integrableOn_zone (continuous_wf_sq u)
  have hm : MeasurableSet (zone \ disk) := measurableSet_zone.diff measurableSet_disk
  have h3 := setIntegral_sdiff measurableSet_disk h1 disk_subset_zone
  have h4 := integral_sub (h1.mono_set disk_subset_zone) (h2.mono_set disk_subset_zone)
  have hz0 : ∀ k : Fin 2 → ℝ, 1 / lamSq k - 1 / sq k = 1 / (lamSq k + 0) - 1 / (sq k + 0) := fun k => by simp
  have h5 : ∫ k in disk, (wf (lamSq k) u - wf (sq k) u) ≤ ∫ k in disk, (1 / lamSq k - 1 / sq k) := by
    refine setIntegral_mono_on ((h1.mono_set disk_subset_zone).sub (h2.mono_set disk_subset_zone)) ?_ measurableSet_disk
      fun k hk => ?_
    · refine Measure.integrableOn_of_bounded (M := 3) volume_disk_ne_top ?_ ?_
      · simp only [hz0]
        exact (measurable_diff 0).aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_disk).2 (Eventually.of_forall fun k hk => ?_)
        obtain ⟨h2, h3⟩ := inv_diff_disk hk le_rfl
        rw [hz0, Real.norm_of_nonneg h2]
        exact h3
    · rcases (Riem.sq_nonneg k).eq_or_lt with h0 | h0
      · have h1 : lamSq k = sq k := le_antisymm (lamSq_le_sq k) (by rw [← h0]; exact lamSq_nonneg k)
        simp [h1]
      · exact wf_sub_upper (lamSq_pos (disk_subset_zone hk) h0) (lamSq_le_sq k) hu
  have h6 : ∫ k in zone \ disk, wf (lamSq k) u ≤ ∫ k in zone \ disk, 1 / lamSq k := by
    refine setIntegral_mono_on (h1.mono_set Set.sdiff_subset) ?_ hm fun k hk => ?_
    · refine Measure.integrableOn_of_bounded (M := 3) volume_annulus_ne_top
        (measurable_const.div measurable_lamSq).aestronglyMeasurable ?_
      refine (ae_restrict_iff' hm).2 (Eventually.of_forall fun k hk => ?_)
      have h := inv_annulus hk le_rfl
      rw [add_zero] at h
      rw [Real.norm_of_nonneg h.2.1]
      exact h.2.2
    · exact wf_le_one_div (inv_annulus hk le_rfl).1 hu
  have h7 := limit_const
  linarith

/-- The comparison of zone and disk for `wf` is at least the one for `1/(x + u)`. -/
lemma wf_lower {u : ℝ} (hu : 0 < u) :
    (∫ k in disk, wf (sq k) u) + ((∫ k in zone, 1 / (lamSq k + u)) - ∫ k in disk, 1 / (sq k + u)) ≤
      ∫ k in zone, wf (lamSq k) u := by
  have h1 := integrableOn_zone (continuous_wf_lamSq u)
  have h2 := (integrableOn_zone (continuous_wf_sq u)).mono_set disk_subset_zone
  have h3 := integrableOn_zone (continuous_green hu)
  have h4 := (integrableOn_zone (continuous_inv_sq hu)).mono_set disk_subset_zone
  have h5 : ∫ k in disk, (wf (sq k) u - 1 / (sq k + u)) ≤ ∫ k in disk, (wf (lamSq k) u - 1 / (lamSq k + u)) := by
    refine setIntegral_mono_on (h2.sub h4) ((h1.sub h3).mono_set disk_subset_zone) measurableSet_disk fun k _ => ?_
    have := wf_sub_lower (lamSq_nonneg k) (lamSq_le_sq k) hu
    linarith
  have h6 : ∫ k in disk, (wf (lamSq k) u - 1 / (lamSq k + u)) ≤ ∫ k in zone, (wf (lamSq k) u - 1 / (lamSq k + u)) := by
    refine setIntegral_mono_set (h1.sub h3) (Eventually.of_forall fun k => ?_) disk_subset_zone.eventuallySubset
    exact sub_nonneg.2 (one_div_le_wf (lamSq_nonneg k) hu)
  rw [integral_sub h2 h4] at h5
  rw [integral_sub h1 h3] at h6
  linarith

/-- The integral of `wf` over the unit disk up to `O(u²)`. -/
lemma wf_disk {u : ℝ} (hu : 0 < u) :
    Real.pi * (Real.log (2 / u) + 1 / 2 - u ^ 2) ≤ ∫ k in disk, wf (sq k) u ∧
      ∫ k in disk, wf (sq k) u ≤ Real.pi * (Real.log (2 / u) + 1 / 2 + u ^ 2) := by
  have hpi := Real.pi_pos
  rw [disk, ClosedTwo.integral_disk_two (fun x => wf x u) 1 zero_le_one, ClosedTwo.integral_wf hu]
  obtain ⟨h1, h2⟩ := arsinh_bounds hu
  have hsq : √((1 : ℝ) ^ 2 + u ^ 2) ^ 2 = 1 ^ 2 + u ^ 2 := Real.sq_sqrt (by positivity)
  have h3 : 1 ≤ √((1 : ℝ) ^ 2 + u ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
  have h4 : 1 * (√((1 : ℝ) ^ 2 + u ^ 2) - 1) / u ^ 2 = 1 / (√((1 : ℝ) ^ 2 + u ^ 2) + 1) := by
    generalize √((1 : ℝ) ^ 2 + u ^ 2) = r at *
    field_simp
    linear_combination hsq
  have h5 : √((1 : ℝ) ^ 2 + u ^ 2) ≤ 1 + u ^ 2 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (u ^ 2)]⟩
  have h6 : 1 / (√((1 : ℝ) ^ 2 + u ^ 2) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h7 : 1 / 2 - u ^ 2 ≤ 1 / (√((1 : ℝ) ^ 2 + u ^ 2) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    generalize √((1 : ℝ) ^ 2 + u ^ 2) = r at *
    nlinarith [sq_nonneg u, mul_nonneg (sq_nonneg u) (sub_nonneg.2 h3)]
  rw [h4]
  have h8 := sq_nonneg u
  constructor <;> exact mul_le_mul_of_nonneg_left (by linarith) hpi.le

lemma one_le_neg_log {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1 / 4) : 1 ≤ -Real.log u := by
  have h7 : Real.log u ≤ Real.log (1 / 4) := Real.log_le_log hu hu1
  rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow] at h7
  have := Real.log_two_gt_d9
  push_cast at h7
  linarith

/-- `4π g(u) = ln (64/u) + 1/2 + O(u ln u)` -/
lemma gZ_bound {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1 / 4) :
    |4 * Real.pi * gZ u - (Real.log (64 / u) + 1 / 2)| ≤ 15 * (u * -Real.log u) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_lt_d2
  obtain ⟨h1, h2⟩ := wf_disk hu
  have h3 := wf_upper hu
  have h4 := wf_lower hu
  have h5 := (abs_le.1 (green_bound hu hu1)).1
  rw [integral_disk_inv hu] at h4
  have hL := one_le_neg_log hu hu1
  have h6 : Real.log (64 / u) = Real.log (2 / u) + Real.log 32 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    congr 1
    ring
  have h7 : Real.log (32 / u) = Real.log 32 - Real.log u := Real.log_div (by norm_num) hu.ne'
  have h8 : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + u by linarith)]
  have h9 : 4 * Real.pi * gZ u = (∫ k in zone, wf (lamSq k) u) / Real.pi := by
    unfold gZ
    field_simp
    ring
  have hu2 : u ^ 2 ≤ u * -Real.log u := by nlinarith
  have hu3 : u ≤ u * -Real.log u := by nlinarith
  rw [h7] at h5
  rw [h9, h6]
  set J := ∫ k in zone, 1 / (lamSq k + u)
  set W := ∫ k in zone, wf (lamSq k) u
  set V := ∫ k in disk, wf (sq k) u
  have h10 : Real.pi * (Real.log 32 - Real.log u) - 4 * Real.pi ^ 2 * (u * -Real.log u) ≤ J := by
    have h11 : (2 * Real.pi) ^ 2 * (1 / (2 * Real.pi) ^ 2 * J - 1 / (4 * Real.pi) * (Real.log 32 - Real.log u)) =
        J - Real.pi * (Real.log 32 - Real.log u) := by field_simp; ring
    have h12 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ (2 * Real.pi) ^ 2 by positivity)
    rw [h11] at h12
    linarith
  generalize u * -Real.log u = X at *
  have hX : 0 ≤ X := le_trans hu.le hu3
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hpi]
    have h13 : Real.pi * Real.log (1 + u) ≤ Real.pi * X := by gcongr; linarith
    have h14 : Real.pi * u ^ 2 ≤ Real.pi * X := by gcongr
    have h15 : Real.pi * (4 * Real.pi * X) ≤ Real.pi * (13 * X) := by gcongr; linarith
    nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hpi]
    have h14 : Real.pi * u ^ 2 ≤ Real.pi * X := by gcongr
    have h15 : 0 ≤ Real.pi * X := by positivity
    nlinarith

/-! ## The optimum -/

lemma small_log {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1 / 1024) : 15 * (u * -Real.log u) ≤ 1 := by
  have hs : 0 < √u := Real.sqrt_pos.2 hu
  have h1 : √u ^ 2 = u := Real.sq_sqrt hu.le
  have h2 : √u ≤ 1 / 32 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have h3 := Real.log_le_sub_one_of_pos (inv_pos.2 hs)
  rw [Real.log_inv, Real.log_sqrt hu.le] at h3
  have h4 : u * -Real.log u ≤ u * (2 * (√u)⁻¹) := mul_le_mul_of_nonneg_left (by linarith) hu.le
  have h5 : u * (2 * (√u)⁻¹) = 2 * √u := by
    nth_rewrite 1 [← h1]
    field_simp
  linarith

/-- `y² (1/2 - ln y) ≤ 1/2` -/
lemma main_max {y : ℝ} (hy : 0 < y) : y ^ 2 * (1 / 2 - Real.log y) ≤ 1 / 2 := by
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 (pow_pos hy 2))
  rw [Real.log_inv, Real.log_pow] at h1
  push_cast at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg y)
  have h3 : y ^ 2 * ((y ^ 2)⁻¹ - 1) = 1 - y ^ 2 := by field_simp
  nlinarith

/-- The objective at `u = 64 e^{-α} y` for small `u`. -/
lemma objective_le {α y : ℝ} (hα : 1 ≤ α) (hy : 0 < y) (hu : 64 * Real.exp (-α) * y ≤ 1 / 1024) :
    y ^ 2 * (4 * Real.pi * gZ (64 * Real.exp (-α) * y) - α) ≤ 1 / 2 + 552960 * (α * Real.exp (-α)) := by
  have he := Real.exp_pos (-α)
  have hu0 : 0 < 64 * Real.exp (-α) * y := by positivity
  have h1 := (abs_le.1 (gZ_bound hu0 (by linarith))).2
  have h2 := small_log hu0 hu
  have hlog : Real.log (64 * Real.exp (-α) * y) = Real.log 64 - α + Real.log y := by
    rw [Real.log_mul (by positivity) hy.ne', Real.log_mul (by norm_num) he.ne', Real.log_exp]
    ring
  have h3 : Real.log (64 / (64 * Real.exp (-α) * y)) = α - Real.log y := by
    rw [Real.log_div (by norm_num) hu0.ne', hlog]
    ring
  rw [h3] at h1
  have hX : 0 ≤ α * Real.exp (-α) := by positivity
  have h64 : 0 ≤ Real.log 64 := Real.log_nonneg (by norm_num)
  rcases le_or_gt 8 y with h8 | h8
  · have h4 : 2 ≤ Real.log y := by
      have h5 : Real.log 8 ≤ Real.log y := Real.log_le_log (by norm_num) h8
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h5
      push_cast at h5
      linarith [Real.log_two_gt_d9]
    have h5 : 4 * Real.pi * gZ (64 * Real.exp (-α) * y) - α ≤ 0 := by linarith
    have h6 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) h5
    linarith
  · have h4 : 4 * Real.pi * gZ (64 * Real.exp (-α) * y) - α ≤
        1 / 2 - Real.log y + 15 * (64 * Real.exp (-α) * y * (α - Real.log 64 - Real.log y)) := by
      rw [hlog] at h1
      have : -(Real.log 64 - α + Real.log y) = α - Real.log 64 - Real.log y := by ring
      rw [this] at h1
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg y)
    have h6 := main_max hy
    have h7 : y * -Real.log y ≤ 1 := by
      have h8 := Real.log_le_sub_one_of_pos (inv_pos.2 hy)
      rw [Real.log_inv] at h8
      have h9 := mul_le_mul_of_nonneg_left h8 hy.le
      have h10 : y * (y⁻¹ - 1) = 1 - y := by field_simp
      linarith
    have hy2 : y ^ 2 ≤ 64 := by nlinarith
    have hy3 : y ^ 3 ≤ 512 := by nlinarith
    have h8 : y ^ 2 * (y * (α - Real.log 64 - Real.log y)) ≤ 576 * α := by
      have h9 : y ^ 3 * (α - Real.log 64) ≤ 512 * α := by
        calc y ^ 3 * (α - Real.log 64) ≤ y ^ 3 * α := by gcongr; linarith
          _ ≤ 512 * α := by gcongr
      have h10 : y ^ 2 * (y * -Real.log y) ≤ 64 * 1 := by
        calc y ^ 2 * (y * -Real.log y) ≤ y ^ 2 * 1 := by gcongr
          _ ≤ 64 * 1 := by gcongr
      nlinarith
    have h11 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 15 * 64 * Real.exp (-α) by positivity)
    nlinarith

/-- The upper bound for the objective at every `u`. -/
lemma upper_all : ∃ α0 : ℝ, 1 ≤ α0 ∧ ∀ α, α0 ≤ α → ∀ u : ℝ, 0 < u →
    u ^ 2 * (gZ u - α / (4 * Real.pi)) ≤
      1024 / Real.pi * Real.exp (-(2 * α)) * (1 / 2 + 552960 * (α * Real.exp (-α))) := by
  have hpi := Real.pi_pos
  refine ⟨max 1 (4 * Real.pi * gZ (1 / 1024)), le_max_left _ _, fun α hα u hu => ?_⟩
  have hα1 : 1 ≤ α := (le_max_left _ _).trans hα
  have hα2 := (le_max_right _ _).trans hα
  have he := Real.exp_pos (-α)
  have h0 : u ^ 2 * (gZ u - α / (4 * Real.pi)) = u ^ 2 / (4 * Real.pi) * (4 * Real.pi * gZ u - α) := by
    field_simp
  have hE : Real.exp (-(2 * α)) = Real.exp (-α) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h0]
  rcases le_or_gt u (1 / 1024) with h1 | h1
  · set y := u / (64 * Real.exp (-α)) with hy
    have hy0 : 0 < y := by positivity
    have huy : u = 64 * Real.exp (-α) * y := by rw [hy]; field_simp
    have h2 := objective_le hα1 hy0 (by rw [← huy]; exact h1)
    rw [← huy] at h2
    calc u ^ 2 / (4 * Real.pi) * (4 * Real.pi * gZ u - α)
        = 1024 / Real.pi * Real.exp (-α) ^ 2 * (y ^ 2 * (4 * Real.pi * gZ u - α)) := by
          generalize 4 * Real.pi * gZ u - α = r
          rw [huy]
          field_simp
          ring
      _ ≤ _ := by rw [hE]; gcongr
  · have h2 : 4 * Real.pi * gZ u ≤ 4 * Real.pi * gZ (1 / 1024) := by
      gcongr
      exact gZ_anti (by norm_num) h1.le
    have h3 : u ^ 2 / (4 * Real.pi) * (4 * Real.pi * gZ u - α) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    refine h3.trans ?_
    positivity

/-- The value of the objective at `u = 64 e^{-α}`. -/
lemma lower_opt {α : ℝ} (hα : 1 ≤ α) (hu : 64 * Real.exp (-α) ≤ 1 / 4) :
    1024 / Real.pi * Real.exp (-(2 * α)) * (1 / 2 - 960 * (α * Real.exp (-α))) ≤ PhiZ α := by
  have hpi := Real.pi_pos
  have he := Real.exp_pos (-α)
  have hu0 : 0 < 64 * Real.exp (-α) := by positivity
  have h1 := (abs_le.1 (gZ_bound hu0 hu)).1
  have hlog : Real.log (64 * Real.exp (-α)) = Real.log 64 - α := by
    rw [Real.log_mul (by norm_num) he.ne', Real.log_exp]
    ring
  have h3 : Real.log (64 / (64 * Real.exp (-α))) = α := by
    rw [Real.log_div (by norm_num) hu0.ne', hlog]
    ring
  have h64 : 0 ≤ Real.log 64 := Real.log_nonneg (by norm_num)
  rw [h3, hlog] at h1
  have h4 : Real.exp (-α) * (α - Real.log 64) ≤ Real.exp (-α) * α := by gcongr; linarith
  have h5 : 1 / 2 - 960 * (α * Real.exp (-α)) ≤ 4 * Real.pi * gZ (64 * Real.exp (-α)) - α := by nlinarith
  have hE : Real.exp (-(2 * α)) = Real.exp (-α) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h6 : (64 * Real.exp (-α)) ^ 2 * (gZ (64 * Real.exp (-α)) - α / (4 * Real.pi)) ≤ PhiZ α :=
    le_ciSup (bddAbove_PhiZ (by linarith)) ⟨_, hu0⟩
  refine le_trans ?_ h6
  calc _ ≤ 1024 / Real.pi * Real.exp (-(2 * α)) * (4 * Real.pi * gZ (64 * Real.exp (-α)) - α) := by gcongr
    _ = _ := by
      rw [hE]
      field_simp
      ring

lemma PhiZ_rate_aux :
    (fun α => PhiZ α * Real.exp (2 * α) / (512 / Real.pi) - 1) =O[atTop] fun α => α * Real.exp (-α) := by
  have hpi := Real.pi_pos
  obtain ⟨α0, hα0, hup⟩ := upper_all
  refine Asymptotics.IsBigO.of_bound 1105920 ?_
  have hsmall : ∀ᶠ α : ℝ in atTop, 64 * Real.exp (-α) ≤ 1 / 4 := by
    have h : Tendsto (fun α : ℝ => 64 * Real.exp (-α)) atTop (𝓝 (64 * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul 64
    rw [mul_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with α hα using hα.le
  filter_upwards [eventually_ge_atTop α0, hsmall] with α hα hs
  have hα1 : 1 ≤ α := hα0.trans hα
  have hX : 0 ≤ α * Real.exp (-α) := mul_nonneg (by linarith) (Real.exp_pos _).le
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hX]
  have hlow := lower_opt hα1 hs
  have hupp : PhiZ α ≤ 1024 / Real.pi * Real.exp (-(2 * α)) * (1 / 2 + 552960 * (α * Real.exp (-α))) := by
    have : Nonempty {u : ℝ // 0 < u} := ⟨⟨1, one_pos⟩⟩
    exact ciSup_le fun u => hup α hα u.1 u.2
  have hE : Real.exp (-(2 * α)) * Real.exp (2 * α) = 1 := by rw [← Real.exp_add]; simp
  have hE0 := Real.exp_pos (2 * α)
  have hid : ∀ r : ℝ, 1024 / Real.pi * Real.exp (-(2 * α)) * r * Real.exp (2 * α) / (512 / Real.pi) = 2 * r := by
    intro r
    calc _ = 1024 / Real.pi * r * (Real.exp (-(2 * α)) * Real.exp (2 * α)) / (512 / Real.pi) := by ring
      _ = 2 * r := by rw [hE]; field_simp; ring
  have h1 : 2 * (1 / 2 - 960 * (α * Real.exp (-α))) ≤ PhiZ α * Real.exp (2 * α) / (512 / Real.pi) := by
    rw [← hid (1 / 2 - 960 * (α * Real.exp (-α)))]; gcongr
  have h2 : PhiZ α * Real.exp (2 * α) / (512 / Real.pi) ≤ 2 * (1 / 2 + 552960 * (α * Real.exp (-α))) := by
    rw [← hid (1 / 2 + 552960 * (α * Real.exp (-α)))]; gcongr
  rw [abs_le]
  constructor <;> linarith

end Watson

/-- The leading asymptotics of the optimized bound. -/
theorem PhiZ_tendsto : Tendsto (fun α => PhiZ α * Real.exp (2 * α)) atTop (𝓝 (512 / Real.pi)) := by
  have hpi := Real.pi_pos
  have h1 : Tendsto (fun α : ℝ => α * Real.exp (-α)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 := ((PhiZ_rate_aux.trans_tendsto h1).add_const 1).mul_const (512 / Real.pi)
  rw [zero_add, one_mul] at h2
  refine h2.congr fun α => ?_
  rw [sub_add_cancel]
  field_simp

/-- The optimized bound with its relative error `O(α e^{-α})`. -/
theorem PhiZ_rate :
    (fun α => PhiZ α * Real.exp (2 * α) / (512 / Real.pi) - 1) =O[atTop] fun α => α * Real.exp (-α) :=
  PhiZ_rate_aux

/-- The bound on the full zone is at least the bound on an inscribed disk. -/
theorem disk_le_PhiZ {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 < Λ) (hΛ' : Λ ≤ Real.pi) :
    Λ ^ 4 / (2 * Real.pi) * (1 / (Real.exp (2 * α) - 1)) ≤ PhiZ α := by
  have hpi := Real.pi_pos
  have hsh : 0 < Real.sinh α := Real.sinh_pos_iff.2 hα
  have hX : 0 < Λ ^ 2 := by positivity
  set u := Λ ^ 2 / Real.sinh α with hu
  have hu0 : 0 < u := by positivity
  have hcw : Continuous fun k => wf (lamSq k) u := (ClosedTwo.continuous_wf u).comp continuous_lamSq
  have hball : MeasurableSet {k : Fin 2 → ℝ | sq k ≤ Λ ^ 2} := (Riem.isClosed_ball 2 _).measurableSet
  have h1 : ∫ k in {k : Fin 2 → ℝ | sq k ≤ Λ ^ 2}, wf (sq k) u ≤ ∫ k in zone, wf (lamSq k) u := by
    refine le_trans (setIntegral_mono_on ?_ ?_ hball fun k _ => ?_)
      (setIntegral_mono_set (integrableOn_zone hcw) (Eventually.of_forall fun k => ClosedTwo.wf_nonneg u)
        (disk_ae_subset_zone hΛ hΛ'))
    · exact ((ClosedTwo.continuous_wf u).comp Riem.continuous_sq).continuousOn.integrableOn_compact (Riem.isCompact_ball 2 Λ)
    · exact hcw.continuousOn.integrableOn_compact (Riem.isCompact_ball 2 Λ)
    · have h2 := wf_sub_lower (lamSq_nonneg k) (lamSq_le_sq k) hu0
      have h3 : 1 / (sq k + u) ≤ 1 / (lamSq k + u) :=
        one_div_le_one_div_of_le (add_pos_of_nonneg_of_pos (lamSq_nonneg k) hu0) (by linarith [lamSq_le_sq k])
      linarith
  rw [ClosedTwo.integral_disk_two (fun x => wf x u) _ hX.le, hu, ClosedTwo.integral_wf_sinh hX hα, ← hu] at h1
  have h4 : u ^ 2 * (gZ u - α / (4 * Real.pi)) ≤ PhiZ α := le_ciSup (bddAbove_PhiZ hα) ⟨u, hu0⟩
  refine le_trans ?_ h4
  have h5 : 1 / (2 * Real.pi) ^ 2 * (Real.pi * (α + (Λ ^ 2) ^ 2 / u ^ 2 * (2 / (Real.exp (2 * α) - 1)))) ≤ gZ u := by
    unfold gZ; gcongr
  have h6 : u ^ 2 * (1 / (2 * Real.pi) ^ 2 * (Real.pi * (α + (Λ ^ 2) ^ 2 / u ^ 2 * (2 / (Real.exp (2 * α) - 1)))) -
      α / (4 * Real.pi)) = Λ ^ 4 / (2 * Real.pi) * (1 / (Real.exp (2 * α) - 1)) := by
    generalize Real.exp (2 * α) - 1 = r
    clear_value u
    field_simp
    ring
  rw [← h6]
  gcongr

/-- Scaling: the optimized bound with general `C_F`, `D` and `n - 1`. -/
theorem scaling_PhiZ {n1 C D B : ℝ} (hn : 0 < n1) (hC : 0 < C) (hD : 0 < D) (hB : 0 < B) :
    (⨆ s : {s : ℝ // 0 < s}, n1 * D * s.1 ^ 2 *
      (1 / (2 * Real.pi) ^ 2 * (∫ k in zone, wf (C * lamSq k / D) s.1) - B)) = n1 * C * PhiZ (4 * Real.pi * C * B / D) := by
  have hpi := Real.pi_pos
  have hc : 0 < C / D := by positivity
  let e : {u : ℝ // 0 < u} ≃ {s : ℝ // 0 < s} :=
    { toFun := fun u => ⟨C / D * u.1, mul_pos hc u.2⟩
      invFun := fun s => ⟨(C / D)⁻¹ * s.1, mul_pos (inv_pos.2 hc) s.2⟩
      left_inv := fun u => Subtype.ext (by simp only; field_simp)
      right_inv := fun s => Subtype.ext (by simp only; field_simp) }
  have hwf : ∀ x u : ℝ, 0 < u → wf (C * x / D) (C / D * u) = D / C * wf x u := by
    intro x u hu
    have h1 : (C * x / D) ^ 2 + (C / D * u) ^ 2 = (C / D) ^ 2 * (x ^ 2 + u ^ 2) := by ring
    unfold wf
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]
    field_simp
  rw [PhiZ, Real.mul_iSup_of_nonneg (by positivity), ← e.iSup_comp]
  refine iSup_congr fun u => ?_
  have hu := u.2
  have h2 : (e u).1 = C / D * u.1 := rfl
  rw [h2]
  simp only [hwf _ _ hu]
  rw [integral_const_mul, gZ]
  field_simp

theorem watson_const : |1024 / Real.pi ^ 4 - 10.512366| ≤ 0.0000005 ∧ |64 / Real.pi ^ 2 - 6.484556| ≤ 0.0000005 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have h3 : (9.8696044010 : ℝ) < Real.pi ^ 2 := by nlinarith
  have h4 : Real.pi ^ 2 < 9.8696044012 := by nlinarith
  have h5 : Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 := by ring
  rw [h5]
  generalize Real.pi ^ 2 = x at *
  have hx : 0 < x := by linarith
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩
  · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; nlinarith
  · rw [le_sub_iff_add_le, le_div_iff₀ hx]; nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hx]; nlinarith

namespace Watson

/-! ## Riemann sums over the zone -/

/-- The condition on an integer vector to represent a nonzero wavevector of the zone. -/
def InZone (L : ℝ) (z : Fin 2 → ℤ) : Prop := (∀ c, -L < (z c : ℝ) * 2 ∧ ((z c : ℝ) * 2 : ℝ) ≤ L) ∧ z ≠ 0

lemma mode_mem_zone {L : ℝ} (hL : 0 < L) {z : Fin 2 → ℤ} (h : InZone L z) : mode L z ∈ zone := by
  have hpi := Real.pi_pos
  intro c
  have h1 : mode L z c = Real.pi / L * (z c * 2) := by simp only [mode]; ring
  have h2 : Real.pi / L * L = Real.pi := by field_simp
  have h3 : 0 < Real.pi / L := by positivity
  have h4 := mul_lt_mul_of_pos_left (h.1 c).1 h3
  have h5 := mul_le_mul_of_nonneg_left (h.1 c).2 h3.le
  rw [h1]
  constructor <;> nlinarith

lemma inZone_of_mode {L : ℝ} (hL : 0 < L) {z : Fin 2 → ℤ} (h : ∀ c, |mode L z c| < Real.pi) (h0 : 0 < sq (mode L z)) :
    InZone L z := by
  have hpi := Real.pi_pos
  refine ⟨fun c => ?_, fun hz => ?_⟩
  · have h4 := abs_lt.1 (h c)
    have h5 : mode L z c = Real.pi / L * (z c * 2) := by simp only [mode]; ring
    have h6 : Real.pi / L * L = Real.pi := by field_simp
    have h7 : 0 < Real.pi / L := by positivity
    rw [h5] at h4
    constructor
    · refine lt_of_mul_lt_mul_left (a := Real.pi / L) ?_ h7.le
      linarith [h4.1]
    · refine (lt_of_mul_lt_mul_left (a := Real.pi / L) ?_ h7.le).le
      linarith [h4.2]
  · subst hz
    simp [mode, sq] at h0

lemma lattice_sum_zone (L : ℕ) [NeZero L] (G : (Fin 2 → ℝ) → ℝ) :
    ∑ z : Fin 2 → ZMod L with z ≠ 0, G (kBZ L z) =
      ∑' z : Fin 2 → ℤ, open Classical in if InZone L z then G (mode (L : ℝ) z) else 0 := by
  classical
  have hinj : Function.Injective fun (z : Fin 2 → ZMod L) (c : Fin 2) => (z c).valMinAbs := fun z z' h =>
    funext fun c => ZMod.injective_valMinAbs (congrFun h c)
  have hrange : ∀ z : Fin 2 → ZMod L, ∀ c,
      -(L : ℝ) < ((z c).valMinAbs : ℝ) * 2 ∧ (((z c).valMinAbs : ℝ) * 2 : ℝ) ≤ L := fun z c => by
    have h := ZMod.valMinAbs_mem_Ioc (z c)
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  have hzero : ∀ z : Fin 2 → ZMod L, (fun c => (z c).valMinAbs) = 0 ↔ z = 0 := fun z => by
    constructor
    · intro h
      refine hinj ?_
      simp only [h]
      ext c
      simp
    · rintro rfl
      ext c
      simp
  rw [← hinj.tsum_eq, tsum_fintype, Finset.sum_filter]
  · refine Finset.sum_congr rfl fun z _ => ?_
    have hk : mode (L : ℝ) (fun c => (z c).valMinAbs) = kBZ L z := rfl
    simp only [hk]
    by_cases h : z ≠ 0
    · rw [ite_eq_left h, ite_eq_left ⟨hrange z, fun h' => h ((hzero z).1 h')⟩]
    · rw [ite_eq_right h, ite_eq_right fun h' => h'.2 ((hzero z).2 (not_not.1 h))]
  · intro z hz
    have hP : InZone L z := by
      by_contra hcon
      exact hz (ite_eq_right hcon)
    refine ⟨fun c => (z c : ZMod L), funext fun c => ?_⟩
    refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_, ?_⟩
    · have := (hP.1 c).1; exact_mod_cast this
    · have := (hP.1 c).2; exact_mod_cast this

open Riem in
lemma tendsto_core_zone (G : (Fin 2 → ℝ) → ℝ) (hG : Continuous G) :
    Tendsto (fun L : ℝ => 1 / L ^ 2 * ∑' z : Fin 2 → ℤ, open Classical in if InZone L z then G (mode L z) else 0) atTop
      (𝓝 (1 / (2 * Real.pi) ^ 2 * ∫ k in zone, G k)) := by
  classical
  have hpi := Real.pi_pos
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := fun _ : Fin 2 => -Real.pi) (b := fun _ => Real.pi)).exists_bound_of_continuousOn
    hG.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (fun _ => 0) ⟨fun _ => by simpa using hpi.le, fun _ => hpi.le⟩)
  have hsqz : ∀ k ∈ zone, sq k ≤ (2 * Real.pi) ^ 2 := fun k hk => by
    have h : ∀ c, k c ^ 2 ≤ Real.pi ^ 2 := fun c => sq_le_sq' (hk c).1.le (hk c).2
    rw [sq_two]
    nlinarith [h 0, h 1]
  have hev : ∀ᶠ L : ℝ in atTop, 1 / (2 * Real.pi) ^ 2 * ∫ k : Fin 2 → ℝ,
        (if InZone L (flo ((L / (2 * Real.pi)) • k)) then G (gridPt L k) else 0) =
      1 / L ^ 2 * ∑' z : Fin 2 → ℤ, if InZone L z then G (mode L z) else 0 := by
    filter_upwards [eventually_gt_atTop 0] with L hL
    refine (sum_eq_integral hL (fun z => if InZone L z then G (mode L z) else 0) ?_).symm
    refine (finite_modes hL (Λ := 2 * Real.pi) (by positivity)).subset fun z hz => ?_
    by_contra hcon
    exact hz (ite_eq_right fun hP => hcon (hsqz _ (mode_mem_zone hL hP)))
  refine Tendsto.congr' hev (Tendsto.const_mul _ ?_)
  rw [← integral_indicator measurableSet_zone]
  refine tendsto_integral_filter_of_dominated_convergence
    ((Set.Icc (fun _ : Fin 2 => -(Real.pi + 1)) (fun _ => Real.pi + 1)).indicator fun _ => C) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun L => Measurable.aestronglyMeasurable ?_
    exact (Measurable.of_discrete (f := fun z => if InZone L z then G (mode L z) else 0)).comp
      (measurable_flo.comp (measurable_const_smul (L / (2 * Real.pi))))
  · filter_upwards [eventually_ge_atTop (2 * Real.pi)] with L hL
    have hL0 : 0 < L := by linarith
    refine Eventually.of_forall fun k => ?_
    by_cases hP : InZone L (flo ((L / (2 * Real.pi)) • k))
    · have h3 : gridPt L k ∈ zone := mode_mem_zone hL0 hP
      have h6 : 2 * Real.pi / L ≤ 1 := (div_le_one hL0).2 hL
      have h8 : k ∈ Set.Icc (fun _ : Fin 2 => -(Real.pi + 1)) (fun _ => Real.pi + 1) := by
        constructor <;> intro c <;> have h5 := abs_le.1 (gridPt_near hL0 k c) <;> have h7 := h3 c <;>
          simp only <;> linarith [h5.1, h5.2, h7.1, h7.2]
      rw [ite_eq_left hP, Set.indicator_of_mem h8]
      exact hC _ (zone_subset_Icc h3)
    · rw [ite_eq_right hP, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hC0) _
  · exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  · have hz : ∀ᵐ k : Fin 2 → ℝ, sq k ≠ 0 ^ 2 := measure_eq_zero_iff_ae_notMem.1 (volume_sphere two_pos 0)
    have hs : ∀ a : ℝ, ∀ᵐ k : Fin 2 → ℝ, ∀ c, k c ≠ a := fun a => by
      refine ae_all_iff.2 fun c => ?_
      rw [volume_pi]
      exact Measure.ae_eval_ne (α := fun _ : Fin 2 => ℝ) (fun _ => volume) c a
    filter_upwards [hz, hs Real.pi, hs (-Real.pi)] with k hkz hk1 hk2
    have hkpos : 0 < sq k := lt_of_le_of_ne (sq_nonneg k) (by simpa using hkz.symm)
    have hg := tendsto_gridPt k
    have hgc : ∀ c, Tendsto (fun L : ℝ => gridPt L k c) atTop (𝓝 (k c)) := fun c => (tendsto_pi_nhds.1 hg) c
    have hsq : Tendsto (fun L : ℝ => sq (gridPt L k)) atTop (𝓝 (sq k)) := (continuous_sq.tendsto k).comp hg
    by_cases hk : k ∈ zone
    · rw [Set.indicator_of_mem hk]
      refine Tendsto.congr' ?_ ((hG.tendsto k).comp hg)
      have h5 : ∀ᶠ L : ℝ in atTop, ∀ c, |gridPt L k c| < Real.pi := by
        refine eventually_all.2 fun c => ?_
        refine (hgc c).abs.eventually (gt_mem_nhds (abs_lt.2 ⟨(hk c).1, lt_of_le_of_ne (hk c).2 (hk1 c)⟩))
      filter_upwards [eventually_gt_atTop 0, hsq.eventually (lt_mem_nhds hkpos), h5] with L hL h6 h7
      exact (ite_eq_left (inZone_of_mode hL h7 h6)).symm
    · rw [Set.indicator_of_notMem hk]
      refine Tendsto.congr' ?_ tendsto_const_nhds
      have h5 : ∃ c, k c < -Real.pi ∨ Real.pi < k c := by
        by_contra hcon
        push Not at hcon
        exact hk fun c => ⟨lt_of_le_of_ne (hcon c).1 (hk2 c).symm, (hcon c).2⟩
      obtain ⟨c, hc | hc⟩ := h5
      · filter_upwards [eventually_gt_atTop 0, (hgc c).eventually (gt_mem_nhds hc)] with L hL h6
        exact (ite_eq_right fun hP => ((mode_mem_zone hL hP) c).1.not_gt h6).symm
      · filter_upwards [eventually_gt_atTop 0, (hgc c).eventually (lt_mem_nhds hc)] with L hL h6
        exact (ite_eq_right fun hP => ((mode_mem_zone hL hP) c).2.not_gt h6).symm

end Watson

/-- Riemann sums over the full Brillouin zone of the lattice `(ℤ/Lℤ)²`. -/
theorem tendsto_riemann_zone {β : Type} {l : Filter β} (Ls : β → ℕ) [∀ i, NeZero (Ls i)] (hLs : Tendsto Ls l atTop)
    (G : (Fin 2 → ℝ) → ℝ) (hG : Continuous G) :
    Tendsto (fun i => 1 / (Ls i : ℝ) ^ 2 * ∑ z : Fin 2 → ZMod (Ls i) with z ≠ 0, G (kBZ (Ls i) z)) l
      (𝓝 (1 / (2 * Real.pi) ^ 2 * ∫ k in zone, G k)) := by
  refine ((tendsto_core_zone G hG).comp (tendsto_natCast_atTop_atTop.comp hLs)).congr fun i => ?_
  simp only [Function.comp_apply]
  rw [lattice_sum_zone]

end NoneqMW
