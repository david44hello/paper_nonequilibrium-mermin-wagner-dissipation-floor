-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Analysis.NoFluxCut

/-!
# Integration by parts in the positions, on the torus and on the hard-core domain

On the torus the integral of a partial derivative is zero by translation invariance. On the hard-core domain the vector
field is multiplied by a smooth cutoff. The gradient of the cutoff is of size `1/e` on shells of width `e` around the
contact spheres. On the part of a shell where a second pair is close to contact the volume is small. On the remaining part the
normal component of the field is small by compactness.
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace NoneqMW

open NoFlux

variable {L : ℝ} [Fact (0 < L)] {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- On the whole torus the integral of a divergence is zero. -/
theorem noFlux_univ {U : ι → Fin d → Tor L d ι → ℝ} {φ : Tor L d ι → ℝ} (hU : ∀ i c, TorC 1 Set.univ (U i c))
    (hφ : TorC 1 Set.univ φ) :
    ∫ r, ∑ i, ∑ c, (U i c r * dR i c φ r + φ r * dR i c (U i c) r) = 0 := by
  have h1 : ∀ i c r, U i c r * dR i c φ r + φ r * dR i c (U i c) r = dR i c (fun r => φ r * U i c r) r :=
    fun i c r => (hφ.dR_mul (hU i c) (Set.mem_univ r) i c).symm
  simp only [h1]
  have h2 : ∀ i c, Integrable (dR i c (fun r => φ r * U i c r)) := fun i c =>
    integrable_of_continuous ((hφ.mul (hU i c)).continuous_dR i c)
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun c _ => h2 i c]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ fun c _ => h2 i c]
  exact Finset.sum_eq_zero fun c _ => integral_dR_eq_zero (hφ.mul (hU i c)) i c

/-! ## The hard-core domain -/

namespace NoFlux

omit [Fact (0 < L)] [DecidableEq ι] in
theorem measurableSet_hardCoreDomain (rhc : ℝ) : MeasurableSet (hardCoreDomain rhc : Set (Tor L d ι)) := by
  have h : (hardCoreDomain rhc : Set (Tor L d ι)) = ⋂ i, ⋂ j, ⋂ _ : i ≠ j, {r | rhc ^ 2 < dist2 r i j} := by
    ext r
    simp [hardCoreDomain]
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const (continuous_dist2 i j).measurable

omit [Fintype ι] [DecidableEq ι] in
theorem abs_normalPart_le {C : ℝ} (r : Tor L d ι) (i j : ι) {V : ι → Fin d → ℝ} (hV : ∀ k c, |V k c| ≤ C) :
    |normalPart r i j V| ≤ d * (L * |C|) := by
  have hL : 0 < L := Fact.out
  calc |normalPart r i j V| ≤ ∑ c, |rep (r i c - r j c) * (V i c - V j c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : Fin d, L * |C| := by
        refine Finset.sum_le_sum fun c _ => ?_
        have h1 : |V i c - V j c| ≤ 2 * |C| := by
          have h2 := abs_sub (V i c) (V j c)
          have h3 := (hV i c).trans (le_abs_self C)
          have h4 := (hV j c).trans (le_abs_self C)
          linarith
        rw [abs_mul]
        calc |rep (r i c - r j c)| * |V i c - V j c| ≤ L / 2 * (2 * |C|) := by
              gcongr
              exact abs_rep_le _
          _ = L * |C| := by ring
    _ = d * (L * |C|) := by simp

omit [Fintype ι] [DecidableEq ι] in
/-- Near contact configurations of the pair `(i, j)` with all other pairs at a definite distance from contact, the
normal part is uniformly small. -/
theorem exists_normalPart_small {rhc : ℝ} {U : ι → Fin d → Tor L d ι → ℝ} {i j : ι} (hij : i ≠ j)
    (hn : ∀ r0, SingleContact rhc r0 i j →
      Tendsto (fun r => normalPart r i j fun i c => U i c r) (𝓝[hardCoreDomain rhc] r0) (𝓝 0))
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ b0 > 0, ∀ r ∈ hardCoreDomain rhc, dist2 r i j ≤ rhc ^ 2 + b0 →
      (∀ k l, k ≠ l → ¬(k = i ∧ l = j) → ¬(k = j ∧ l = i) → rhc ^ 2 + a ≤ dist2 r k l) →
      |normalPart r i j fun i c => U i c r| ≤ δ := by
  set V : Set (Tor L d ι) := interior {r | r ∈ hardCoreDomain rhc → |normalPart r i j fun i c => U i c r| ≤ δ}
    with hV
  set F : Set (Tor L d ι) :=
    {r | ∀ k l, k ≠ l → ¬(k = i ∧ l = j) → ¬(k = j ∧ l = i) → rhc ^ 2 + a ≤ dist2 r k l} with hF
  have hFc : IsClosed F := by
    have : F = ⋂ k, ⋂ l, ⋂ _ : k ≠ l, ⋂ _ : ¬(k = i ∧ l = j), ⋂ _ : ¬(k = j ∧ l = i),
        {r | rhc ^ 2 + a ≤ dist2 r k l} := by
      ext r
      simp only [hF, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [this]
    exact isClosed_iInter fun k => isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le continuous_const (continuous_dist2 k l)
  set K : Set (Tor L d ι) := ({r | rhc ^ 2 ≤ dist2 r i j} ∩ F) ∩ Vᶜ with hK
  have hKc : IsCompact K :=
    (((isClosed_le continuous_const (continuous_dist2 i j)).inter hFc).inter
      isOpen_interior.isClosed_compl).isCompact
  have hpos : ∀ r ∈ K, rhc ^ 2 < dist2 r i j := by
    rintro r ⟨⟨h1, h2⟩, h3⟩
    refine lt_of_le_of_ne h1 fun heq => h3 ?_
    have hsc : SingleContact rhc r i j :=
      ⟨hij, heq.symm, fun k l hkl h4 h5 => (lt_add_of_pos_right _ ha).trans_le (h2 k l hkl h4 h5)⟩
    have h6 : ∀ᶠ r' in 𝓝[hardCoreDomain rhc] r, |normalPart r' i j fun i c => U i c r'| ≤ δ := by
      have h7 := (hn r hsc).abs
      rw [abs_zero] at h7
      exact (h7.eventually (gt_mem_nhds hδ)).mono fun _ h => h.le
    rw [hV, mem_interior_iff_mem_nhds]
    exact eventually_nhdsWithin_iff.1 h6
  obtain ⟨a', ha', hmin⟩ := hKc.exists_forall_le' (continuous_dist2 i j).continuousOn hpos
  refine ⟨(a' - rhc ^ 2) / 2, by linarith, fun r hr hrb hrF => ?_⟩
  by_contra hcon
  have hrV : r ∉ V := fun h => hcon (interior_subset h hr)
  have := hmin r ⟨⟨(hr i j hij).le, hrF⟩, hrV⟩
  linarith

/-- The ordered pairs of distinct particles. -/
def pairs (ι : Type) [Fintype ι] [DecidableEq ι] : Finset (ι × ι) := (Finset.univ : Finset ι).offDiag

/-- The ordered pairs of distinct particles that differ from `q` as unordered pairs. -/
def others (q : ι × ι) : Finset (ι × ι) :=
  (pairs ι).filter fun q' => ¬(q'.1 = q.1 ∧ q'.2 = q.2) ∧ ¬(q'.1 = q.2 ∧ q'.2 = q.1)

theorem mem_pairs {q : ι × ι} : q ∈ pairs ι ↔ q.1 ≠ q.2 := by simp [pairs]

theorem mem_others {q q' : ι × ι} :
    q' ∈ others q ↔ q'.1 ≠ q'.2 ∧ ¬(q'.1 = q.1 ∧ q'.2 = q.2) ∧ ¬(q'.1 = q.2 ∧ q'.2 = q.1) := by
  rw [others, Finset.mem_filter, mem_pairs]

/-- The bound for the normal part on the shell of the pair `q`: small, except where a second pair is almost in
contact. -/
theorem normalPart_le_indicator {rhc : ℝ} {U : ι → Fin d → Tor L d ι → ℝ} {C : ℝ}
    (hUb : ∀ i c, ∀ r ∈ hardCoreDomain rhc, |U i c r| ≤ C) {q : ι × ι} (hq : q ∈ pairs ι)
    (hn : ∀ r0, SingleContact rhc r0 q.1 q.2 →
      Tendsto (fun r => normalPart r q.1 q.2 fun i c => U i c r) (𝓝[hardCoreDomain rhc] r0) (𝓝 0))
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ r ∈ hardCoreDomain rhc, r ∈ shell rhc q.1 q.2 (2 * e) →
      |normalPart r q.1 q.2 fun i c => U i c r| ≤
        δ + d * (L * |C|) * ∑ q' ∈ others q, (shell rhc q'.1 q'.2 a).indicator (fun _ => (1 : ℝ)) r := by
  have hL : 0 < L := Fact.out
  obtain ⟨b0, hb0, hb⟩ := exists_normalPart_small (mem_pairs.1 hq) hn ha hδ
  filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (half_pos hb0))] with e he r hr hrs
  have hN : 0 ≤ d * (L * |C|) := by positivity
  have hterm : ∀ q' ∈ others q, 0 ≤ (shell rhc q'.1 q'.2 a).indicator (fun _ => (1 : ℝ)) r := fun q' _ =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases h : ∀ k l, k ≠ l → ¬(k = q.1 ∧ l = q.2) → ¬(k = q.2 ∧ l = q.1) → rhc ^ 2 + a ≤ dist2 r k l
  · have h1 := hb r hr (hrs.2.trans (by linarith)) h
    have h2 := mul_nonneg hN (Finset.sum_nonneg hterm)
    linarith
  · push Not at h
    obtain ⟨k, l, hkl, h1, h2, h3⟩ := h
    have hmem : (k, l) ∈ others q := mem_others.2 ⟨hkl, fun h => h1 h.1 h.2, fun h => h2 h.1 h.2⟩
    have hone : (1 : ℝ) ≤ ∑ q' ∈ others q, (shell rhc q'.1 q'.2 a).indicator (fun _ => (1 : ℝ)) r := by
      have h4 := Finset.single_le_sum hterm hmem
      rwa [Set.indicator_of_mem (show r ∈ shell rhc k l a from ⟨hr k l hkl, h3.le⟩)] at h4
    have h5 := abs_normalPart_le (C := C) r q.1 q.2 (V := fun i c => U i c r) fun k c => hUb k c r hr
    have h6 := mul_le_mul_of_nonneg_left hone hN
    linarith

/-- The function `chi φ U` is continuously differentiable on the whole torus. -/
theorem torC_chi_mul {rhc e : ℝ} (he : 0 < e) (hL : rhc ^ 2 + 2 * e < (L / 2) ^ 2) {f : Tor L d ι → ℝ}
    (hf : TorC 1 (hardCoreDomain rhc) f) : TorC 1 Set.univ fun r => chi rhc e r * f r := by
  intro x hx
  by_cases h : (toTor x : Tor L d ι) ∈ hardCoreDomain rhc
  · exact (torC_chi he hL x hx).mul (hf x h)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_toTor.tendsto x).eventually (eventually_chi_eq_zero he h)] with y hy
    rw [hy, zero_mul]

omit [Fact (0 < L)] in
theorem dR_chi_mul_of_notMem {rhc e : ℝ} (he : 0 < e) {f : Tor L d ι → ℝ} {r : Tor L d ι}
    (hr : r ∉ hardCoreDomain rhc) (i : ι) (c : Fin d) : dR i c (fun r => chi rhc e r * f r) r = 0 := by
  have hc : Continuous fun t : ℝ => shiftPos i c t r := by
    simp only [shiftPos_eq]
    exact ((continuous_unitT i c).comp (AddCircle.continuous_mk' L)).add continuous_const
  have h1 := eventually_chi_eq_zero he hr
  rw [← shiftPos_zero i c r] at h1
  have h2 : (fun t : ℝ => chi rhc e (shiftPos i c t r) * f (shiftPos i c t r)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    filter_upwards [(hc.tendsto 0).eventually h1] with t ht
    rw [ht, zero_mul]
  rw [dR, h2.deriv_eq, deriv_const]

/-- The integral of the divergence with the cutoff is bounded by the integral of a bound for the boundary terms. -/
theorem abs_integral_chi_mul_le {rhc e : ℝ} (he : 0 < e) (hL : rhc ^ 2 + 2 * e < (L / 2) ^ 2)
    {U : ι → Fin d → Tor L d ι → ℝ} {φ : Tor L d ι → ℝ} (hU : ∀ i c, TorC 1 (hardCoreDomain rhc) (U i c))
    (hφ : TorC 1 (hardCoreDomain rhc) φ)
    (hint : IntegrableOn (fun r => ∑ i, ∑ c, (U i c r * dR i c φ r + φ r * dR i c (U i c) r)) (hardCoreDomain rhc))
    {g : Tor L d ι → ℝ} (hg : Integrable g) (hg0 : ∀ r, 0 ≤ g r)
    (hbound : ∀ r ∈ hardCoreDomain rhc, |φ r * ∑ i, ∑ c, U i c r * dR i c (chi rhc e) r| ≤ g r) :
    |∫ r in hardCoreDomain rhc,
      chi rhc e r * ∑ i, ∑ c, (U i c r * dR i c φ r + φ r * dR i c (U i c) r)| ≤ ∫ r, g r := by
  have hF : ∀ i c, TorC 1 Set.univ fun r => chi rhc e r * (φ r * U i c r) := fun i c =>
    torC_chi_mul he hL (hφ.mul (hU i c))
  have hFi : ∀ i c, Integrable (dR i c fun r => chi rhc e r * (φ r * U i c r)) := fun i c =>
    integrable_of_continuous ((hF i c).continuous_dR i c)
  set G : Tor L d ι → ℝ := fun r => ∑ i, ∑ c, dR i c (fun r => chi rhc e r * (φ r * U i c r)) r with hG
  have hGi : Integrable G := integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun c _ => hFi i c
  have hG0 : ∫ r in hardCoreDomain rhc, G r = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rw [hG, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun c _ => hFi i c]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_finsetSum _ fun c _ => hFi i c]
      exact Finset.sum_eq_zero fun c _ => integral_dR_eq_zero (hF i c) i c
    · intro r hr
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun c _ => dR_chi_mul_of_notMem he hr i c
  have hchi : IntegrableOn (fun r => chi rhc e r *
      ∑ i, ∑ c, (U i c r * dR i c φ r + φ r * dR i c (U i c) r)) (hardCoreDomain rhc) := by
    refine Integrable.bdd_mul (c := 1) hint (torC_chi he hL).continuous.aestronglyMeasurable ?_
    refine Eventually.of_forall fun r => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (chi_nonneg rhc e r)]
    exact chi_le_one rhc e r
  have hpt : ∀ r ∈ hardCoreDomain rhc,
      chi rhc e r * ∑ i, ∑ c, (U i c r * dR i c φ r + φ r * dR i c (U i c) r) - G r =
        -(φ r * ∑ i, ∑ c, U i c r * dR i c (chi rhc e) r) := by
    intro r hr
    have h1 : ∀ i c, dR i c (fun r => chi rhc e r * (φ r * U i c r)) r =
        chi rhc e r * (U i c r * dR i c φ r + φ r * dR i c (U i c) r) + φ r * (U i c r * dR i c (chi rhc e) r) := by
      intro i c
      rw [((torC_chi he hL).mono (Set.subset_univ _)).dR_mul (hφ.mul (hU i c)) hr, hφ.dR_mul (hU i c) hr]
      ring
    simp only [hG, h1, Finset.sum_add_distrib, Finset.mul_sum, mul_add]
    ring
  have hsub : ∫ r in hardCoreDomain rhc,
      chi rhc e r * ∑ i, ∑ c, (U i c r * dR i c φ r + φ r * dR i c (U i c) r) =
        ∫ r in hardCoreDomain rhc,
          (chi rhc e r * ∑ i, ∑ c, (U i c r * dR i c φ r + φ r * dR i c (U i c) r) - G r) := by
    rw [integral_sub hchi hGi.integrableOn, hG0, sub_zero]
  rw [hsub, ← Real.norm_eq_abs]
  calc _ ≤ ∫ r in hardCoreDomain rhc, g r := by
        refine norm_integral_le_of_norm_le hg.integrableOn ?_
        filter_upwards [ae_restrict_mem (measurableSet_hardCoreDomain rhc)] with r hr
        rw [hpt r hr, norm_neg]
        exact hbound r hr
    _ ≤ ∫ r, g r := setIntegral_le_integral hg (Eventually.of_forall hg0)

/-- The bound for the boundary terms. -/
def fluxBound (rhc a e c1 δ c2 : ℝ) (r : Tor L d ι) : ℝ :=
  ∑ q ∈ pairs ι, c1 / e * (δ * (shell rhc q.1 q.2 (2 * e)).indicator (fun _ => (1 : ℝ)) r +
    c2 * ∑ q' ∈ others q, (shell rhc q'.1 q'.2 a ∩ shell rhc q.1 q.2 (2 * e)).indicator (fun _ => (1 : ℝ)) r)

omit [DecidableEq ι] in
theorem integrable_indicator_one {S : Set (Tor L d ι)} (hS : MeasurableSet S) :
    Integrable (S.indicator fun _ => (1 : ℝ)) := (integrable_const 1).indicator hS

theorem integrable_fluxBound (rhc a e c1 δ c2 : ℝ) :
    Integrable (fluxBound rhc a e c1 δ c2 : Tor L d ι → ℝ) := by
  refine integrable_finsetSum _ fun q _ => Integrable.const_mul (Integrable.add ?_ ?_) _
  · exact (integrable_indicator_one (measurableSet_shell _ _ _ _)).const_mul δ
  · exact (integrable_finsetSum _ fun q' _ => integrable_indicator_one
      ((measurableSet_shell _ _ _ _).inter (measurableSet_shell _ _ _ _))).const_mul c2

omit [Fact (0 < L)] in
theorem fluxBound_nonneg {rhc a e c1 δ c2 : ℝ} (he : 0 < e) (h1 : 0 ≤ c1) (hδ : 0 ≤ δ) (h2 : 0 ≤ c2)
    (r : Tor L d ι) : 0 ≤ fluxBound rhc a e c1 δ c2 r := by
  have h : ∀ S : Set (Tor L d ι), 0 ≤ S.indicator (fun _ => (1 : ℝ)) r := fun S =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  refine Finset.sum_nonneg fun q _ => mul_nonneg (by positivity) (add_nonneg (mul_nonneg hδ (h _)) ?_)
  exact mul_nonneg h2 (Finset.sum_nonneg fun q' _ => h _)

theorem integral_fluxBound_le {rhc a e c1 δ c2 K : ℝ} (ha : 0 ≤ a) (he : 0 < e) (h1 : 0 ≤ c1) (hδ : 0 ≤ δ)
    (h2 : 0 ≤ c2) (hK0 : 0 ≤ K)
    (hK1 : ∀ i j : ι, i ≠ j → ∀ b, 0 ≤ b → (volume : Measure (Tor L d ι)).real (shell rhc i j b) ≤ K * b)
    (hK2 : ∀ i j k l : ι, i ≠ j → k ≠ l → ¬(k = i ∧ l = j) → ¬(k = j ∧ l = i) → ∀ a b, 0 ≤ a → 0 ≤ b →
      (volume : Measure (Tor L d ι)).real (shell rhc k l a ∩ shell rhc i j b) ≤ K * a * b) :
    ∫ r : Tor L d ι, fluxBound rhc a e c1 δ c2 r ≤
      (pairs ι).card * (2 * c1 * K * (δ + c2 * ((pairs ι).card * a))) := by
  have hone : ∀ S : Set (Tor L d ι), MeasurableSet S →
      ∫ r, S.indicator (fun _ => (1 : ℝ)) r = (volume : Measure (Tor L d ι)).real S := by
    intro S hS
    rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
  have hi1 : ∀ q : ι × ι, Integrable fun r : Tor L d ι =>
      δ * (shell rhc q.1 q.2 (2 * e)).indicator (fun _ => (1 : ℝ)) r := fun q =>
    (integrable_indicator_one (measurableSet_shell _ _ _ _)).const_mul δ
  have hi3 : ∀ q q' : ι × ι, Integrable fun r : Tor L d ι =>
      (shell rhc q'.1 q'.2 a ∩ shell rhc q.1 q.2 (2 * e)).indicator (fun _ => (1 : ℝ)) r := fun q q' =>
    integrable_indicator_one ((measurableSet_shell _ _ _ _).inter (measurableSet_shell _ _ _ _))
  have hi2 : ∀ q : ι × ι, Integrable fun r : Tor L d ι => c2 * ∑ q' ∈ others q,
      (shell rhc q'.1 q'.2 a ∩ shell rhc q.1 q.2 (2 * e)).indicator (fun _ => (1 : ℝ)) r := fun q =>
    (integrable_finsetSum _ fun q' _ => hi3 q q').const_mul c2
  have hi12 : ∀ q : ι × ι, Integrable fun r : Tor L d ι =>
      c1 / e * (δ * (shell rhc q.1 q.2 (2 * e)).indicator (fun _ => (1 : ℝ)) r + c2 * ∑ q' ∈ others q,
        (shell rhc q'.1 q'.2 a ∩ shell rhc q.1 q.2 (2 * e)).indicator (fun _ => (1 : ℝ)) r) := fun q =>
    ((hi1 q).add (hi2 q)).const_mul _
  unfold fluxBound
  rw [integral_finsetSum _ fun q _ => hi12 q, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun q hq => ?_
  have hq' := mem_pairs.1 hq
  rw [integral_const_mul, integral_add (hi1 q) (hi2 q), integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun q' _ => hi3 q q', hone _ (measurableSet_shell _ _ _ _)]
  have hsum : ∑ q' ∈ others q, ∫ r : Tor L d ι,
      (shell rhc q'.1 q'.2 a ∩ shell rhc q.1 q.2 (2 * e)).indicator (fun _ => (1 : ℝ)) r ≤
        (pairs ι).card * (K * a * (2 * e)) := by
    calc _ ≤ (others q).card • (K * a * (2 * e)) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun q' hmem => ?_
          rw [hone _ ((measurableSet_shell _ _ _ _).inter (measurableSet_shell _ _ _ _))]
          obtain ⟨h3, h4, h5⟩ := mem_others.1 hmem
          exact hK2 q.1 q.2 q'.1 q'.2 hq' h3 h4 h5 a (2 * e) ha (by positivity)
      _ ≤ (pairs ι).card * (K * a * (2 * e)) := by
          rw [nsmul_eq_mul]
          gcongr
          exact Finset.filter_subset _ _
  calc _ ≤ c1 / e * (δ * (K * (2 * e)) + c2 * ((pairs ι).card * (K * a * (2 * e)))) := by
        gcongr
        exact hK1 q.1 q.2 hq' (2 * e) (by positivity)
    _ = 2 * c1 * K * (δ + c2 * ((pairs ι).card * a)) := by
        field_simp

/-- The boundary terms are bounded by `fluxBound`. -/
theorem boundary_le_fluxBound {rhc : ℝ} (h1 : rhc ^ 2 < (L / 2) ^ 2)
    {U : ι → Fin d → Tor L d ι → ℝ} {φ : Tor L d ι → ℝ} {B C M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, |deriv stepFn x| ≤ M)
    (hUb : ∀ i c, ∀ r ∈ hardCoreDomain rhc, |U i c r| ≤ C) (hφb : ∀ r ∈ hardCoreDomain rhc, |φ r| ≤ B)
    (hn : ∀ r0 i j, SingleContact rhc r0 i j →
      Tendsto (fun r => normalPart r i j fun i c => U i c r) (𝓝[hardCoreDomain rhc] r0) (𝓝 0))
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ r ∈ hardCoreDomain rhc, |φ r * ∑ i, ∑ c, U i c r * dR i c (chi rhc e) r| ≤
      fluxBound rhc a e (2 * |B| * M) δ (d * (L * |C|)) r := by
  have hall : ∀ q ∈ pairs ι, _ := fun q hq =>
    normalPart_le_indicator hUb hq (fun r0 => hn r0 q.1 q.2) ha hδ
  have hsmall : 0 < ((L / 2) ^ 2 - rhc ^ 2) / 2 := by linarith
  filter_upwards [(eventually_all_finset (pairs ι)).2 hall, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds hsmall)] with e hq he hesmall r hr
  have he' : 0 < e := he
  rw [sum_mul_dR_chi he' (by linarith) r fun i c => U i c r, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hqm => ?_)
  have hqm' : q ∈ pairs ι := hqm
  have hφr : |φ r| ≤ |B| := (hφb r hr).trans (le_abs_self B)
  have hP0 : 0 ≤ ∏ q' ∈ (Finset.univ : Finset ι).offDiag.erase q, cut rhc e q' r :=
    Finset.prod_nonneg fun q' _ => cut_nonneg rhc e q' r
  have hP1 : ∏ q' ∈ (Finset.univ : Finset ι).offDiag.erase q, cut rhc e q' r ≤ 1 :=
    Finset.prod_le_one₀ (fun q' _ => cut_nonneg rhc e q' r) fun q' _ => cut_le_one rhc e q' r
  by_cases hs : r ∈ shell rhc q.1 q.2 (2 * e)
  · have hnp := hq q hqm' r hr hs
    have hind : ∀ q' : ι × ι, (shell rhc q'.1 q'.2 a ∩ shell rhc q.1 q.2 (2 * e)).indicator (fun _ => (1 : ℝ)) r =
        (shell rhc q'.1 q'.2 a).indicator (fun _ => (1 : ℝ)) r := by
      intro q'
      by_cases h : r ∈ shell rhc q'.1 q'.2 a
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_inter h hs)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h h'.1]
    simp only [hind]
    rw [Set.indicator_of_mem hs, mul_one]
    rw [abs_mul, abs_mul, abs_mul, abs_div, abs_mul, abs_of_nonneg hP0, abs_of_pos he',
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    calc _ ≤ |B| * (1 * (M * (2 * |normalPart r q.1 q.2 fun i c => U i c r| / e))) := by
          gcongr
          exact hM _
      _ = 2 * |B| * M / e * |normalPart r q.1 q.2 fun i c => U i c r| := by ring
      _ ≤ _ := by gcongr
  · have hgt : rhc ^ 2 + 2 * e < dist2 r q.1 q.2 := by
      by_contra hcon
      exact hs ⟨hr q.1 q.2 (mem_pairs.1 hqm'), not_lt.1 hcon⟩
    rw [deriv_stepFn_of_gt (by rw [lt_div_iff₀ he']; linarith), zero_mul, mul_zero, mul_zero, abs_zero]
    have h : ∀ S : Set (Tor L d ι), 0 ≤ S.indicator (fun _ => (1 : ℝ)) r := fun S =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hL : 0 < L := Fact.out
    refine mul_nonneg (by positivity) (add_nonneg (mul_nonneg hδ.le (h _)) ?_)
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun q' _ => h _)

end NoFlux

/-- On the hard-core domain the integral of the divergence of `φ U` is zero, if `φ` and `U` are bounded and the normal
part of `U` tends to zero at every configuration with exactly one contact. Nothing is assumed about the normal part at
configurations with several contacts. -/
theorem noFlux_hardCore {rhc : ℝ} (h0 : 0 < rhc) (h1 : rhc < L / 2) {U : ι → Fin d → Tor L d ι → ℝ}
    {φ : Tor L d ι → ℝ} (hU : ∀ i c, TorC 1 (hardCoreDomain rhc) (U i c)) (hφ : TorC 1 (hardCoreDomain rhc) φ)
    {B C : ℝ} (hUb : ∀ i c, ∀ r ∈ hardCoreDomain rhc, |U i c r| ≤ C) (hφb : ∀ r ∈ hardCoreDomain rhc, |φ r| ≤ B)
    (hn : ∀ r0 i j, SingleContact rhc r0 i j →
      Tendsto (fun r => normalPart r i j fun i c => U i c r) (𝓝[hardCoreDomain rhc] r0) (𝓝 0))
    (hint : IntegrableOn (fun r => ∑ i, ∑ c, (U i c r * dR i c φ r + φ r * dR i c (U i c) r)) (hardCoreDomain rhc)) :
    ∫ r in hardCoreDomain rhc, ∑ i, ∑ c, (U i c r * dR i c φ r + φ r * dR i c (U i c) r) = 0 := by
  have hL : 0 < L := Fact.out
  have h2 : rhc ^ 2 < (L / 2) ^ 2 := pow_lt_pow_left₀ h1 h0.le (by norm_num)
  have hsmall : 0 < ((L / 2) ^ 2 - rhc ^ 2) / 2 := by linarith
  have hesmall : ∀ᶠ e in 𝓝[>] (0 : ℝ), rhc ^ 2 + 2 * e < (L / 2) ^ 2 := by
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hsmall)] with e he
    linarith
  set D : Tor L d ι → ℝ := fun r => ∑ i, ∑ c, (U i c r * dR i c φ r + φ r * dR i c (U i c) r) with hD
  obtain ⟨M, hM0, hM⟩ := exists_deriv_stepFn_bound
  obtain ⟨K, hK0, hK1, hK2⟩ := exists_shell_bound (L := L) (d := d) (ι := ι) h0
  -- the integrals with the cutoff converge to the integral without cutoff
  have hlim : Tendsto (fun e => ∫ r in hardCoreDomain rhc, chi rhc e r * D r) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ r in hardCoreDomain rhc, D r)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r => |D r|) ?_ ?_ hint.abs ?_
    · filter_upwards [hesmall, self_mem_nhdsWithin] with e he he'
      exact (torC_chi he' he).continuous.aestronglyMeasurable.mul hint.aestronglyMeasurable
    · refine Eventually.of_forall fun e => Eventually.of_forall fun r => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (chi_nonneg rhc e r)]
      exact mul_le_of_le_one_left (abs_nonneg _) (chi_le_one rhc e r)
    · filter_upwards [ae_restrict_mem (measurableSet_hardCoreDomain rhc)] with r hr
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_chi_eq_one hr] with e he
      rw [he, one_mul]
  -- the integrals with the cutoff are small
  set P : ℝ := ((pairs ι).card : ℝ) with hP
  have hP0 : 0 ≤ P := by positivity
  set c1 : ℝ := 2 * |B| * M with hc1
  set c2 : ℝ := d * (L * |C|) with hc2
  have hc10 : 0 ≤ c1 := by positivity
  have hc20 : 0 ≤ c2 := by positivity
  set Q : ℝ := P * (2 * c1 * K * (1 + c2 * P)) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hest : ∀ δ > 0, |∫ r in hardCoreDomain rhc, D r| ≤ δ * Q := by
    intro δ hδ
    refine le_of_tendsto hlim.abs ?_
    filter_upwards [hesmall, self_mem_nhdsWithin, boundary_le_fluxBound h2 hM0 hM hUb hφb hn hδ hδ] with e he he' hb
    calc _ ≤ ∫ r : Tor L d ι, fluxBound rhc δ e c1 δ c2 r :=
          abs_integral_chi_mul_le he' he hU hφ hint (integrable_fluxBound _ _ _ _ _ _)
            (fluxBound_nonneg he' hc10 hδ.le hc20) hb
      _ ≤ P * (2 * c1 * K * (δ + c2 * (P * δ))) := integral_fluxBound_le hδ.le he' hc10 hδ.le hc20 hK0 hK1 hK2
      _ = δ * Q := by rw [hQ]; ring
  have hzero : |∫ r in hardCoreDomain rhc, D r| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h3 := hest (ε / (Q + 1)) (by positivity)
    have h4 : ε / (Q + 1) * Q ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  exact abs_nonpos_iff.1 hzero

end NoneqMW
