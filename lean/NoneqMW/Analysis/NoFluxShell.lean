-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Analysis.NoFluxBasic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Finiteness
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The volume of thin shells

For a pair `i ≠ j` of particles the shell `{rhc² < |d_{ij}|² ≤ rhc² + b}` has volume at most a constant times `b`. For
two different pairs the intersection of the shells of widths `a` and `b` has volume at most a constant times `a b`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace NoneqMW.NoFlux

variable {L : ℝ} {d : ℕ} {ι : Type}

/-- The shell of width `b` around the contact sphere of the pair `(i, j)`. -/
def shell (rhc : ℝ) (i j : ι) (b : ℝ) : Set (Tor L d ι) := {r | rhc ^ 2 < dist2 r i j ∧ dist2 r i j ≤ rhc ^ 2 + b}

theorem continuous_dist2 (i j : ι) : Continuous fun r : Tor L d ι => dist2 r i j := by
  unfold dist2
  fun_prop

theorem dist2_comm (r : Tor L d ι) (i j : ι) : dist2 r i j = dist2 r j i := by
  simp only [dist2]
  exact Finset.sum_congr rfl fun c _ => by rw [norm_sub_rev]

theorem dist2_unitT_add [DecidableEq ι] {i j k : ι} (hi : k ≠ i) (hj : k ≠ j) (c : Fin d) (t : AddCircle L)
    (r : Tor L d ι) : dist2 (unitT k c t + r) i j = dist2 r i j := by
  simp [dist2, unitT_apply_of_ne hi.symm, unitT_apply_of_ne hj.symm]

theorem shell_comm (rhc : ℝ) (i j : ι) (b : ℝ) : (shell rhc i j b : Set (Tor L d ι)) = shell rhc j i b := by
  ext r
  simp only [shell, Set.mem_ofPred_eq, dist2_comm r i j]

theorem measurableSet_shell [Fintype ι] (rhc : ℝ) (i j : ι) (b : ℝ) :
    MeasurableSet (shell rhc i j b : Set (Tor L d ι)) :=
  (measurableSet_lt measurable_const (continuous_dist2 i j).measurable).inter
    (measurableSet_le (continuous_dist2 i j).measurable measurable_const)

variable [Fact (0 < L)]

/-- The points of a circle whose squared norm lies in an interval of length `b`, and whose norm is larger than `m`. -/
theorem volume_annulus_le {m b : ℝ} (hm : 0 < m) (s : ℝ) :
    volume {y : AddCircle L | m < ‖y‖ ∧ s < ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 ≤ s + b} ≤ ENNReal.ofReal (b / m) := by
  have hL : 0 < L := Fact.out
  rcases Set.eq_empty_or_nonempty {y : AddCircle L | m < ‖y‖ ∧ s < ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 ≤ s + b} with h | ⟨y, hy⟩
  · rw [h]
    simp
  set u := max m √s with hu
  set v := √(s + b) with hv
  have hum : m ≤ u := le_max_left _ _
  have hus : √s ≤ u := le_max_right _ _
  have hmem : ∀ z : AddCircle L, m < ‖z‖ ∧ s < ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ s + b → u < ‖z‖ ∧ ‖z‖ ≤ v := by
    rintro z ⟨h1, h2, h3⟩
    exact ⟨max_lt h1 ((Real.sqrt_lt' (hm.trans h1)).2 h2), Real.le_sqrt_of_sq_le h3⟩
  have huv : u < v := (hmem y hy).1.trans_le (hmem y hy).2
  have hsb : 0 ≤ s + b := (sq_nonneg _).trans hy.2.2
  have hv2 : v ^ 2 = s + b := Real.sq_sqrt hsb
  have hu2 : s ≤ u ^ 2 := by
    rcases le_total s 0 with hs | hs
    · exact hs.trans (sq_nonneg _)
    · calc s = √s ^ 2 := (Real.sq_sqrt hs).symm
        _ ≤ u ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hus 2
  have hlen : 2 * v - 2 * u ≤ b / m := by
    rw [le_div_iff₀ hm]
    nlinarith
  calc volume {y : AddCircle L | m < ‖y‖ ∧ s < ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 ≤ s + b}
      ≤ volume (Metric.closedBall (0 : AddCircle L) v \ Metric.closedBall (0 : AddCircle L) u) := by
        refine measure_mono fun z hz => ?_
        have := hmem z hz
        simp only [Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right, not_le]
        exact ⟨this.2, this.1⟩
    _ = ENNReal.ofReal (min L (2 * v)) - ENNReal.ofReal (min L (2 * u)) := by
        rw [measure_sdiff (Metric.closedBall_subset_closedBall huv.le)
          Metric.isClosed_closedBall.measurableSet.nullMeasurableSet (measure_ne_top _ _),
          AddCircle.volume_closedBall, AddCircle.volume_closedBall]
    _ = ENNReal.ofReal (min L (2 * v) - min L (2 * u)) :=
        (ENNReal.ofReal_sub _ (le_min hL.le (by linarith))).symm
    _ ≤ ENNReal.ofReal (b / m) := by
        refine ENNReal.ofReal_le_ofReal (le_trans ?_ hlen)
        rcases le_total L (2 * v) with h1 | h1 <;> rcases le_total L (2 * u) with h2 | h2 <;>
          simp only [h1, h2, min_eq_left, min_eq_right] <;> linarith

variable [Fintype ι] [DecidableEq ι]

/-- Slicing in one coordinate of one particle. -/
theorem volume_inter_le_of_slice {S T : Set (Tor L d ι)} (hS : MeasurableSet S) (hT : MeasurableSet T) (i : ι)
    (c : Fin d) {K : ℝ≥0∞} (hinv : ∀ (r : Tor L d ι) (t : AddCircle L), unitT i c t + r ∈ T ↔ r ∈ T)
    (hK : ∀ r : Tor L d ι, volume {t : AddCircle L | unitT i c t + r ∈ S} ≤ K) :
    ENNReal.ofReal L * volume (S ∩ T) ≤ K * volume T := by
  have hshift : Measurable fun q : AddCircle L × Tor L d ι => unitT i c q.1 + q.2 :=
    (((continuous_unitT i c).comp continuous_fst).add continuous_snd).measurable
  have h1 : ∀ t : AddCircle L,
      ∫⁻ r : Tor L d ι, (S ∩ T).indicator (fun _ => (1 : ℝ≥0∞)) (unitT i c t + r) = volume (S ∩ T) := by
    intro t
    rw [lintegral_add_left_eq_self (fun r => (S ∩ T).indicator (fun _ => (1 : ℝ≥0∞)) r) (unitT i c t),
      lintegral_indicator (hS.inter hT)]
    simp
  calc ENNReal.ofReal L * volume (S ∩ T)
      = ∫⁻ _ : AddCircle L, volume (S ∩ T) := by
        rw [lintegral_const, AddCircle.measure_univ, mul_comm]
    _ = ∫⁻ t : AddCircle L, ∫⁻ r : Tor L d ι,
          (S ∩ T).indicator (fun _ => (1 : ℝ≥0∞)) (unitT i c t + r) := by simp only [h1]
    _ = ∫⁻ r : Tor L d ι, ∫⁻ t : AddCircle L,
          (S ∩ T).indicator (fun _ => (1 : ℝ≥0∞)) (unitT i c t + r) := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact (measurable_const.indicator (hS.inter hT)).comp hshift
    _ ≤ ∫⁻ r : Tor L d ι, T.indicator (fun _ => K) r := by
        refine lintegral_mono fun r => ?_
        by_cases hr : r ∈ T
        · rw [Set.indicator_of_mem hr]
          refine le_trans ?_ (hK r)
          have hms : MeasurableSet {t : AddCircle L | unitT i c t + r ∈ S} :=
            (hshift.comp (measurable_id.prodMk measurable_const)) hS
          rw [← setLIntegral_one, ← lintegral_indicator hms]
          refine lintegral_mono fun t => ?_
          by_cases ht : unitT i c t + r ∈ S
          · rw [Set.indicator_of_mem (show t ∈ {t : AddCircle L | unitT i c t + r ∈ S} from ht)]
            exact Set.indicator_le_self' (fun _ _ => zero_le) _
          · rw [Set.indicator_of_notMem (fun h => ht h.1)]
            exact zero_le
        · rw [Set.indicator_of_notMem hr]
          refine le_of_eq ?_
          rw [← lintegral_zero (μ := (volume : Measure (AddCircle L)))]
          refine lintegral_congr fun t => ?_
          exact Set.indicator_of_notMem (fun h => hr ((hinv r t).1 h.2)) _
    _ = K * volume T := by rw [lintegral_indicator hT, setLIntegral_const]

/-- The shell of a pair, intersected with a set that does not depend on the first particle of the pair. -/
theorem volume_shell_inter_le {rhc m : ℝ} (hm : 0 < m) (hmr : d * m ^ 2 ≤ rhc ^ 2) {i j : ι} (hij : i ≠ j) (b : ℝ)
    {T : Set (Tor L d ι)} (hT : MeasurableSet T)
    (hinv : ∀ (c : Fin d) (r : Tor L d ι) (t : AddCircle L), unitT i c t + r ∈ T ↔ r ∈ T) :
    ENNReal.ofReal L * volume (shell rhc i j b ∩ T) ≤ d * ENNReal.ofReal (b / m) * volume T := by
  set S : Fin d → Set (Tor L d ι) := fun c => shell rhc i j b ∩ {r | m < ‖r i c - r j c‖} with hSdef
  have hS : ∀ c, MeasurableSet (S c) := fun c =>
    (measurableSet_shell rhc i j b).inter
      (measurableSet_lt measurable_const (Continuous.measurable (by fun_prop)))
  have hcover : shell rhc i j b ∩ T ⊆ ⋃ c, S c ∩ T := by
    rintro r ⟨hr, hrT⟩
    by_contra hcon
    have hall : ∀ c, ‖r i c - r j c‖ ≤ m := by
      intro c
      by_contra hc
      exact hcon (Set.mem_iUnion.2 ⟨c, ⟨hr, not_le.1 hc⟩, hrT⟩)
    have : dist2 r i j ≤ d * m ^ 2 := by
      calc dist2 r i j ≤ ∑ _c : Fin d, m ^ 2 :=
            Finset.sum_le_sum fun c _ => pow_le_pow_left₀ (norm_nonneg _) (hall c) 2
        _ = d * m ^ 2 := by simp
    exact absurd hr.1 (not_lt.2 (this.trans hmr))
  have hslice : ∀ c, ENNReal.ofReal L * volume (S c ∩ T) ≤ ENNReal.ofReal (b / m) * volume T := by
    intro c
    refine volume_inter_le_of_slice (hS c) hT i c (hinv c) fun r => ?_
    set s := rhc ^ 2 - ∑ e ∈ Finset.univ.erase c, ‖r i e - r j e‖ ^ 2 with hs
    have hsub : {t : AddCircle L | unitT i c t + r ∈ S c} ⊆
        (fun t => (r i c - r j c) + t) ⁻¹' {y : AddCircle L | m < ‖y‖ ∧ s < ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 ≤ s + b} := by
      intro t ht
      have h0 : (unitT i c t + r) i c - (unitT i c t + r) j c = (r i c - r j c) + t := by
        simp only [Pi.add_apply, unitT_apply_self, unitT_apply_of_ne hij.symm, Pi.zero_apply]
        abel
      have h1 : ∀ e ≠ c, (unitT i c t + r) i e - (unitT i c t + r) j e = r i e - r j e := by
        intro e he
        simp [Pi.add_apply, unitT_apply_of_ne' i he, unitT_apply_of_ne hij.symm]
      have h2 : dist2 (unitT i c t + r) i j =
          ‖(r i c - r j c) + t‖ ^ 2 + ∑ e ∈ Finset.univ.erase c, ‖r i e - r j e‖ ^ 2 := by
        rw [dist2, ← Finset.add_sum_erase _ _ (Finset.mem_univ c), h0]
        congr 1
        exact Finset.sum_congr rfl fun e he => by rw [h1 e (Finset.ne_of_mem_erase he)]
      obtain ⟨⟨ha, hb⟩, hc⟩ := ht
      rw [h2] at ha hb
      rw [Set.mem_ofPred_eq, h0] at hc
      refine ⟨hc, ?_, ?_⟩
      · simp only [hs]; linarith
      · simp only [hs]; linarith
    calc volume {t : AddCircle L | unitT i c t + r ∈ S c}
        ≤ volume ((fun t => (r i c - r j c) + t) ⁻¹'
            {y : AddCircle L | m < ‖y‖ ∧ s < ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 ≤ s + b}) := measure_mono hsub
      _ = volume {y : AddCircle L | m < ‖y‖ ∧ s < ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 ≤ s + b} := measure_preimage_add _ _ _
      _ ≤ ENNReal.ofReal (b / m) := volume_annulus_le hm s
  calc ENNReal.ofReal L * volume (shell rhc i j b ∩ T)
      ≤ ENNReal.ofReal L * ∑ c, volume (S c ∩ T) := by
        gcongr
        exact (measure_mono hcover).trans (measure_iUnion_fintype_le _ _)
    _ = ∑ c, ENNReal.ofReal L * volume (S c ∩ T) := Finset.mul_sum _ _ _
    _ ≤ ∑ _c : Fin d, ENNReal.ofReal (b / m) * volume T := Finset.sum_le_sum fun c _ => hslice c
    _ = d * ENNReal.ofReal (b / m) * volume T := by simp [mul_assoc]

/-- The same bounds in real numbers: one constant for all single shells and all pairs of different shells. -/
theorem exists_shell_bound {rhc : ℝ} (h0 : 0 < rhc) : ∃ K : ℝ, 0 ≤ K ∧
    (∀ i j : ι, i ≠ j → ∀ b, 0 ≤ b → (volume : Measure (Tor L d ι)).real (shell rhc i j b) ≤ K * b) ∧
    ∀ i j k l : ι, i ≠ j → k ≠ l → ¬(k = i ∧ l = j) → ¬(k = j ∧ l = i) → ∀ a b, 0 ≤ a → 0 ≤ b →
      (volume : Measure (Tor L d ι)).real (shell rhc k l a ∩ shell rhc i j b) ≤ K * a * b := by
  have hL : 0 < L := Fact.out
  set m : ℝ := rhc / (d + 1) with hmdef
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  have hm : 0 < m := by positivity
  have hmr : d * m ^ 2 ≤ rhc ^ 2 := by
    have h1 : m * (d + 1) = rhc := by rw [hmdef]; field_simp
    have h2 : (0 : ℝ) ≤ d := by positivity
    rw [← h1]
    nlinarith [sq_nonneg m, mul_nonneg h2 (sq_nonneg m), mul_nonneg (mul_nonneg h2 h2) (sq_nonneg m)]
  set K1 : ℝ := d / (m * L) with hK1
  have hK1n : 0 ≤ K1 := by positivity
  set V : ℝ := (volume : Measure (Tor L d ι)).real Set.univ with hV
  have hVn : 0 ≤ V := measureReal_nonneg
  have key : ∀ (i j : ι), i ≠ j → ∀ b, 0 ≤ b → ∀ T : Set (Tor L d ι), MeasurableSet T →
      (∀ (c : Fin d) (r : Tor L d ι) (t : AddCircle L), unitT i c t + r ∈ T ↔ r ∈ T) →
      (volume : Measure (Tor L d ι)).real (shell rhc i j b ∩ T) ≤ K1 * b * (volume : Measure (Tor L d ι)).real T := by
    intro i j hij b hb T hT hinv
    have h := volume_shell_inter_le hm hmr hij b hT hinv
    have h' := ENNReal.toReal_mono (by finiteness) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast] at h'
    change L * (volume : Measure (Tor L d ι)).real (shell rhc i j b ∩ T) ≤
      d * (b / m) * (volume : Measure (Tor L d ι)).real T at h'
    have h3 : K1 * b * (volume : Measure (Tor L d ι)).real T =
        (d * (b / m) * (volume : Measure (Tor L d ι)).real T) / L := by
      rw [hK1]; field_simp
    rw [h3, le_div_iff₀ hL]
    linarith
  have single : ∀ i j : ι, i ≠ j → ∀ b, 0 ≤ b →
      (volume : Measure (Tor L d ι)).real (shell rhc i j b) ≤ K1 * V * b := by
    intro i j hij b hb
    have h := key i j hij b hb Set.univ MeasurableSet.univ (fun _ _ _ => by simp)
    rw [Set.inter_univ] at h
    linarith
  -- a particle of the first pair that is not in the second pair
  have double : ∀ i j k l : ι, i ≠ j → k ≠ l → k ≠ i → k ≠ j → ∀ a b, 0 ≤ a → 0 ≤ b →
      (volume : Measure (Tor L d ι)).real (shell rhc k l a ∩ shell rhc i j b) ≤ K1 * K1 * V * a * b := by
    intro i j k l hij hkl hki hkj a b ha hb
    have h := key k l hkl a ha (shell rhc i j b) (measurableSet_shell rhc i j b) (fun c r t => by
      simp only [shell, Set.mem_ofPred_eq, dist2_unitT_add hki hkj])
    calc _ ≤ _ := h
      _ ≤ K1 * a * (K1 * V * b) := by gcongr; exact single i j hij b hb
      _ = _ := by ring
  refine ⟨K1 * V + K1 * K1 * V, by positivity, ?_, ?_⟩
  · intro i j hij b hb
    refine (single i j hij b hb).trans ?_
    have : 0 ≤ K1 * K1 * V * b := by positivity
    linarith
  · intro i j k l hij hkl h1 h2 a b ha hb
    have hfin : K1 * K1 * V * a * b ≤ (K1 * V + K1 * K1 * V) * a * b := by
      have : 0 ≤ K1 * V * a * b := by positivity
      linarith
    refine le_trans ?_ hfin
    by_cases hki : k = i
    · have hlj : l ≠ j := fun h => h1 ⟨hki, h⟩
      have hli : l ≠ i := fun h => hkl (hki.trans h.symm)
      rw [shell_comm rhc k l a]
      exact double i j l k hij hkl.symm hli hlj a b ha hb
    · by_cases hkj : k = j
      · have hli : l ≠ i := fun h => h2 ⟨hkj, h⟩
        have hlj : l ≠ j := fun h => hkl (hkj.trans h.symm)
        rw [shell_comm rhc k l a]
        exact double i j l k hij hkl.symm hli hlj a b ha hb
      · exact double i j k l hij hkl hki hkj a b ha hb

end NoneqMW.NoFlux
