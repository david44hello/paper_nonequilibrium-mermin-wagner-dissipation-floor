-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Theorems.Thm36FluidFlow

/-!
# The boundary condition at the contacts of hard cores
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace NoneqMW

variable {L : ℝ} [Fact (0 < L)] {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## The hard-core domain -/

theorem continuous_dist2 (i j : ι) : Continuous fun r : Tor L d ι => dist2 r i j := by
  unfold dist2
  refine continuous_finsetSum _ fun c _ => ?_
  have h : Continuous fun r : Tor L d ι => r i c - r j c := by fun_prop
  exact h.norm.pow 2

theorem isOpen_hardCoreDomain (rhc : ℝ) : IsOpen (hardCoreDomain rhc : Set (Tor L d ι)) := by
  have h : (hardCoreDomain rhc : Set (Tor L d ι)) = ⋂ i, ⋂ j, ⋂ _ : i ≠ j, {r | rhc ^ 2 < dist2 r i j} := by
    ext r; simp [hardCoreDomain]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const (continuous_dist2 i j)

/-! ## Representatives of small displacements -/

theorem abs_rep_le (x : AddCircle L) : |rep x| ≤ L / 2 := by
  have h := (AddCircle.equivIoc L (-(L / 2)) x).2
  rw [rep, abs_le]
  exact ⟨h.1.le, by linarith [h.2]⟩

theorem continuousAt_rep {x : AddCircle L} (hx : ‖x‖ < L / 2) : ContinuousAt (rep : AddCircle L → ℝ) x := by
  have hL : 0 < L := Fact.out
  have hne : x ≠ ((-(L / 2) : ℝ) : AddCircle L) := by
    rintro rfl
    rw [AddCircle.coe_neg, norm_neg, AddCircle.norm_half_period_eq, abs_of_pos hL] at hx
    exact lt_irrefl _ hx
  exact continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIoc L (-(L / 2)) hne)

theorem norm_sub_lt_of_contact {rhc : ℝ} (h0 : 0 < rhc) (h1 : rhc < L / 2) {r0 : Tor L d ι} {i j : ι}
    (h : SingleContact rhc r0 i j) (c : Fin d) : ‖r0 i c - r0 j c‖ < L / 2 := by
  have h2 : ‖r0 i c - r0 j c‖ ^ 2 ≤ dist2 r0 i j :=
    Finset.single_le_sum (f := fun c => ‖r0 i c - r0 j c‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
  rw [h.2.1] at h2
  exact ((pow_le_pow_iff_left₀ (norm_nonneg _) h0.le two_ne_zero).1 h2).trans_lt h1

/-- If a vector field has a limit at a single contact, its normal part tends to the normal part of the limit. -/
theorem tendsto_normalPart {rhc : ℝ} (h0 : 0 < rhc) (h1 : rhc < L / 2) {r0 : Tor L d ι} {i j : ι}
    (h : SingleContact rhc r0 i j) {l : Filter (Tor L d ι)} (hl : l ≤ 𝓝 r0) {U : Tor L d ι → ι → Fin d → ℝ}
    {U0 : ι → Fin d → ℝ} (hU : ∀ i' c, Tendsto (fun r => U r i' c) l (𝓝 (U0 i' c))) :
    Tendsto (fun r => normalPart r i j (U r)) l (𝓝 (normalPart r0 i j U0)) := by
  unfold normalPart
  refine tendsto_finsetSum _ fun c _ => Tendsto.mul ?_ ((hU i c).sub (hU j c))
  have h2 : ContinuousAt (fun r : Tor L d ι => r i c - r j c) r0 := by fun_prop
  exact ((continuousAt_rep (norm_sub_lt_of_contact h0 h1 h c)).comp (f := fun r : Tor L d ι => r i c - r j c)
    h2).tendsto.mono_left hl

theorem abs_normalPart_le {r : Tor L d ι} {i j : ι} {U : ι → Fin d → ℝ} {C : ℝ} (hU : ∀ i c, |U i c| ≤ C) :
    |normalPart r i j U| ≤ d * (L / 2 * (C + C)) := by
  unfold normalPart
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ c ∈ (Finset.univ : Finset (Fin d)), |rep (r i c - r j c) * (U i c - U j c)| ≤ L / 2 * (C + C) := by
    intro c _
    rw [abs_mul]
    exact mul_le_mul (abs_rep_le _) ((abs_sub _ _).trans (add_le_add (hU i c) (hU j c))) (abs_nonneg _)
      ((abs_nonneg _).trans (abs_rep_le (r i c - r j c)))
  simpa using Finset.sum_le_card_nsmul _ _ _ h

/-! ## Integration by parts for the two currents -/

theorem noFlux_of_univ {U : ι → Fin d → Tor L d ι → ℝ} (hU : ∀ i c, TorC 1 Set.univ (U i c)) : NoFlux Set.univ U := by
  intro φ hφ _ _
  rw [Measure.restrict_univ]
  exact noFlux_univ hU hφ

theorem noFlux_of_hardCore {rhc : ℝ} (h0 : 0 < rhc) (h1 : rhc < L / 2) {U : ι → Fin d → Tor L d ι → ℝ}
    (hU : ∀ i c, TorC 1 (hardCoreDomain rhc) (U i c)) {C : ℝ} (hUb : ∀ i c, ∀ r ∈ hardCoreDomain rhc, |U i c r| ≤ C)
    (hn : ∀ r0 i j, SingleContact rhc r0 i j →
      Tendsto (fun r => normalPart r i j fun i c => U i c r) (𝓝[hardCoreDomain rhc] r0) (𝓝 0)) :
    NoFlux (hardCoreDomain rhc) U := by
  rintro φ hφ ⟨B, hB⟩ hint
  exact noFlux_hardCore h0 h1 hU hφ hUb hB hn hint

namespace Model

variable {X : Model 0 d ι (Tor L d ι)} {Jr : ι → Fin d → Conf 0 ι × Tor L d ι → ℝ}

/-- At every angle the normal part of the positional current tends to zero at a single contact. -/
theorem tendsto_normal_Jr {rhc : ℝ} (h0 : 0 < rhc) (h1 : rhc < L / 2) (Jext : ι → Fin d → Conf 0 ι × Tor L d ι → ℝ)
    (hext : ∀ s r0 i j, OnSph s → SingleContact rhc r0 i j → ∀ i' c,
      Tendsto (Jr i' c) (𝓝[{q | OnSph q.1 ∧ q.2 ∈ hardCoreDomain rhc}] (s, r0)) (𝓝 (Jext i' c (s, r0))))
    (hnormal : ∀ s r0 i j, OnSph s → SingleContact rhc r0 i j →
      normalPart r0 i j (fun i' c => Jext i' c (s, r0)) = 0) {s : Conf 0 ι} (hs : OnSph s) {r0 : Tor L d ι} {i j : ι}
    (h : SingleContact rhc r0 i j) :
    Tendsto (fun r => normalPart r i j fun i c => Jr i c (s, r)) (𝓝[hardCoreDomain rhc] r0) (𝓝 0) := by
  rw [← hnormal s r0 i j hs h]
  refine tendsto_normalPart h0 h1 h nhdsWithin_le_nhds fun i' c => (hext s r0 i j hs h i' c).comp ?_
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h2 : ContinuousAt (fun r : Tor L d ι => (s, r)) r0 := by fun_prop
    exact h2.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr using ⟨hs, hr⟩

/-- The normal part of the marginal current is the integral of the normal part of the current. -/
theorem normalPart_Jbar {Ω : Set (Tor L d ι)} (hS : X.StationaryFluid Ω Jr) {r : Tor L d ι} (hr : r ∈ Ω) (i j : ι) :
    Integrable (fun s => normalPart r i j fun i c => Jr i c (s, r)) (sphPi 0 ι) ∧
      normalPart r i j (fun i c => Jbar Jr i c r) = ∫ s, normalPart r i j (fun i c => Jr i c (s, r)) ∂(sphPi 0 ι) := by
  have h1 : ∀ c, Integrable (fun s => rep (r i c - r j c) * (Jr i c (s, r) - Jr j c (s, r))) (sphPi 0 ι) :=
    fun c => ((hS.integrable_Jr hr i c).sub (hS.integrable_Jr hr j c)).const_mul _
  refine ⟨integrable_finsetSum _ fun c _ => h1 c, ?_⟩
  simp only [normalPart]
  rw [integral_finsetSum _ fun c _ => h1 c]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_const_mul, integral_sub (hS.integrable_Jr hr i c) (hS.integrable_Jr hr j c), Jbar, Jbar]

theorem abs_Jbar_le {Ω : Set (Tor L d ι)} {C : ℝ} (hb : ∀ i c s r, OnSph s → r ∈ Ω → |Jr i c (s, r)| ≤ C) (i : ι)
    (c : Fin d) {r : Tor L d ι} (hr : r ∈ Ω) : |Jbar Jr i c r| ≤ C * (sphPi 0 ι).real Set.univ := by
  refine norm_integral_le_of_norm_le_const (μ := sphPi 0 ι) (f := fun s => Jr i c (s, r)) ?_
  filter_upwards [ae_onSph] with s hs using hb i c s r hs hr

end Model

end NoneqMW
