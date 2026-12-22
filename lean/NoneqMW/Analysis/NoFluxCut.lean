-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Analysis.NoFluxShell
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth cutoff at the boundary of the hard-core domain

The function `chi rhc e` is a product over all ordered pairs of distinct particles. It is continuously differentiable on
the whole torus, it is zero near the complement of the hard-core domain, and it tends to one on the domain as `e → 0`.
Its gradient is a sum over the pairs of terms along the normal direction of the pair.
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace NoneqMW.NoFlux

/-! ## A smooth step -/

/-- A smooth step from `0` on `(-∞, 1]` to `1` on `[2, ∞)`. -/
def stepFn (x : ℝ) : ℝ := Real.smoothTransition (x - 1)

theorem contDiff_stepFn : ContDiff ℝ 1 stepFn :=
  (Real.smoothTransition.contDiff (n := 1)).comp (contDiff_id.sub contDiff_const)

theorem stepFn_nonneg (x : ℝ) : 0 ≤ stepFn x := Real.smoothTransition.nonneg _

theorem stepFn_le_one (x : ℝ) : stepFn x ≤ 1 := Real.smoothTransition.le_one _

theorem stepFn_of_le {x : ℝ} (hx : x ≤ 1) : stepFn x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem stepFn_of_ge {x : ℝ} (hx : 2 ≤ x) : stepFn x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem deriv_stepFn_of_lt {x : ℝ} (hx : x < 1) : deriv stepFn x = 0 := by
  have h : stepFn =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hx] with y hy using stepFn_of_le hy.le
  rw [h.deriv_eq, deriv_const]

theorem deriv_stepFn_of_gt {x : ℝ} (hx : 2 < x) : deriv stepFn x = 0 := by
  have h : stepFn =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using stepFn_of_ge hy.le
  rw [h.deriv_eq, deriv_const]

theorem exists_deriv_stepFn_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |deriv stepFn x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (contDiff_stepFn.continuous_deriv le_rfl).continuousOn
  refine ⟨|M|, abs_nonneg _, fun x => ?_⟩
  by_cases h1 : x < 1
  · rw [deriv_stepFn_of_lt h1]; simp
  by_cases h2 : 2 < x
  · rw [deriv_stepFn_of_gt h2]; simp
  exact (hM x ⟨not_lt.1 h1, not_lt.1 h2⟩).trans (le_abs_self _)

theorem hasDerivAt_stepFn (x : ℝ) : HasDerivAt stepFn (deriv stepFn x) x :=
  (contDiff_stepFn.differentiable (by norm_num) x).hasDerivAt

/-! ## The squared distance in real coordinates -/

section Dist

variable {L : ℝ} [Fact (0 < L)] {d : ℕ} {ι : Type}

theorem coe_rep (x : AddCircle L) : ((rep x : ℝ) : AddCircle L) = x := AddCircle.coe_equivIoc

theorem abs_rep_le (x : AddCircle L) : |rep x| ≤ L / 2 := by
  have h := (AddCircle.equivIoc L (-(L / 2)) x).2
  rw [abs_le]
  exact ⟨h.1.le, by have := h.2; unfold rep; linarith⟩

theorem norm_eq_abs_rep (x : AddCircle L) : ‖x‖ = |rep x| := by
  have hL : 0 < L := Fact.out
  have h := (AddCircle.norm_coe_eq_abs_iff (p := L) (x := rep x) hL.ne').2 (by
    rw [abs_of_pos hL]
    exact abs_rep_le x)
  rwa [coe_rep] at h

theorem eventually_norm_sq_add {x : AddCircle L} (hx : ‖x‖ < L / 2) :
    ∀ᶠ t : ℝ in 𝓝 0, ‖x + (t : AddCircle L)‖ ^ 2 = (rep x + t) ^ 2 := by
  have hL : 0 < L := Fact.out
  have h1 : Tendsto (fun t : ℝ => |rep x + t|) (𝓝 0) (𝓝 |rep x + 0|) :=
    ((continuous_const.add continuous_id).abs).tendsto 0
  rw [add_zero, ← norm_eq_abs_rep] at h1
  filter_upwards [h1.eventually (gt_mem_nhds hx)] with t ht
  have h2 : x + (t : AddCircle L) = ((rep x + t : ℝ) : AddCircle L) := by
    rw [AddCircle.coe_add, coe_rep]
  rw [h2, (AddCircle.norm_coe_eq_abs_iff (p := L) (x := rep x + t) hL.ne').2 (by
    rw [abs_of_pos hL]
    exact ht.le), sq_abs]

theorem hasDerivAt_norm_sq_add {x : AddCircle L} (hx : ‖x‖ < L / 2) (v : ℝ) :
    HasDerivAt (fun t : ℝ => ‖x + ((t * v : ℝ) : AddCircle L)‖ ^ 2) (2 * rep x * v) 0 := by
  have h1 : Tendsto (fun t : ℝ => t * v) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.mul continuous_const).tendsto (0 : ℝ) (f := fun t : ℝ => t * v)
  have h2 : HasDerivAt (fun t : ℝ => (rep x + t * v) ^ 2) (2 * rep x * v) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).mul_const v).const_add (rep x)).fun_pow 2
    simpa using h
  exact h2.congr_of_eventuallyEq (h1.eventually (eventually_norm_sq_add hx))

theorem norm_lt_of_dist2_lt {r : Tor L d ι} {i j : ι} (h : dist2 r i j < (L / 2) ^ 2) (c : Fin d) :
    ‖r i c - r j c‖ < L / 2 := by
  have hL : 0 < L := Fact.out
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) (lt_of_le_of_lt ?_ h)
  exact Finset.single_le_sum (f := fun c => ‖r i c - r j c‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)

theorem hasDerivAt_dist2 [DecidableEq ι] {r : Tor L d ι} {i j : ι} (h : dist2 r i j < (L / 2) ^ 2) (k : ι)
    (c : Fin d) :
    HasDerivAt (fun t : ℝ => dist2 (shiftPos k c t r) i j)
      (∑ e, 2 * rep (r i e - r j e) * (dirR k c i e - dirR k c j e)) 0 := by
  have h1 : ∀ e ∈ (Finset.univ : Finset (Fin d)),
      HasDerivAt (fun t : ℝ => ‖(r i e - r j e) + ((t * (dirR k c i e - dirR k c j e) : ℝ) : AddCircle L)‖ ^ 2)
        (2 * rep (r i e - r j e) * (dirR k c i e - dirR k c j e)) 0 := fun e _ =>
    hasDerivAt_norm_sq_add (norm_lt_of_dist2_lt h e) _
  refine (HasDerivAt.fun_sum h1).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [shiftPos_apply, shiftPos_apply, mul_sub, AddCircle.coe_sub]
  congr 2
  abel

theorem contDiffAt_dist2 [Fintype ι] {x : ι → Fin d → ℝ} {i j : ι}
    (h : dist2 (toTor x : Tor L d ι) i j < (L / 2) ^ 2) :
    ContDiffAt ℝ 1 (fun y : ι → Fin d → ℝ => dist2 (toTor y : Tor L d ι) i j) x := by
  unfold dist2
  refine ContDiffAt.sum fun c _ => ?_
  set z : AddCircle L := (toTor x : Tor L d ι) i c - (toTor x : Tor L d ι) j c with hz
  have hsm : ContDiff ℝ 1 fun y : ι → Fin d → ℝ => (y i c - y j c) - (x i c - x j c) := by fun_prop
  have ht : Tendsto (fun y : ι → Fin d → ℝ => (y i c - y j c) - (x i c - x j c)) (𝓝 x) (𝓝 0) := by
    simpa using hsm.continuous.tendsto x
  have hsm2 : ContDiff ℝ 1 fun y : ι → Fin d → ℝ => (rep z + ((y i c - y j c) - (x i c - x j c))) ^ 2 := by fun_prop
  refine hsm2.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [ht.eventually (eventually_norm_sq_add (norm_lt_of_dist2_lt h c))] with y hy
  rw [← hy]
  congr 2
  simp only [toTor, AddCircle.coe_sub]
  abel

end Dist

/-! ## The cutoff -/

section Cutoff

variable {L : ℝ} {d : ℕ} {ι : Type}

/-- The factor of the cutoff that belongs to the pair `q`. -/
def cut (rhc e : ℝ) (q : ι × ι) (r : Tor L d ι) : ℝ := stepFn ((dist2 r q.1 q.2 - rhc ^ 2) / e)

theorem cut_nonneg (rhc e : ℝ) (q : ι × ι) (r : Tor L d ι) : 0 ≤ cut rhc e q r := stepFn_nonneg _

theorem cut_le_one (rhc e : ℝ) (q : ι × ι) (r : Tor L d ι) : cut rhc e q r ≤ 1 := stepFn_le_one _

theorem cut_eq_zero {rhc e : ℝ} (he : 0 < e) {q : ι × ι} {r : Tor L d ι} (h : dist2 r q.1 q.2 ≤ rhc ^ 2 + e) :
    cut rhc e q r = 0 := stepFn_of_le (by rw [div_le_one he]; linarith)

theorem cut_eq_one {rhc e : ℝ} (he : 0 < e) {q : ι × ι} {r : Tor L d ι} (h : rhc ^ 2 + 2 * e ≤ dist2 r q.1 q.2) :
    cut rhc e q r = 1 := stepFn_of_ge (by rw [le_div_iff₀ he]; linarith)

theorem torC_cut [Fact (0 < L)] [Fintype ι] {rhc e : ℝ} (he : 0 < e) (hL : rhc ^ 2 + 2 * e < (L / 2) ^ 2)
    (q : ι × ι) : TorC 1 Set.univ (cut rhc e q : Tor L d ι → ℝ) := by
  intro x _
  by_cases h : dist2 (toTor x : Tor L d ι) q.1 q.2 < (L / 2) ^ 2
  · exact contDiff_stepFn.contDiffAt.comp x (((contDiffAt_dist2 h).sub contDiffAt_const).div_const e)
  · have hc : Continuous fun y : ι → Fin d → ℝ => dist2 (toTor y : Tor L d ι) q.1 q.2 :=
      (continuous_dist2 q.1 q.2).comp continuous_toTor
    refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(hc.tendsto x).eventually (lt_mem_nhds (hL.trans_le (not_lt.1 h)))] with y hy
    exact cut_eq_one he hy.le

theorem hasDerivAt_cut [Fact (0 < L)] [DecidableEq ι] {rhc e : ℝ} (he : 0 < e)
    (hL : rhc ^ 2 + 2 * e < (L / 2) ^ 2) (q : ι × ι) (r : Tor L d ι) (k : ι) (c : Fin d) :
    HasDerivAt (fun t : ℝ => cut rhc e q (shiftPos k c t r))
      (deriv stepFn ((dist2 r q.1 q.2 - rhc ^ 2) / e) *
        ((∑ b, 2 * rep (r q.1 b - r q.2 b) * (dirR k c q.1 b - dirR k c q.2 b)) / e)) 0 := by
  by_cases h : dist2 r q.1 q.2 < (L / 2) ^ 2
  · have h1 := ((hasDerivAt_dist2 h k c).sub_const (rhc ^ 2)).div_const e
    refine HasDerivAt.comp (0 : ℝ) ?_ h1
    rw [shiftPos_zero]
    exact hasDerivAt_stepFn _
  · have hlt : rhc ^ 2 + 2 * e < dist2 r q.1 q.2 := hL.trans_le (not_lt.1 h)
    rw [deriv_stepFn_of_gt (by rw [lt_div_iff₀ he]; linarith), zero_mul]
    have hc : Continuous fun t : ℝ => dist2 (shiftPos k c t r) q.1 q.2 := by
      refine (continuous_dist2 q.1 q.2).comp ?_
      simp only [shiftPos_eq]
      exact ((continuous_unitT k c).comp (AddCircle.continuous_mk' L)).add continuous_const
    refine (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq ?_
    have h2 : rhc ^ 2 + 2 * e < dist2 (shiftPos k c 0 r) q.1 q.2 := by rwa [shiftPos_zero]
    filter_upwards [(hc.tendsto 0).eventually (lt_mem_nhds h2)] with t ht
    exact cut_eq_one he ht.le

variable [Fintype ι]

/-- The cutoff: the product over all ordered pairs of distinct particles. -/
def chi [DecidableEq ι] (rhc e : ℝ) (r : Tor L d ι) : ℝ := ∏ q ∈ (Finset.univ : Finset ι).offDiag, cut rhc e q r

variable [DecidableEq ι]

theorem chi_nonneg (rhc e : ℝ) (r : Tor L d ι) : 0 ≤ chi rhc e r :=
  Finset.prod_nonneg fun q _ => cut_nonneg rhc e q r

theorem chi_le_one (rhc e : ℝ) (r : Tor L d ι) : chi rhc e r ≤ 1 :=
  Finset.prod_le_one₀ (fun q _ => cut_nonneg rhc e q r) fun q _ => cut_le_one rhc e q r

theorem torC_chi [Fact (0 < L)] {rhc e : ℝ} (he : 0 < e) (hL : rhc ^ 2 + 2 * e < (L / 2) ^ 2) :
    TorC 1 Set.univ (chi rhc e : Tor L d ι → ℝ) := by
  intro x hx
  unfold chi
  exact contDiffAt_prod fun q _ => torC_cut he hL q x hx

/-- Near a point outside the hard-core domain the cutoff is zero. -/
theorem eventually_chi_eq_zero {rhc e : ℝ} (he : 0 < e) {r : Tor L d ι} (hr : r ∉ hardCoreDomain rhc) :
    ∀ᶠ r' in 𝓝 r, chi rhc e r' = 0 := by
  simp only [hardCoreDomain, Set.mem_ofPred_eq, not_forall, not_lt] at hr
  obtain ⟨i, j, hij, h⟩ := hr
  have h1 : dist2 r i j < rhc ^ 2 + e := by linarith
  filter_upwards [((continuous_dist2 i j).tendsto r).eventually (gt_mem_nhds h1)] with r' hr'
  exact Finset.prod_eq_zero (i := (i, j)) (by simpa using hij) (cut_eq_zero he hr'.le)

/-- On the hard-core domain the cutoff is eventually one. -/
theorem eventually_chi_eq_one {rhc : ℝ} {r : Tor L d ι} (hr : r ∈ hardCoreDomain rhc) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), chi rhc e r = 1 := by
  have h : ∀ q ∈ (Finset.univ : Finset ι).offDiag, ∀ᶠ e in 𝓝[>] (0 : ℝ), cut rhc e q r = 1 := by
    intro q hq
    have hq' : q.1 ≠ q.2 := by simpa using hq
    have h1 : 0 < (dist2 r q.1 q.2 - rhc ^ 2) / 2 := by
      have := hr q.1 q.2 hq'
      linarith
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds h1)] with e he he'
    exact cut_eq_one he (by linarith)
  filter_upwards [(eventually_all_finset _).2 h] with e he
  exact Finset.prod_eq_one he

/-- The derivative of the cutoff along a vector field is a sum over the pairs, and every term contains the normal part
of the field for that pair. -/
theorem sum_mul_dR_chi [Fact (0 < L)] {rhc e : ℝ} (he : 0 < e) (hL : rhc ^ 2 + 2 * e < (L / 2) ^ 2)
    (r : Tor L d ι) (U : ι → Fin d → ℝ) :
    ∑ k, ∑ c, U k c * dR k c (chi rhc e) r =
      ∑ q ∈ (Finset.univ : Finset ι).offDiag, (∏ q' ∈ (Finset.univ : Finset ι).offDiag.erase q, cut rhc e q' r) *
        (deriv stepFn ((dist2 r q.1 q.2 - rhc ^ 2) / e) * (2 * normalPart r q.1 q.2 U / e)) := by
  have h1 : ∀ k c, dR k c (chi rhc e) r = ∑ q ∈ (Finset.univ : Finset ι).offDiag,
      (∏ q' ∈ (Finset.univ : Finset ι).offDiag.erase q, cut rhc e q' r) *
        (deriv stepFn ((dist2 r q.1 q.2 - rhc ^ 2) / e) *
          ((∑ b, 2 * rep (r q.1 b - r q.2 b) * (dirR k c q.1 b - dirR k c q.2 b)) / e)) := by
    intro k c
    have h := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset ι).offDiag)
      (fun q _ => hasDerivAt_cut (rhc := rhc) he hL q r k c)
    have h' := h.deriv
    simp only [shiftPos_zero, smul_eq_mul] at h'
    exact h'
  have h2 : ∀ q : ι × ι, ∑ k, ∑ c, U k c *
      (∑ b, 2 * rep (r q.1 b - r q.2 b) * (dirR k c q.1 b - dirR k c q.2 b)) = 2 * normalPart r q.1 q.2 U := by
    intro q
    have h3 : ∀ k c, U k c * (∑ b, 2 * rep (r q.1 b - r q.2 b) * (dirR k c q.1 b - dirR k c q.2 b)) =
        ∑ b, 2 * rep (r q.1 b - r q.2 b) * (U k c * dirR k c q.1 b - U k c * dirR k c q.2 b) := by
      intro k c
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp only [h3]
    have h4 : ∀ k, ∑ c, ∑ b, 2 * rep (r q.1 b - r q.2 b) * (U k c * dirR k c q.1 b - U k c * dirR k c q.2 b) =
        ∑ b, 2 * rep (r q.1 b - r q.2 b) * (∑ c, U k c * dirR k c q.1 b - ∑ c, U k c * dirR k c q.2 b) := by
      intro k
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [h4]
    rw [Finset.sum_comm, normalPart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_dirR, sum_dirR]
    ring
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← h2 q]
  simp only [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end Cutoff

end NoneqMW.NoFlux
