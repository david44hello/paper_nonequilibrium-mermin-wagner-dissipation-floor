-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Defs
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Calculus on the torus in real coordinates

The coordinate map from `ℝ`-valued configurations to the torus is an open quotient map. Hence continuity on the torus
can be checked in real coordinates, and the partial derivatives `dR` are ordinary directional derivatives. The integral over
the torus of a partial derivative of a continuously differentiable function is zero.
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace NoneqMW.NoFlux

section Coordinates

variable {L : ℝ} {d : ℕ} {ι : Type}

theorem isOpenQuotientMap_toTor : IsOpenQuotientMap (toTor : (ι → Fin d → ℝ) → Tor L d ι) :=
  IsOpenQuotientMap.piMap fun _ => IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

theorem continuous_toTor : Continuous (toTor : (ι → Fin d → ℝ) → Tor L d ι) :=
  isOpenQuotientMap_toTor.continuous

/-- The unit vector of the real coordinate `(i, c)`. -/
def dirR [DecidableEq ι] (i : ι) (c : Fin d) : ι → Fin d → ℝ := Pi.single i (Pi.single c 1)

theorem toTor_add_smul [DecidableEq ι] (x : ι → Fin d → ℝ) (i : ι) (c : Fin d) (t : ℝ) :
    (toTor (x + t • dirR i c) : Tor L d ι) = shiftPos i c t (toTor x) := by
  funext k e
  by_cases hk : k = i
  · subst hk
    by_cases he : e = c
    · subst he
      simp [toTor, shiftPos, dirR]
    · simp [toTor, shiftPos, dirR, he]
  · simp [toTor, shiftPos, dirR, hk]

/-- The point of the torus whose only nonzero coordinate is `(i, c)`. -/
def unitT [DecidableEq ι] (i : ι) (c : Fin d) (t : AddCircle L) : Tor L d ι := Pi.single i (Pi.single c t)

theorem shiftPos_eq [DecidableEq ι] (i : ι) (c : Fin d) (t : ℝ) (r : Tor L d ι) :
    shiftPos i c t r = unitT i c (t : AddCircle L) + r := add_comm _ _

theorem unitT_apply_self [DecidableEq ι] (i : ι) (c : Fin d) (t : AddCircle L) : unitT i c t i c = t := by
  simp [unitT]

theorem unitT_apply_of_ne [DecidableEq ι] {i k : ι} (h : k ≠ i) (c : Fin d) (t : AddCircle L) :
    unitT i c t k = 0 := by
  simp [unitT, h]

theorem unitT_apply_of_ne' [DecidableEq ι] (i : ι) {c e : Fin d} (h : e ≠ c) (t : AddCircle L) :
    unitT i c t i e = 0 := by
  simp [unitT, h]

theorem continuous_unitT [DecidableEq ι] (i : ι) (c : Fin d) :
    Continuous (unitT i c : AddCircle L → Tor L d ι) :=
  (continuous_single (A := fun _ => Fin d → AddCircle L) i).comp (continuous_single (A := fun _ => AddCircle L) c)

theorem shiftPos_apply [DecidableEq ι] (i : ι) (c : Fin d) (t : ℝ) (r : Tor L d ι) (k : ι) (e : Fin d) :
    shiftPos i c t r k e = r k e + ((t * dirR i c k e : ℝ) : AddCircle L) := by
  by_cases hk : k = i
  · subst hk
    by_cases he : e = c
    · subst he
      simp [shiftPos, dirR]
    · simp [shiftPos, dirR, he]
  · simp [shiftPos, dirR, hk]

@[simp] theorem shiftPos_zero [DecidableEq ι] (i : ι) (c : Fin d) (r : Tor L d ι) : shiftPos i c 0 r = r := by
  simp [shiftPos]

theorem shiftPos_shiftPos [DecidableEq ι] (i : ι) (c : Fin d) (s t : ℝ) (r : Tor L d ι) :
    shiftPos i c s (shiftPos i c t r) = shiftPos i c (s + t) r := by
  funext k e
  simp only [shiftPos_apply, add_mul, AddCircle.coe_add]
  abel

theorem sum_dirR [Fintype ι] [DecidableEq ι] (U : ι → Fin d → ℝ) (k : ι) (e : Fin d) :
    ∑ i, ∑ c, U i c * dirR i c k e = U k e := by
  rw [Finset.sum_eq_single k, Finset.sum_eq_single e]
  · simp [dirR]
  · intro c _ hc
    simp [dirR, hc.symm]
  · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun c _ => ?_
    simp [dirR, hi.symm]
  · simp

variable [Fintype ι]

theorem _root_.NoneqMW.TorC.mono {n : ℕ} {Ω Ω' : Set (Tor L d ι)} {f : Tor L d ι → ℝ} (hf : TorC n Ω f) (h : Ω' ⊆ Ω) :
    TorC n Ω' f := fun x hx => hf x (h hx)

theorem _root_.NoneqMW.TorC.mul {n : ℕ} {Ω : Set (Tor L d ι)} {f g : Tor L d ι → ℝ} (hf : TorC n Ω f)
    (hg : TorC n Ω g) : TorC n Ω fun r => f r * g r := fun x hx => (hf x hx).mul (hg x hx)

theorem _root_.NoneqMW.TorC.continuous {n : ℕ} {f : Tor L d ι → ℝ} (hf : TorC n Set.univ f) : Continuous f := by
  rw [← isOpenQuotientMap_toTor.continuous_comp_iff]
  exact continuous_iff_continuousAt.2 fun x => (hf x (Set.mem_univ _)).continuousAt

variable [DecidableEq ι]

theorem hasDerivAt_toTor_line {Ω : Set (Tor L d ι)} {f : Tor L d ι → ℝ} (hf : TorC 1 Ω f) {x : ι → Fin d → ℝ}
    (hx : toTor x ∈ Ω) (i : ι) (c : Fin d) :
    HasDerivAt (fun t : ℝ => f (shiftPos i c t (toTor x)))
      (fderiv ℝ (fun y : ι → Fin d → ℝ => f (toTor y)) x (dirR i c)) 0 := by
  have h1 : DifferentiableAt ℝ (fun y : ι → Fin d → ℝ => f (toTor y)) x :=
    (hf x hx).differentiableAt (by norm_num)
  have h2 : HasDerivAt (fun t : ℝ => x + t • dirR i c) (dirR i c) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (dirR i c)).const_add x
  have h3 : HasFDerivAt (fun y : ι → Fin d → ℝ => f (toTor y))
      (fderiv ℝ (fun y : ι → Fin d → ℝ => f (toTor y)) x) (x + (0 : ℝ) • dirR i c) := by
    simpa using h1.hasFDerivAt
  have h4 := h3.comp_hasDerivAt (0 : ℝ) h2
  refine h4.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp [toTor_add_smul]

theorem dR_toTor {Ω : Set (Tor L d ι)} {f : Tor L d ι → ℝ} (hf : TorC 1 Ω f) {x : ι → Fin d → ℝ}
    (hx : toTor x ∈ Ω) (i : ι) (c : Fin d) :
    dR i c f (toTor x) = fderiv ℝ (fun y : ι → Fin d → ℝ => f (toTor y)) x (dirR i c) :=
  (hasDerivAt_toTor_line hf hx i c).deriv

theorem _root_.NoneqMW.TorC.hasDerivAt {Ω : Set (Tor L d ι)} {f : Tor L d ι → ℝ} (hf : TorC 1 Ω f)
    {r : Tor L d ι} (hr : r ∈ Ω) (i : ι) (c : Fin d) : HasDerivAt (fun t : ℝ => f (shiftPos i c t r)) (dR i c f r) 0 := by
  obtain ⟨x, rfl⟩ := isOpenQuotientMap_toTor.surjective r
  rw [dR_toTor hf hr]
  exact hasDerivAt_toTor_line hf hr i c

/-- The product rule for the partial derivatives. -/
theorem _root_.NoneqMW.TorC.dR_mul {Ω : Set (Tor L d ι)} {f g : Tor L d ι → ℝ} (hf : TorC 1 Ω f) (hg : TorC 1 Ω g)
    {r : Tor L d ι} (hr : r ∈ Ω) (i : ι) (c : Fin d) :
    dR i c (fun r => f r * g r) r = g r * dR i c f r + f r * dR i c g r := by
  have h := ((hf.hasDerivAt hr i c).fun_mul (hg.hasDerivAt hr i c)).deriv
  simp only [shiftPos_zero] at h
  rw [dR, h]
  ring

theorem _root_.NoneqMW.TorC.hasDerivAt_shift {f : Tor L d ι → ℝ} (hf : TorC 1 Set.univ f) (r : Tor L d ι) (i : ι)
    (c : Fin d) (t : ℝ) : HasDerivAt (fun t : ℝ => f (shiftPos i c t r)) (dR i c f (shiftPos i c t r)) t := by
  have h := hf.hasDerivAt (Set.mem_univ (shiftPos i c t r)) i c
  rw [← sub_self t] at h
  have h' := h.comp_sub_const t t
  simpa [shiftPos_shiftPos] using h'

theorem _root_.NoneqMW.TorC.continuous_dR {f : Tor L d ι → ℝ} (hf : TorC 1 Set.univ f) (i : ι) (c : Fin d) :
    Continuous (dR i c f) := by
  rw [← isOpenQuotientMap_toTor.continuous_comp_iff]
  have h1 : ContDiff ℝ 1 (fun y : ι → Fin d → ℝ => f (toTor y)) :=
    contDiff_iff_contDiffAt.2 fun x => by simpa using hf x (Set.mem_univ _)
  have h2 : Continuous fun x => fderiv ℝ (fun y : ι → Fin d → ℝ => f (toTor y)) x (dirR i c) :=
    (h1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  refine h2.congr fun x => ?_
  exact (dR_toTor hf (Set.mem_univ _) i c).symm

end Coordinates

section Integral

variable {L : ℝ} [Fact (0 < L)] {d : ℕ} {ι : Type} [Fintype ι]

instance borelSpace_tor : BorelSpace (Tor L d ι) := Pi.borelSpace

instance isAddLeftInvariant_tor : (volume : Measure (Tor L d ι)).IsAddLeftInvariant :=
  Measure.pi.isAddLeftInvariant fun _ => (volume : Measure (Fin d → AddCircle L))

theorem integrable_of_continuous {f : Tor L d ι → ℝ} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The integral over the torus of a partial derivative is zero. -/
theorem integral_dR_eq_zero [DecidableEq ι] {f : Tor L d ι → ℝ} (hf : TorC 1 Set.univ f) (i : ι) (c : Fin d) :
    ∫ r, dR i c f r = 0 := by
  have hc := hf.continuous
  have hd := hf.continuous_dR i c
  have hs : ∀ t : ℝ, Continuous (shiftPos i c t : Tor L d ι → Tor L d ι) := fun t =>
    continuous_id.add continuous_const
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hd.continuousOn
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (Tor L d ι)))
    (s := Set.univ) (x₀ := (0 : ℝ)) (F := fun t r => f (shiftPos i c t r))
    (F' := fun t r => dR i c f (shiftPos i c t r)) (bound := fun _ => M) univ_mem
    (Eventually.of_forall fun t => (hc.comp (hs t)).aestronglyMeasurable)
    (integrable_of_continuous (hc.comp (hs 0))) (hd.comp (hs 0)).aestronglyMeasurable
    (Eventually.of_forall fun r t _ => hM _ (Set.mem_univ _)) (integrable_const M)
    (Eventually.of_forall fun r t _ => hf.hasDerivAt_shift r i c t)
  have hinv : ∀ t : ℝ, ∫ r, f (shiftPos i c t r) = ∫ r, f r := fun t => by
    simp only [shiftPos_eq]
    exact integral_add_left_eq_self f (unitT i c (t : AddCircle L))
  have h2 := key.2
  simp only [hinv, shiftPos_zero] at h2
  exact h2.unique (hasDerivAt_const _ _)

end Integral

end NoneqMW.NoFlux
