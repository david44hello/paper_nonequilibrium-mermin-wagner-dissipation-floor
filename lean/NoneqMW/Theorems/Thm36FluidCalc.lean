-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Analysis.NoFlux
public import NoneqMW.Proofs.Equivariance

/-!
# Calculus in the positions and in the spins, and integrals over the spheres that depend on the positions
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace NoneqMW

/-! ## The covering map of the torus -/

section Cover

variable {L : ℝ} {d : ℕ} {ι : Type}

theorem toTor_surjective : Function.Surjective (toTor : (ι → Fin d → ℝ) → Tor L d ι) := by
  intro r
  choose x hx using fun i c => QuotientAddGroup.mk_surjective (r i c)
  exact ⟨x, by ext1 i; ext1 c; exact hx i c⟩

theorem continuous_toTor : Continuous (toTor : (ι → Fin d → ℝ) → Tor L d ι) :=
  continuous_pi fun i => continuous_pi fun c =>
    (AddCircle.continuous_mk' L).comp ((continuous_apply c).comp (continuous_apply i))

theorem isOpenMap_toTor [Finite ι] : IsOpenMap (toTor : (ι → Fin d → ℝ) → Tor L d ι) := by
  have h1 : IsOpenMap (fun x : ℝ => (x : AddCircle L)) := QuotientAddGroup.isOpenMap_coe
  have h2 : Function.Surjective (fun x : ℝ => (x : AddCircle L)) := QuotientAddGroup.mk_surjective
  have h3 : IsOpenMap (Pi.map fun _ : Fin d => fun x : ℝ => (x : AddCircle L)) :=
    IsOpenMap.piMap (fun _ => h1) (Eventually.of_forall fun _ => h2)
  have h4 : Function.Surjective (Pi.map fun _ : Fin d => fun x : ℝ => (x : AddCircle L)) :=
    Function.Surjective.piMap fun _ => h2
  exact IsOpenMap.piMap (f := fun _ : ι => Pi.map fun _ : Fin d => fun x : ℝ => (x : AddCircle L))
    (fun _ => h3) (Eventually.of_forall fun _ => h4)

variable [DecidableEq ι]

theorem shiftPos_toTor (i : ι) (c : Fin d) (t : ℝ) (x : ι → Fin d → ℝ) :
    shiftPos i c t (toTor x : Tor L d ι) = toTor (x + t • (Pi.single i (Pi.single c (1 : ℝ)) : ι → Fin d → ℝ)) := by
  ext i' c'
  by_cases h : i' = i
  · subst h
    by_cases h' : c' = c
    · subst h'; simp [shiftPos, toTor]
    · simp [shiftPos, toTor, h']
  · simp [shiftPos, toTor, h]

theorem shiftPos_zero (i : ι) (c : Fin d) (r : Tor L d ι) : shiftPos i c 0 r = r := by
  simp [shiftPos]

end Cover

/-! ## Partial derivatives in the positions -/

section Partial

variable {L : ℝ} {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Set (Tor L d ι)}

theorem TorC.of_le {n m : ℕ} {f : Tor L d ι → ℝ} (hf : TorC n Ω f) (h : m ≤ n) : TorC m Ω f :=
  fun x hx => (hf x hx).of_le (by exact_mod_cast h)

theorem torC_const (n : ℕ) (b : ℝ) : TorC n Ω fun _ => b := fun _ _ => contDiffAt_const

theorem TorC.comp {n : ℕ} {f : Tor L d ι → ℝ} (hf : TorC n Ω f) {g : ℝ → ℝ} (hg : ∀ r ∈ Ω, ContDiffAt ℝ n g (f r)) :
    TorC n Ω fun r => g (f r) := fun x hx => (hg _ hx).comp x (hf x hx)

theorem hasDerivAt_line (i : ι) (c : Fin d) {f : Tor L d ι → ℝ} {x : ι → Fin d → ℝ}
    {f' : (ι → Fin d → ℝ) →L[ℝ] ℝ} (hf : HasFDerivAt (fun y => f (toTor y)) f' x) :
    HasDerivAt (fun t => f (shiftPos i c t (toTor x))) (f' (Pi.single i (Pi.single c 1))) 0 := by
  simp only [shiftPos_toTor]
  have h1 : HasDerivAt (fun t : ℝ => x + t • (Pi.single i (Pi.single c (1 : ℝ)) : ι → Fin d → ℝ))
      (Pi.single i (Pi.single c (1 : ℝ))) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (Pi.single c (1 : ℝ)) : ι → Fin d → ℝ)).const_add x
  have h2 : HasFDerivAt (fun y => f (toTor y)) f'
      (x + (0 : ℝ) • (Pi.single i (Pi.single c (1 : ℝ)) : ι → Fin d → ℝ)) := by simpa using hf
  exact h2.comp_hasDerivAt 0 h1

theorem dR_of_hasFDerivAt (i : ι) (c : Fin d) {f : Tor L d ι → ℝ} {x : ι → Fin d → ℝ}
    {f' : (ι → Fin d → ℝ) →L[ℝ] ℝ} (hf : HasFDerivAt (fun y => f (toTor y)) f' x) :
    dR i c f (toTor x) = f' (Pi.single i (Pi.single c 1)) := (hasDerivAt_line i c hf).deriv

theorem hasDerivAt_dR (i : ι) (c : Fin d) {f : Tor L d ι → ℝ} (hf : TorC 1 Ω f) {r : Tor L d ι} (hr : r ∈ Ω) :
    HasDerivAt (fun t => f (shiftPos i c t r)) (dR i c f r) 0 := by
  obtain ⟨x, rfl⟩ := toTor_surjective r
  have h := ((hf x hr).differentiableAt (by simp)).hasFDerivAt
  rw [dR_of_hasFDerivAt i c h]
  exact hasDerivAt_line i c h

/-- The chain rule. -/
theorem dR_comp (i : ι) (c : Fin d) {f : Tor L d ι → ℝ} (hf : TorC 1 Ω f) {r : Tor L d ι} (hr : r ∈ Ω) {g : ℝ → ℝ}
    {g' : ℝ} (hg : HasDerivAt g g' (f r)) : dR i c (fun r => g (f r)) r = g' * dR i c f r := by
  have h := hasDerivAt_dR i c hf hr
  have hg' : HasDerivAt g g' (f (shiftPos i c 0 r)) := by rwa [shiftPos_zero]
  exact (hg'.comp (0 : ℝ) h).deriv

theorem dR_log (i : ι) (c : Fin d) {f : Tor L d ι → ℝ} (hf : TorC 1 Ω f) {r : Tor L d ι} (hr : r ∈ Ω) (h0 : f r ≠ 0) :
    dR i c (fun r => Real.log (f r)) r = dR i c f r / f r := by
  rw [dR_comp i c hf hr (Real.hasDerivAt_log h0)]; ring

/-- The derivative of the logarithm of a density that is divided by the product of a density and a constant. -/
theorem dR_log_div (i : ι) (c : Fin d) {f g : Tor L d ι → ℝ} (hf : TorC 1 Ω f) (hg : TorC 1 Ω g) {r : Tor L d ι}
    (hr : r ∈ Ω) (h0 : f r ≠ 0) (h1 : g r ≠ 0) {b : ℝ} (hb : b ≠ 0) :
    dR i c (fun r => Real.log (f r / (g r * b))) r =
      dR i c (fun r => Real.log (f r)) r - dR i c (fun r => Real.log (g r)) r := by
  have h2 := hasDerivAt_dR i c hf hr
  have h3 := (hasDerivAt_dR i c hg hr).mul_const b
  have h4 := (h2.div h3 (by rw [shiftPos_zero]; exact mul_ne_zero h1 hb)).log
    (by simpa only [Pi.div_apply, shiftPos_zero] using div_ne_zero h0 (mul_ne_zero h1 hb))
  rw [dR_log i c hf hr h0, dR_log i c hg hr h1]
  refine h4.deriv.trans ?_
  simp only [Pi.div_apply, shiftPos_zero]
  field_simp

theorem continuousAt_of_toTor {G : Type} [TopologicalSpace G] {f : Tor L d ι → G} {x : ι → Fin d → ℝ}
    (hf : ContinuousAt (fun y => f (toTor y)) x) : ContinuousAt f (toTor x) := by
  have h : Tendsto f (map toTor (𝓝 x)) (𝓝 (f (toTor x))) := tendsto_map'_iff.2 hf
  exact h.mono_left (isOpenMap_toTor.nhds_le x)

theorem TorC.continuousOn {n : ℕ} {f : Tor L d ι → ℝ} (hf : TorC n Ω f) : ContinuousOn f Ω := by
  intro r hr
  obtain ⟨x, rfl⟩ := toTor_surjective r
  exact (continuousAt_of_toTor (hf x hr).continuousAt).continuousWithinAt

theorem continuousOn_dR (i : ι) (c : Fin d) (hΩ : IsOpen Ω) {f : Tor L d ι → ℝ} (hf : TorC 1 Ω f) :
    ContinuousOn (dR i c f) Ω := by
  intro r hr
  obtain ⟨x, rfl⟩ := toTor_surjective r
  refine (continuousAt_of_toTor ?_).continuousWithinAt
  have h1 : ContinuousAt (fderiv ℝ fun y : ι → Fin d → ℝ => f (toTor y)) x :=
    ((hf x hr).fderiv_right (m := 0) (by simp)).continuousAt
  refine (h1.clm_apply (continuousAt_const (y := (Pi.single i (Pi.single c 1) : ι → Fin d → ℝ)))).congr ?_
  filter_upwards [(hΩ.preimage continuous_toTor).mem_nhds hr] with y hy
  exact (dR_of_hasFDerivAt i c ((hf y hy).differentiableAt (by simp)).hasFDerivAt).symm

end Partial

/-! ## Functions of the spins and the positions -/

section Joint

variable {p : ℕ} {L : ℝ} {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Set (Tor L d ι)}

theorem JointC.of_le {n m : ℕ} {f : Conf p ι × Tor L d ι → ℝ} (hf : JointC n Ω f) (h : m ≤ n) : JointC m Ω f :=
  fun s x hs hx => (hf s x hs hx).of_le (by exact_mod_cast h)

/-- The extension of a function on spins and positions that is constant along rays. -/
def ext0 (f : Conf p ι × Tor L d ι → ℝ) (y : Conf p ι × (ι → Fin d → ℝ)) : ℝ :=
  f (fun i => NormedSpace.normalize (y.1 i), toTor y.2)

theorem ext0_eq (f : Conf p ι × Tor L d ι → ℝ) {s : Conf p ι} (hs : OnSph s) (x : ι → Fin d → ℝ) :
    ext0 f (s, x) = f (s, toTor x) := by
  simp only [ext0, onSph_normalize hs]

theorem JointC.contDiffAt {n : ℕ} {f : Conf p ι × Tor L d ι → ℝ} (hf : JointC n Ω f) {s : Conf p ι} (hs : OnSph s)
    {x : ι → Fin d → ℝ} (hx : toTor x ∈ Ω) : ContDiffAt ℝ n (ext0 f) (s, x) := hf s x hs hx

theorem JointC.torC {n : ℕ} {f : Conf p ι × Tor L d ι → ℝ} (hf : JointC n Ω f) {s : Conf p ι} (hs : OnSph s) :
    TorC n Ω fun r => f (s, r) := by
  intro x hx
  have h : ContDiffAt ℝ n (fun y : ι → Fin d → ℝ => (s, y)) x := contDiffAt_const.prodMk contDiffAt_id
  refine ((hf.contDiffAt hs hx).comp x h).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  exact (ext0_eq f hs y).symm

theorem JointC.sphC {n : ℕ} {f : Conf p ι × Tor L d ι → ℝ} (hf : JointC n Ω f) {r : Tor L d ι} (hr : r ∈ Ω) :
    SphC n fun s => f (s, r) := by
  intro s hs
  obtain ⟨x, rfl⟩ := toTor_surjective r
  have h : ContDiffAt ℝ n (fun y : Conf p ι => (y, x)) s := contDiffAt_id.prodMk contDiffAt_const
  have h1 : ContDiffAt ℝ n (ext0 f ∘ fun y : Conf p ι => (y, x)) s :=
    ContDiffAt.comp (g := ext0 f) (f := fun y : Conf p ι => (y, x)) s (hf.contDiffAt hs hr) h
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)

/-- The derivative of the extension in the positions. -/
def dpos (f : Conf p ι × Tor L d ι → ℝ) (y : Conf p ι × (ι → Fin d → ℝ)) : (ι → Fin d → ℝ) →L[ℝ] ℝ :=
  (fderiv ℝ (ext0 f) y).comp (ContinuousLinearMap.inr ℝ (Conf p ι) (ι → Fin d → ℝ))

theorem hasFDerivAt_slice {f : Conf p ι × Tor L d ι → ℝ} (hf : JointC 1 Ω f) {s : Conf p ι} (hs : OnSph s)
    {x : ι → Fin d → ℝ} (hx : toTor x ∈ Ω) : HasFDerivAt (fun y => f (s, toTor y)) (dpos f (s, x)) x := by
  have h1 := ((hf.contDiffAt hs hx).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : ι → Fin d → ℝ => (s, y)) (ContinuousLinearMap.inr ℝ (Conf p ι) (ι → Fin d → ℝ)) x :=
    hasFDerivAt_prodMk_right s x
  refine (h1.comp x h2).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  exact (ext0_eq f hs y).symm

theorem continuousAt_dpos {f : Conf p ι × Tor L d ι → ℝ} (hf : JointC 1 Ω f) {s : Conf p ι} (hs : OnSph s)
    {x : ι → Fin d → ℝ} (hx : toTor x ∈ Ω) : ContinuousAt (dpos f) (s, x) := by
  have h1 : ContinuousAt (fderiv ℝ (ext0 f)) (s, x) :=
    ((hf.contDiffAt hs hx).fderiv_right (m := 0) (by simp)).continuousAt
  exact h1.clm_comp continuousAt_const

theorem dR_slice {f : Conf p ι × Tor L d ι → ℝ} (hf : JointC 1 Ω f) {s : Conf p ι} (hs : OnSph s)
    {x : ι → Fin d → ℝ} (hx : toTor x ∈ Ω) (i : ι) (c : Fin d) :
    dR i c (fun r => f (s, r)) (toTor x) = dpos f (s, x) (Pi.single i (Pi.single c 1)) :=
  dR_of_hasFDerivAt i c (hasFDerivAt_slice hf hs hx)

theorem isOpenMap_id_toTor : IsOpenMap (Prod.map id toTor : Conf p ι × (ι → Fin d → ℝ) → Conf p ι × Tor L d ι) :=
  IsOpenMap.id.prodMap isOpenMap_toTor

theorem JointC.continuousOn {n : ℕ} {f : Conf p ι × Tor L d ι → ℝ} (hf : JointC n Ω f) :
    ContinuousOn f {q | OnSph q.1 ∧ q.2 ∈ Ω} := by
  rintro ⟨s, r⟩ ⟨hs, hr⟩
  obtain ⟨x, rfl⟩ := toTor_surjective r
  have h1 : ContinuousAt (fun q : Conf p ι × Tor L d ι => f (fun i => NormedSpace.normalize (q.1 i), q.2))
      (s, toTor x) := by
    have h2 := (hf.contDiffAt hs hr).continuousAt
    have h : Tendsto (fun q : Conf p ι × Tor L d ι => f (fun i => NormedSpace.normalize (q.1 i), q.2))
        (map (Prod.map id toTor) (𝓝 (s, x))) (𝓝 (ext0 f (s, x))) := tendsto_map'_iff.2 h2
    exact h.mono_left (isOpenMap_id_toTor.nhds_le (s, x))
  refine h1.continuousWithinAt.congr (fun q hq => ?_) ?_
  · simp only [onSph_normalize hq.1]
  · simp only [onSph_normalize hs]

/-- The map `s ↦ ∂f/∂r_{i,c}(s, r)` is continuous on the spheres. -/
theorem continuousOn_dR_slice {f : Conf p ι × Tor L d ι → ℝ} (hf : JointC 1 Ω f) {r : Tor L d ι} (hr : r ∈ Ω) (i : ι)
    (c : Fin d) : ContinuousOn (fun s => dR i c (fun r' => f (s, r')) r) {s | OnSph s} := by
  obtain ⟨x, rfl⟩ := toTor_surjective r
  intro s hs
  have h1 : ContinuousAt (fun s : Conf p ι => dpos f (s, x)) s :=
    (continuousAt_dpos hf hs hr).comp (f := fun s : Conf p ι => (s, x)) (by fun_prop)
  refine ((h1.clm_apply (continuousAt_const (y := (Pi.single i (Pi.single c 1) :
    ι → Fin d → ℝ)))).continuousWithinAt (s := {s | OnSph s})).congr (fun s' hs' => ?_) ?_
  · exact dR_slice hf hs' hr i c
  · exact dR_slice hf hs hr i c

/-- **Differentiation under the integral over the spheres.** -/
theorem integral_slice (hΩ : IsOpen Ω) {f : Conf p ι × Tor L d ι → ℝ} (hf : JointC 1 Ω f) :
    TorC 1 Ω (fun r => ∫ s, f (s, r) ∂(sphPi p ι)) ∧ ∀ r ∈ Ω, ∀ i c,
      dR i c (fun r => ∫ s, f (s, r) ∂(sphPi p ι)) r = ∫ s, dR i c (fun r' => f (s, r')) r ∂(sphPi p ι) := by
  have hV : IsOpen (toTor ⁻¹' Ω : Set (ι → Fin d → ℝ)) := hΩ.preimage continuous_toTor
  have hslice : ∀ x : ι → Fin d → ℝ, toTor x ∈ Ω → ContinuousOn (fun s : Conf p ι => dpos f (s, x)) {s | OnSph s} :=
    fun x hx s hs => ((continuousAt_dpos hf hs hx).comp (f := fun s : Conf p ι => (s, x))
      (by fun_prop)).continuousWithinAt
  have hloc : ∀ x : ι → Fin d → ℝ, toTor x ∈ Ω → ∃ u ∈ 𝓝 x, (∀ y ∈ u, toTor y ∈ Ω) ∧ ∃ C : ℝ, ∀ y ∈ u,
      ∀ s : Conf p ι, OnSph s → ‖dpos f (s, y)‖ ≤ C := by
    intro x hx
    obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hx)
    have hK : IsCompact ({s : Conf p ι | OnSph s} ×ˢ Metric.closedBall x ε) :=
      isCompact_onSph.prod (isCompact_closedBall x ε)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := dpos f) (fun q hq =>
      (continuousAt_dpos hf (s := q.1) (x := q.2) hq.1 (hsub hq.2)).continuousWithinAt)
    exact ⟨_, Metric.closedBall_mem_nhds x hε, fun y hy => hsub hy, C, fun y hy s hs => hC (s, y) ⟨hs, hy⟩⟩
  have hder : ∀ x : ι → Fin d → ℝ, toTor x ∈ Ω → HasFDerivAt (fun y => ∫ s, f (s, toTor y) ∂(sphPi p ι))
      (∫ s, dpos f (s, x) ∂(sphPi p ι)) x := by
    intro x hx
    obtain ⟨u, hu, hu1, C, hC⟩ := hloc x hx
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun y s => f (s, toTor y))
      (F' := fun y s => dpos f (s, y)) (bound := fun _ => C) (s := u) hu ?_ ?_ ?_ ?_ (integrable_const C) ?_
    · filter_upwards [hu] with y hy
      exact (integrable_of_continuousOn (continuousOn_of_sphC (hf.sphC (hu1 y hy)))).aestronglyMeasurable
    · exact integrable_of_continuousOn (continuousOn_of_sphC (hf.sphC hx))
    · exact (integrable_of_continuousOn (hslice x hx)).aestronglyMeasurable
    · filter_upwards [ae_onSph] with s hs y hy using hC y hy s hs
    · filter_upwards [ae_onSph] with s hs y hy using hasFDerivAt_slice hf hs (hu1 y hy)
  constructor
  · intro x hx
    obtain ⟨u, hu, hu1, C, hC⟩ := hloc x hx
    refine contDiffAt_one_iff.2 ⟨fun y => ∫ s, dpos f (s, y) ∂(sphPi p ι), u, hu, ?_, fun y hy => hder y (hu1 y hy)⟩
    refine continuousOn_of_dominated (bound := fun _ => C)
      (fun y hy => (integrable_of_continuousOn (hslice y (hu1 y hy))).aestronglyMeasurable) (fun y hy => ?_)
      (integrable_const C) ?_
    · filter_upwards [ae_onSph] with s hs using hC y hy s hs
    · filter_upwards [ae_onSph] with s hs y hy
      exact ((continuousAt_dpos hf hs (hu1 y hy)).comp (f := fun y : ι → Fin d → ℝ => (s, y))
        (by fun_prop)).continuousWithinAt
  · intro r hr i c
    obtain ⟨x, rfl⟩ := toTor_surjective r
    rw [dR_of_hasFDerivAt i c (hder x hr), ContinuousLinearMap.integral_apply (integrable_of_continuousOn (hslice x hr))]
    refine integral_congr_ae ?_
    filter_upwards [ae_onSph] with s hs
    exact (dR_slice hf hs hr i c).symm

end Joint

/-! ## The Killing derivative of a `C²` function -/

section Killing

variable {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem contDiffAt_normalize {n : ℕ} {s : Conf p ι} (hs : OnSph s) :
    ContDiffAt ℝ n (fun y : Conf p ι => fun i => NormedSpace.normalize (y i)) s := by
  refine contDiffAt_pi.2 fun i => ?_
  have h1 : ContDiffAt ℝ n (fun y : Conf p ι => y i) s :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E p) i).contDiff.contDiffAt
  have hne : s i ≠ 0 := fun h => by have := hs i; simp [h] at this
  exact ((h1.norm ℝ hne).inv (by simpa using hne)).smul h1

theorem eventually_onSph_normalize {s : Conf p ι} (hs : OnSph s) :
    ∀ᶠ y in 𝓝 s, OnSph fun i => NormedSpace.normalize (y i) := by
  have h : ∀ i, ∀ᶠ y : Conf p ι in 𝓝 s, y i ≠ 0 := fun i =>
    (continuous_apply i).continuousAt.eventually_ne (fun h => by have := hs i; simp [h] at this)
  filter_upwards [eventually_all.2 h] with y hy i
  exact NormedSpace.norm_normalize_eq_one_iff.2 (hy i)

theorem contDiff_kill {n : ℕ} (a : Fin (p + 1)) : ContDiff ℝ n (kill a : E p → E p) := by
  have h : ∀ c : Fin (p + 2), ContDiff ℝ n fun s : E p => s c := fun c => (EuclideanSpace.proj c : E p →L[ℝ] ℝ).contDiff
  unfold kill
  exact ((h 0).smul contDiff_const).sub ((h a.succ).smul contDiff_const)

theorem SphC.Lk {f : Conf p ι → ℝ} (hf : SphC 2 f) (j : ι) (a : Fin (p + 1)) : SphC 1 (Lk j a f) := by
  intro s hs
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (rad f)) ((fun y : Conf p ι => fun i => NormedSpace.normalize (y i)) s) := by
    simp only [onSph_normalize hs]
    exact (hf s hs).fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fun y : Conf p ι => fun i => NormedSpace.normalize (y i)) s := by
    exact_mod_cast contDiffAt_normalize (n := 1) hs
  have h3 : ContDiffAt ℝ 1 (fun y : Conf p ι => (Pi.single j (kill a (NormedSpace.normalize (y j))) : Conf p ι)) s := by
    have h4 := (contDiffAt_pi.1 h2 j)
    have h5 : ContDiff ℝ 1 (kill a : E p → E p) := by exact_mod_cast contDiff_kill (n := 1) a
    exact (ContinuousLinearMap.single ℝ (fun _ : ι => E p) j).contDiff.contDiffAt.comp s (h5.contDiffAt.comp s h4)
  refine ContDiffAt.congr_of_eventuallyEq ((h1.comp s h2).clm_apply h3) ?_
  filter_upwards [eventually_onSph_normalize hs] with y hy
  exact Lk_eq_fderiv (hf.of_le (by norm_num)) hy j a

end Killing

end NoneqMW
