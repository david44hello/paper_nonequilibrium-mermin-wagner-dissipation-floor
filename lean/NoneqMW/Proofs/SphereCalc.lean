-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Proofs.Sphere
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic.GCongr

/-!
# Calculus rules for the Killing derivatives
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace NoneqMW

variable {p : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι]

/-! ## Smooth functions on the product of spheres -/

theorem SphC.of_le {r r' : ℕ} {f : Conf p ι → ℝ} (hf : SphC r f) (h : r' ≤ r) : SphC r' f :=
  fun s hs => (hf s hs).of_le (by exact_mod_cast h)

theorem sphC_const (r : ℕ) (c : ℝ) : SphC r (fun _ : Conf p ι => c) := fun _ _ => contDiffAt_const

theorem SphC.add {r : ℕ} {f g : Conf p ι → ℝ} (hf : SphC r f) (hg : SphC r g) : SphC r (fun s => f s + g s) :=
  fun s hs => (hf s hs).add (hg s hs)

theorem SphC.sub {r : ℕ} {f g : Conf p ι → ℝ} (hf : SphC r f) (hg : SphC r g) : SphC r (fun s => f s - g s) :=
  fun s hs => (hf s hs).sub (hg s hs)

theorem SphC.mul {r : ℕ} {f g : Conf p ι → ℝ} (hf : SphC r f) (hg : SphC r g) : SphC r (fun s => f s * g s) :=
  fun s hs => (hf s hs).mul (hg s hs)

theorem SphC.const_mul {r : ℕ} {f : Conf p ι → ℝ} (hf : SphC r f) (c : ℝ) : SphC r (fun s => c * f s) :=
  (sphC_const r c).mul hf

theorem SphC.sum {r : ℕ} {β : Type} (t : Finset β) {f : β → Conf p ι → ℝ} (hf : ∀ b ∈ t, SphC r (f b)) :
    SphC r (fun s => ∑ b ∈ t, f b s) := by
  intro s hs
  exact ContDiffAt.sum fun b hb => hf b hb s hs

theorem onSph_normalize {s : Conf p ι} (hs : OnSph s) : (fun i => NormedSpace.normalize (s i)) = s := by
  ext1 i; simp [NormedSpace.normalize, hs i]

theorem SphC.log {r : ℕ} {f : Conf p ι → ℝ} (hf : SphC r f) (h0 : ∀ s, OnSph s → 0 < f s) :
    SphC r (fun s => Real.log (f s)) := by
  intro s hs
  refine ContDiffAt.log (hf s hs) ?_
  change rad f s ≠ 0
  rw [rad_eq hs]
  exact (h0 s hs).ne'

theorem sphC_coord (r : ℕ) (i : ι) (c : Fin (p + 2)) : SphC r (fun s : Conf p ι => s i c) := by
  intro s hs
  have h1 : ContDiffAt ℝ r (fun s : Conf p ι => s i) s :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E p) i).contDiff.contDiffAt
  have hne : s i ≠ 0 := fun h => by have := hs i; simp [h] at this
  have h2 : ContDiffAt ℝ r (fun s : Conf p ι => ‖s i‖⁻¹ • s i) s := ((h1.norm ℝ hne).inv (by simpa using hne)).smul h1
  exact ((contDiffAt_euclidean (𝕜 := ℝ)).1 h2) c

/-! ## Killing derivatives -/

theorem hasDerivAt_rotAt_zero {f : Conf p ι → ℝ} (hf : SphC 1 f) {s : Conf p ι} (hs : OnSph s) (j : ι)
    (a : Fin (p + 1)) : HasDerivAt (fun u => f (rotAt j a u s)) (Lk j a f s) 0 := by
  simpa only [rotAt_zero] using hasDerivAt_rotAt hf hs j a 0

theorem Lk_unique {f : Conf p ι → ℝ} (hf : SphC 1 f) {s : Conf p ι} (hs : OnSph s) (j : ι) (a : Fin (p + 1)) {d : ℝ}
    (h : HasDerivAt (fun u => f (rotAt j a u s)) d 0) : Lk j a f s = d :=
  (hasDerivAt_rotAt_zero hf hs j a).unique h

theorem Lk_mul {f g : Conf p ι → ℝ} (hf : SphC 1 f) (hg : SphC 1 g) {s : Conf p ι} (hs : OnSph s) (j : ι)
    (a : Fin (p + 1)) : Lk j a (fun s => f s * g s) s = Lk j a f s * g s + f s * Lk j a g s := by
  refine Lk_unique (hf.mul hg) hs j a ?_
  have h := (hasDerivAt_rotAt_zero hf hs j a).mul (hasDerivAt_rotAt_zero hg hs j a)
  simp only [rotAt_zero] at h
  exact h

theorem Lk_const_mul {f : Conf p ι → ℝ} (hf : SphC 1 f) (c : ℝ) {s : Conf p ι} (hs : OnSph s) (j : ι)
    (a : Fin (p + 1)) : Lk j a (fun s => c * f s) s = c * Lk j a f s :=
  Lk_unique (hf.const_mul c) hs j a ((hasDerivAt_rotAt_zero hf hs j a).const_mul c)

theorem Lk_add {f g : Conf p ι → ℝ} (hf : SphC 1 f) (hg : SphC 1 g) {s : Conf p ι} (hs : OnSph s) (j : ι)
    (a : Fin (p + 1)) : Lk j a (fun s => f s + g s) s = Lk j a f s + Lk j a g s :=
  Lk_unique (hf.add hg) hs j a ((hasDerivAt_rotAt_zero hf hs j a).add (hasDerivAt_rotAt_zero hg hs j a))

theorem Lk_sub {f g : Conf p ι → ℝ} (hf : SphC 1 f) (hg : SphC 1 g) {s : Conf p ι} (hs : OnSph s) (j : ι)
    (a : Fin (p + 1)) : Lk j a (fun s => f s - g s) s = Lk j a f s - Lk j a g s :=
  Lk_unique (hf.sub hg) hs j a ((hasDerivAt_rotAt_zero hf hs j a).sub (hasDerivAt_rotAt_zero hg hs j a))

theorem Lk_log {f : Conf p ι → ℝ} (hf : SphC 1 f) (h0 : ∀ s, OnSph s → 0 < f s) {s : Conf p ι} (hs : OnSph s) (j : ι)
    (a : Fin (p + 1)) : Lk j a (fun s => Real.log (f s)) s = Lk j a f s / f s := by
  refine Lk_unique (hf.log h0) hs j a ?_
  have h := (hasDerivAt_rotAt_zero hf hs j a).log (by simpa only [rotAt_zero] using (h0 s hs).ne')
  simpa only [rotAt_zero] using h

theorem Lk_coord (i : ι) (c : Fin (p + 2)) {s : Conf p ι} (hs : OnSph s) (j : ι) (a : Fin (p + 1)) :
    Lk j a (fun s : Conf p ι => s i c) s = if i = j then kill a (s j) c else 0 := by
  refine Lk_unique (sphC_coord 1 i c) hs j a ?_
  by_cases h : i = j
  · subst h
    have h1 := hasDerivAt_rotFun a 0 (s i)
    rw [rotFun_zero] at h1
    have h2 := (EuclideanSpace.proj c : E p →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    simpa [rotAt, Function.comp_def] using h2
  · simpa [rotAt, h] using hasDerivAt_const (0 : ℝ) (s i c)

/-! ## The Killing fields -/

theorem kill_zero (a : Fin (p + 1)) (s : E p) : kill a s 0 = -s a.succ := by
  simp [kill, (Fin.succ_ne_zero a).symm]

theorem kill_succ (a : Fin (p + 1)) (s : E p) : kill a s a.succ = s 0 := by
  simp [kill, Fin.succ_ne_zero a]

theorem inner_kill (a : Fin (p + 1)) (s x : E p) : ⟪kill a s, x⟫ = s 0 * x a.succ - s a.succ * x 0 := by
  simp [kill, inner_sub_left, inner_smul_left, EuclideanSpace.inner_single_left]

theorem inner_kill_proj (a : Fin (p + 1)) (s : E p) : ⟪kill a s, proj s (e1 p)⟫ = -s a.succ := by
  have h : ⟪kill a s, s⟫ = 0 := by rw [inner_kill]; ring
  rw [proj, inner_sub_right, inner_smul_right, h, inner_kill]
  simp [e1, Fin.succ_ne_zero a]

/-- The Killing-field norm identity. -/
theorem killing_norm_aux (s v : E p) (hs : ‖s‖ = 1) (hv : ⟪s, v⟫ = 0) :
    ∑ a, ⟪kill a s, v⟫ ^ 2 = s 0 ^ 2 * ‖v‖ ^ 2 + v 0 ^ 2 ∧ s 0 ^ 2 * ‖v‖ ^ 2 + v 0 ^ 2 ≤ ‖v‖ ^ 2 := by
  have hs2 : s 0 ^ 2 + ∑ a : Fin (p + 1), s a.succ ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq s
    rw [hs, Fin.sum_univ_succ] at this; linarith
  have hv2 : ‖v‖ ^ 2 = v 0 ^ 2 + ∑ a : Fin (p + 1), v a.succ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  have hsv : s 0 * v 0 + ∑ a : Fin (p + 1), s a.succ * v a.succ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_succ] at hv
    simp only [RCLike.inner_apply, conj_trivial] at hv
    rw [← hv]; congr 1
    · ring
    · exact Finset.sum_congr rfl fun a _ => by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a : Fin (p + 1) => s a.succ) fun a => v a.succ
  have hexp : ∑ a, ⟪kill a s, v⟫ ^ 2 = s 0 ^ 2 * ∑ a : Fin (p + 1), v a.succ ^ 2
      - 2 * (s 0 * v 0) * ∑ a : Fin (p + 1), s a.succ * v a.succ + v 0 ^ 2 * ∑ a : Fin (p + 1), s a.succ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [inner_kill]; ring
  set X := ∑ a : Fin (p + 1), s a.succ ^ 2
  set Y := ∑ a : Fin (p + 1), v a.succ ^ 2
  set Z := ∑ a : Fin (p + 1), s a.succ * v a.succ
  have hZ : Z = -(s 0 * v 0) := by linarith
  have hX : X = 1 - s 0 ^ 2 := by linarith
  rw [hZ, hX] at hcs
  refine ⟨by rw [hexp, hv2, hZ, hX]; ring, by rw [hv2]; nlinarith⟩

theorem abs_inner_kill_le (a : Fin (p + 1)) {s : E p} (hs : ‖s‖ = 1) (v : E p) : |⟪kill a s, v⟫| ≤ ‖v‖ := by
  have hk : ‖kill a s‖ ≤ 1 := by
    have h : ‖kill a s‖ ^ 2 ≤ 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_kill, kill_zero, kill_succ]
      have h1 := EuclideanSpace.real_norm_sq_eq s
      rw [hs, Fin.sum_univ_succ] at h1
      have h2 := Finset.single_le_sum (f := fun a : Fin (p + 1) => s a.succ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ a)
      simp only at h2
      nlinarith
    nlinarith [norm_nonneg (kill a s)]
  calc |⟪kill a s, v⟫| ≤ ‖kill a s‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * ‖v‖ := by gcongr
    _ = ‖v‖ := one_mul _

end NoneqMW
