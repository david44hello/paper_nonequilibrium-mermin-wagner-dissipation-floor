-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Defs
public import NoneqMW.Proofs.Parseval
public import Mathlib.Tactic.LinearCombination

/-!
# Score-current bound, Killing identity and Parseval inequalities: statements
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace NoneqMW

namespace Model

variable {p d : ℕ} {ι W : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace W] {X : Model p d ι W}

/-- **Theorem 3.1(1).** `D S_{k,α} = F^{(h)}_{k,α} - V_{k,α}` at every state. -/
theorem score_drift_current (hX : X.Admissible) (a : Fin (p + 1)) (k : Fin d → ℝ) (q : Conf p ι × W)
    (hq : OnSph q.1) : (X.D : ℂ) * X.S a k q = X.Fh a k q - X.V a k q := by
  exact score_drift_current_aux hX a k q hq

/-- **Theorem 3.1(2).** `m² ≤ χ_α(k) I_α(k)`, for every real `k` and without a sign condition on `m`. -/
theorem cramer_rao (hX : X.Admissible) (a : Fin (p + 1)) (k : Fin d → ℝ) :
    X.mag ^ 2 ≤ X.chi a k * X.I a k ∧ (X.I a k = 0 → X.mag = 0) ∧
      (0 < X.I a k → X.mag ^ 2 / X.I a k ≤ X.chi a k) := by
  have h := cramer_rao_aux hX a k
  refine ⟨h, fun h0 => ?_, fun h0 => ?_⟩
  · rw [h0, mul_zero] at h
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))
  · rwa [div_le_iff₀ h0]

/-- **Theorem 3.1(3), identity.** `D I_α(k) = K_α(k) + h m + P_α(k)`. -/
theorem fisher_identity (hX : X.Admissible) (a : Fin (p + 1)) (k : Fin d → ℝ) (hk : IsMode X.Len k) :
    X.D * X.I a k = X.K a k + X.h * X.mag + X.P a k := by
  exact fisher_identity_aux hX a k hk

/-- **Theorem 3.1(3), quadratic bound.** It holds for every sign of `h m`: the last radicand is never negative. -/
theorem quad_I (hX : X.Admissible) (a : Fin (p + 1)) (k : Fin d → ℝ) (hk : IsMode X.Len k) (Kbar : ℝ)
    (hK : max (X.K a k) 0 ≤ Kbar) :
    0 ≤ X.Sv a k / (4 * X.D ^ 2) + (Kbar + X.h * X.mag) / X.D ∧
      X.I a k ≤ (√(X.Sv a k) / (2 * X.D) + √(X.Sv a k / (4 * X.D ^ 2) + (Kbar + X.h * X.mag) / X.D)) ^ 2 := by
  exact quad_I_aux hX a k hk Kbar ((le_max_left _ _).trans hK)

/-- **Theorem 3.1(4).** The Killing-field norm identity on the sphere. -/
theorem killing_norm (s v : E p) (hs : ‖s‖ = 1) (hv : ⟪s, v⟫ = 0) :
    ∑ a, ⟪kill a s, v⟫ ^ 2 = s 0 ^ 2 * ‖v‖ ^ 2 + v 0 ^ 2 ∧ s 0 ^ 2 * ‖v‖ ^ 2 + v 0 ^ 2 ≤ ‖v‖ ^ 2 := by
  exact killing_norm_aux s v hs hv

/-- For `n = 3` the Killing projections can miss the whole velocity: the inequality in Theorem 3.1(4) can be strict. -/
theorem killing_strict : ∃ s v : E 1, ‖s‖ = 1 ∧ ⟪s, v⟫ = 0 ∧ ∑ a, ⟪kill a s, v⟫ ^ 2 = 0 ∧ ‖v‖ = 1 := by
  refine ⟨EuclideanSpace.single 1 1, EuclideanSpace.single 2 1, by simp, by simp [EuclideanSpace.inner_single_left], ?_,
    by simp⟩
  have h : ∀ a : Fin (1 + 1), ⟪kill a (EuclideanSpace.single 1 1 : E 1), EuclideanSpace.single 2 1⟫ = 0 := by
    intro a; rw [inner_kill]; simp
  simp [h]

end Model

section Lattice

variable {p d L M : ℕ} [NeZero L] {W : Type} [MeasurableSpace W] {X : Model p d (Site d L M) W}

/-- The representatives `kBZ` are the wavevectors in `(-π, π]ᵈ`, each exactly once. -/
theorem kBZ_bijOn : Set.BijOn (kBZ (d := d) L) Set.univ
    {k | IsMode L k ∧ ∀ c, k c ∈ Set.Ioc (-Real.pi) Real.pi} := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  refine ⟨fun z _ => ⟨isMode_kBZ z, fun c => ?_⟩, fun z _ z' _ h => ?_, fun k hk => ?_⟩
  · have h := ZMod.valMinAbs_mem_Ioc (z c)
    have h1 : -(L : ℝ) < ((z c).valMinAbs : ℝ) * 2 := by exact_mod_cast h.1
    have h2 : ((z c).valMinAbs : ℝ) * 2 ≤ L := by exact_mod_cast h.2
    constructor
    · rw [kBZ, lt_div_iff₀ hL]; nlinarith [Real.pi_pos]
    · rw [kBZ, div_le_iff₀ hL]; nlinarith [Real.pi_pos]
  · ext1 c
    have h1 := congrFun h c
    simp only [kBZ] at h1
    have h2 : ((z c).valMinAbs : ℝ) = (z' c).valMinAbs := by
      have := Real.pi_pos
      field_simp at h1
      linarith
    exact ZMod.injective_valMinAbs (by exact_mod_cast h2)
  · obtain ⟨⟨z, hz⟩, hB⟩ := hk
    refine ⟨fun c => (z c : ZMod L), Set.mem_univ _, ?_⟩
    ext1 c
    have h1 := hB c
    rw [hz c, Set.mem_Ioc, lt_div_iff₀ hL, div_le_iff₀ hL] at h1
    have h2 : ((z c : ZMod L)).valMinAbs = z c := by
      rw [ZMod.valMinAbs_spec]
      refine ⟨rfl, ?_⟩
      constructor
      · have : -(L : ℝ) < (z c : ℝ) * 2 := by nlinarith [Real.pi_pos, h1.1]
        exact_mod_cast this
      · have : (z c : ℝ) * 2 ≤ L := by nlinarith [Real.pi_pos, h1.2]
        exact_mod_cast this
    simp only [kBZ, h2, hz c]

/-- **Theorem 3.1(5), susceptibility.** -/
theorem parseval_chi (hX : X.Admissible) (hL : X.IsLattice) (hM : 0 < M) :
    1 / (L : ℝ) ^ d * ∑ a, ∑ z : Fin d → ZMod L with z ≠ 0, X.chi a (kBZ L z) ≤ M * (1 - X.mag ^ 2) := by
  exact Model.parseval_chi_aux hX hL hM

/-- **Theorem 3.1(5), current spectrum.** -/
theorem parseval_Sv (hX : X.Admissible) (hL : X.IsLattice) (hM : 0 < M) :
    1 / ((L : ℝ) ^ d * X.D) * ∑ a, ∑ z : Fin d → ZMod L with z ≠ 0, X.Sv a (kBZ L z) ≤ M * X.sigFluct := by
  exact Model.parseval_Sv_aux hX hL hM

/-- For `n = 2` the projected velocity carries the full length of the velocity. -/
theorem vel_sq_two {ι : Type} [Fintype ι] [DecidableEq ι] {X : Model 0 d ι W} (hX : X.Admissible) (j : ι)
    (q : Conf 0 ι × W) (hq : OnSph q.1) : X.vel 0 j q ^ 2 = ‖X.v j q‖ ^ 2 := by
  have h1 := Model.inner_v hX j q hq
  have h2 := EuclideanSpace.real_norm_sq_eq (q.1 j)
  rw [hq j] at h2
  rw [Model.vel, inner_kill, EuclideanSpace.real_norm_sq_eq]
  rw [PiLp.inner_apply] at h1
  have e : ∀ f : Fin (0 + 2) → ℝ, ∑ x, f x = f 0 + f 1 := fun f => Fin.sum_univ_two f
  simp only [e, RCLike.inner_apply, conj_trivial] at h1 h2 ⊢
  change (q.1 j 0 * X.v j q 1 - q.1 j 1 * X.v j q 0) ^ 2 = _
  linear_combination (-(X.v j q 0 ^ 2 + X.v j q 1 ^ 2)) * h2 -
    (X.v j q 0 * q.1 j 0 + X.v j q 1 * q.1 j 1) * h1

theorem ex_vel_sq_two {ι : Type} [Fintype ι] [DecidableEq ι] {X : Model 0 d ι W} (hX : X.Admissible) (j : ι) :
    X.ex (fun q => X.vel 0 j q ^ 2) = X.ex fun q => ‖X.v j q‖ ^ 2 := by
  refine integral_congr_ae ?_
  filter_upwards [Model.ae_onSph_law hX] with q hq using vel_sq_two hX j q hq

/-- The variance of the projected velocities about their spatial mean. -/
theorem sum_ex_sub_vbar {ι : Type} [Fintype ι] [DecidableEq ι] {X : Model 0 d ι W} (hX : X.Admissible) (hN : 0 < X.N) :
    ∑ j, X.ex (fun q => (X.vel 0 j q - X.vbar 0 q) ^ 2) =
      ∑ j, X.ex (fun q => X.vel 0 j q ^ 2) - X.N * X.ex fun q => X.vbar 0 q ^ 2 := by
  have hv : ∀ j, MemLp (X.vel 0 j) 2 X.law := Model.memLp_vel hX 0
  have hb : MemLp (X.vbar 0) 2 X.law := (memLp_finsetSum Finset.univ fun j _ => hv j).const_mul (1 / X.N)
  have h1 : ∀ j, Integrable (fun q => (X.vel 0 j q - X.vbar 0 q) ^ 2) X.law := fun j => ((hv j).sub hb).integrable_sq
  have h2 : ∀ j, Integrable (fun q => X.vel 0 j q ^ 2) X.law := fun j => (hv j).integrable_sq
  have h3 : Integrable (fun q => X.N * X.vbar 0 q ^ 2) X.law := hb.integrable_sq.const_mul _
  simp only [Model.ex]
  rw [← integral_finsetSum _ fun j _ => h1 j, ← integral_finsetSum _ fun j _ => h2 j, ← integral_const_mul,
    ← integral_sub (integrable_finsetSum _ fun j _ => h2 j) h3]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  have h4 : ∑ j, X.vel 0 j q = X.N * X.vbar 0 q := by rw [Model.vbar]; field_simp
  have h5 : ∑ _j : ι, X.vbar 0 q ^ 2 = X.N * X.vbar 0 q ^ 2 := by simp [Model.N]
  calc ∑ j, (X.vel 0 j q - X.vbar 0 q) ^ 2 = ∑ j, (X.vel 0 j q ^ 2 - 2 * X.vbar 0 q * X.vel 0 j q + X.vbar 0 q ^ 2) :=
        Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j, X.vel 0 j q ^ 2 - X.N * X.vbar 0 q ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h4, h5]; ring

theorem sigFluct_two_comp {ι : Type} [Fintype ι] [DecidableEq ι] {X : Model 0 d ι W} (hX : X.Admissible) (hN : 0 < X.N) :
    X.sigFluct = 1 / (X.N * X.D) * (∑ j, X.ex (fun q => X.vel 0 j q ^ 2) - X.N * X.ex fun q => X.vbar 0 q ^ 2) := by
  have hD := hX.D_pos
  rw [Model.sigFluct, Model.sigS]
  have e : ∀ f : Fin (0 + 1) → ℝ, ∑ a, f a = f 0 := fun f => Fin.sum_univ_one f
  simp only [e, ex_vel_sq_two hX]
  field_simp

/-- **Theorem 3.1(5), `O(2)` with one layer.** The mean-subtracted dissipation is the expected spatial variance of
the angular velocities divided by `D`, and it equals the normalized sum of the spectrum over `k ≠ 0`. -/
theorem sigFluct_one_layer {X : Model 0 d (Site d L 1) W} (hX : X.Admissible) (hL : X.IsLattice) :
    X.sigFluct = 1 / (X.N * X.D) * ∑ j, X.ex (fun q => (X.vel 0 j q - X.vbar 0 q) ^ 2) ∧
      1 / ((L : ℝ) ^ d * X.D) * ∑ z : Fin d → ZMod L with z ≠ 0, X.Sv 0 (kBZ L z) = X.sigFluct := by
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := by have := NeZero.pos L; positivity
  have hNe : X.N = (L : ℝ) ^ d := by rw [Model.N_site]; simp
  have hN : 0 < X.N := by rw [hNe]; exact hLd
  have hD := hX.D_pos
  refine ⟨by rw [sum_ex_sub_vbar hX hN, sigFluct_two_comp hX hN], ?_⟩
  have h1 : ∀ z, Integrable (fun q => ‖X.V 0 (kBZ L z) q‖ ^ 2) X.law :=
    fun z => (Model.memLp_four hX (Model.memLp_vel hX 0) _).norm.integrable_sq
  have h2 : ∀ j, Integrable (fun q => X.vel 0 j q ^ 2) X.law := fun j => (Model.memLp_vel hX 0 j).integrable_sq
  have h3 : ∑ z : Fin d → ZMod L, X.Sv 0 (kBZ L z) = ∑ j, X.ex fun q => X.vel 0 j q ^ 2 := by
    simp only [Model.Sv, Model.ex]
    rw [← integral_finsetSum _ fun z _ => h1 z, ← integral_finsetSum _ fun j _ => h2 j]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    have h4 := Model.sum_norm_four hL (X.vel 0) q
    rw [hNe, div_self hLd.ne', one_mul] at h4
    refine h4.trans ?_
    change _ = ∑ j, X.vel 0 j q ^ 2
    rw [Fintype.sum_prod_type]
    simp
  have h4 : X.Sv 0 (kBZ L 0) = X.N * X.ex fun q => X.vbar 0 q ^ 2 := by
    simp only [Model.Sv, Model.V, Model.norm_four_zero, Model.ex, Model.vbar]
    rw [integral_const_mul]
  have h5 : ∑ z : Fin d → ZMod L with z ≠ 0, X.Sv 0 (kBZ L z) =
      ∑ z : Fin d → ZMod L, X.Sv 0 (kBZ L z) - X.Sv 0 (kBZ L 0) := by
    rw [Finset.filter_ne' Finset.univ (0 : Fin d → ZMod L),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin d → ZMod L))]
    ring
  rw [h5, h3, h4, sigFluct_two_comp hX hN, hNe]

/-- **Theorem 3.1(5), uniform rotation.** For `n = 2` and one layer a spatially uniform angular velocity does not
contribute. -/
theorem sigFluct_uniform {X : Model 0 d (Site d L 1) W} (hX : X.Admissible) (hL : X.IsLattice)
    (Ω : Conf 0 (Site d L 1) × W → ℝ) (hv : ∀ j, ∀ᵐ q ∂X.law, X.vel 0 j q = Ω q) : X.sigFluct = 0 := by
  rw [(sigFluct_one_layer hX hL).1]
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := by have := NeZero.pos L; positivity
  have hN : X.N ≠ 0 := by rw [Model.N_site]; simp [NeZero.ne L]
  have h1 : ∀ j, X.ex (fun q => (X.vel 0 j q - X.vbar 0 q) ^ 2) = 0 := by
    intro j
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [ae_all_iff.2 hv] with q hq
    have h2 : X.vbar 0 q = Ω q := by
      rw [Model.vbar]
      simp only [hq, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      change 1 / X.N * (X.N * Ω q) = Ω q
      field_simp
    rw [hq j, h2]; ring
  simp [h1]

/-- **Theorem 3.1(5), two layers.** For opposite uniform layer velocities `±Ω` the spectrum at `k ≠ 0` is zero while
`σ_fluct = Ω²/D`: with several layers the inequality can be strict. -/
theorem sigFluct_two_layers {X : Model 0 d (Site d L 2) W} (hX : X.Admissible) (hL : X.IsLattice) (Ω : ℝ)
    (hv : ∀ j : Site d L 2, ∀ᵐ q ∂X.law, X.vel 0 j q = if j.2 = 0 then Ω else -Ω) :
    (∀ z : Fin d → ZMod L, z ≠ 0 → X.Sv 0 (kBZ L z) = 0) ∧ X.sigFluct = Ω ^ 2 / X.D := by
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := by have := NeZero.pos L; positivity
  have hN : 0 < X.N := by rw [Model.N_site]; positivity
  have hD := hX.D_pos
  have hae := ae_all_iff.2 hv
  constructor
  · intro z _
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [hae] with q hq
    rw [Model.V, Model.norm_four_lattice hL]
    simp [hq]
  · rw [sigFluct_two_comp hX hN]
    have h1 : ∀ j, X.ex (fun q => X.vel 0 j q ^ 2) = Ω ^ 2 := by
      intro j
      rw [← Model.ex_const hX (Ω ^ 2)]
      refine integral_congr_ae ?_
      filter_upwards [hae] with q hq
      rw [hq j]; split_ifs <;> ring
    have h2 : X.ex (fun q => X.vbar 0 q ^ 2) = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [hae] with q hq
      rw [Model.vbar, Fintype.sum_prod_type]
      simp [hq]
    have h3 : ∑ _j : Site d L 2, Ω ^ 2 = X.N * Ω ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; rfl
    simp only [h1, h2, h3]
    field_simp
    ring

end Lattice

end NoneqMW
