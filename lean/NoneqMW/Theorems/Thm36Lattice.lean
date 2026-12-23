-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Defs
public import NoneqMW.Theorems.Thm36LatticeAux

/-!
# The zero-sum balance of the stabilization power on fixed lattices (`n = 2`)
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace NoneqMW

variable {d L M : ℕ} [NeZero L] {W : Type} [MeasurableSpace W]

/-- The sum of the stabilization powers over the Brillouin zone, for the Fourier sums over all layers. -/
theorem sum_P_eq {X : Model 0 d (Site d L M) W} (hX : X.Admissible) (hL : X.IsLattice) :
    ∑ z : Fin d → ZMod L, X.P 0 (kBZ L z) = -(1 / X.N * ((L : ℝ) ^ d *
      ∑ x : Fin d → ZMod L, ∑ b, ∑ b', X.ex fun q => X.vel 0 (x, b) q * X.score 0 (x, b') q)) := by
  rw [← Model.sum_re_ex_four_mul hL (Model.memLp_vel hX 0) (Model.memLp_score hX 0), ← Finset.sum_neg_distrib]
  rfl

/-- The sum of the stabilization powers of one layer over the Brillouin zone. -/
theorem sum_PLayer_eq {X : Model 0 d (Site d L M) W} (hX : X.Admissible) (hL : X.IsLattice) (b : Fin M) :
    ∑ z : Fin d → ZMod L, X.PLayer b (kBZ L z) =
      -∑ x : Fin d → ZMod L, X.ex fun q => X.vel 0 (x, b) q * X.score 0 (x, b) q := by
  rw [← Model.sum_re_ex_fourLayer_mul hL b (Model.memLp_vel hX 0) (Model.memLp_score hX 0), ← Finset.sum_neg_distrib]
  rfl

theorem N_pos_site {X : Model 0 d (Site d L M) W} (hM : 0 < M) : 0 < X.N := by
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := by have := NeZero.pos L; positivity
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Model.N_site]; positivity

/-- **Theorem 3.6(1).** In a stationary state on a fixed lattice with one layer the stabilization powers of all modes
add up to zero. -/
theorem zero_sum {X : Model 0 d (Site d L 1) W} (hX : X.Admissible) (hL : X.IsLattice)
    (hsm : ∀ w, SphC 2 fun s => X.dens s w) (hst : X.LatticeStationary) :
    1 / X.N * ∑ z : Fin d → ZMod L, X.P 0 (kBZ L z) = -(1 / X.N * ∑ j, X.ex fun q => X.vel 0 j q * X.score 0 j q) ∧
      -(1 / X.N * ∑ j, X.ex fun q => X.vel 0 j q * X.score 0 j q) = 0 := by
  refine ⟨?_, by rw [Model.sum_ex_vel_score hX hsm 0 hst, mul_zero, neg_zero]⟩
  have hN : X.N = (L : ℝ) ^ d := by rw [Model.N_site]; simp
  have hN0 : X.N ≠ 0 := (N_pos_site one_pos).ne'
  rw [sum_P_eq hX hL, ← hN, one_div, inv_mul_cancel_left₀ hN0, mul_neg, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_one]

/-- **Theorem 3.6(1), several layers.** For n = 2, in a stationary state, the layer-resolved powers of
all modes and layers add up to zero. -/
theorem zero_sum_layers {X : Model 0 d (Site d L M) W} (hX : X.Admissible) (hL : X.IsLattice)
    (hsm : ∀ w, SphC 2 fun s => X.dens s w) (hst : X.LatticeStationary) :
    1 / X.N * ∑ b, ∑ z : Fin d → ZMod L, X.PLayer b (kBZ L z) =
        -(1 / X.N * ∑ j, X.ex fun q => X.vel 0 j q * X.score 0 j q) ∧
      -(1 / X.N * ∑ j, X.ex fun q => X.vel 0 j q * X.score 0 j q) = 0 := by
  refine ⟨?_, by rw [Model.sum_ex_vel_score hX hsm 0 hst, mul_zero, neg_zero]⟩
  simp only [sum_PLayer_eq hX hL]
  rw [Finset.sum_neg_distrib, mul_neg, Fintype.sum_prod_type_right]

/-- **Theorem 3.6(1), layer-averaged modes.** The sum over the layer-averaged modes contains the contractions between
different layers. -/
theorem sum_P_layers {X : Model 0 d (Site d L M) W} (hX : X.Admissible) (hL : X.IsLattice) (hM : 0 < M) :
    1 / X.N * ∑ z : Fin d → ZMod L, X.P 0 (kBZ L z) =
      -(1 / (M * X.N) * ∑ x : Fin d → ZMod L, ∑ b, ∑ b', X.ex fun q => X.vel 0 (x, b) q * X.score 0 (x, b') q) := by
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := by have := NeZero.pos L; positivity
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [sum_P_eq hX hL, Model.N_site]
  field_simp

/-- **Theorem 3.6(1), consequence.** In a stationary state a mode with positive stabilization power is balanced by
modes with negative power, and the two totals are equal. -/
theorem power_balance {X : Model 0 d (Site d L 1) W} (hX : X.Admissible) (hL : X.IsLattice)
    (hsm : ∀ w, SphC 2 fun s => X.dens s w) (hst : X.LatticeStationary) :
    ∑ z : Fin d → ZMod L, max (X.P 0 (kBZ L z)) 0 = ∑ z : Fin d → ZMod L, max (-X.P 0 (kBZ L z)) 0 ∧
      ((∃ z : Fin d → ZMod L, 0 < X.P 0 (kBZ L z)) → ∃ z : Fin d → ZMod L, X.P 0 (kBZ L z) < 0) := by
  have h := zero_sum hX hL hsm hst
  have hsum : ∑ z : Fin d → ZMod L, X.P 0 (kBZ L z) = 0 :=
    (mul_eq_zero.1 (h.1.trans h.2)).resolve_left (one_div_pos.2 (N_pos_site one_pos)).ne'
  constructor
  · rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simpa only [max_zero_sub_max_neg_zero_eq_self] using hsum
  · rintro ⟨z, hz⟩
    by_contra! hn
    exact hz.ne' ((Finset.sum_eq_zero_iff_of_nonneg fun z _ => hn z).1 hsum z (Finset.mem_univ z))

end NoneqMW
