-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Proofs.Equivariance
public import NoneqMW.Defs
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Parseval on the periodic lattice with several spins on every site
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

namespace NoneqMW

variable {d L M : ℕ} [NeZero L]

/-- The character `x ↦ e^{i k · x}` of the lattice for `k = kBZ L z`. -/
def chr (z x : Fin d → ZMod L) : ℂ := ∏ c, ZMod.stdAddChar (z c * x c)

theorem exp_kBZ (z x : Fin d → ZMod L) :
    Complex.exp (Complex.I * (∑ c, kBZ L z c * ((x c).val : ℝ) : ℝ)) = chr z x := by
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  rw [chr, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun c _ => ?_
  have h : z c * x c = (((z c).valMinAbs * ((x c).val : ℤ) : ℤ) : ZMod L) := by
    rw [Int.cast_mul, ZMod.coe_valMinAbs, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [h, ZMod.stdAddChar_coe]
  congr 1
  simp only [kBZ]
  push_cast
  field_simp

/-- The character of an arbitrary wavevector `2 π z / L`. -/
theorem exp_mode_int (z x : Fin d → ℤ) :
    Complex.exp (Complex.I * (∑ c, mode (L : ℝ) z c * (x c : ℝ) : ℝ)) = chr (L := L) (fun c => z c) fun c => x c := by
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  rw [chr, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [← Int.cast_mul, ZMod.stdAddChar_coe]
  congr 1
  simp only [mode]
  push_cast
  field_simp

theorem exp_mode (z : Fin d → ℤ) (x : Fin d → ZMod L) :
    Complex.exp (Complex.I * (∑ c, mode (L : ℝ) z c * ((x c).val : ℝ) : ℝ)) = chr (fun c => (z c : ZMod L)) x := by
  have h := exp_mode_int (L := L) z fun c => ((x c).val : ℤ)
  simpa using h

theorem conj_chr (z x : Fin d → ZMod L) : conj (chr z x) = chr z (-x) := by
  rw [chr, chr, map_prod]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [Pi.neg_apply, mul_neg, AddChar.map_neg_eq_conj]

theorem chr_mul (z x y : Fin d → ZMod L) : chr z x * chr z y = chr z (x + y) := by
  rw [chr, chr, chr, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [Pi.add_apply, mul_add, AddChar.map_add_eq_mul]

/-- Orthogonality of the characters. -/
theorem sum_chr (x : Fin d → ZMod L) : ∑ z, chr z x = if x = 0 then (L : ℂ) ^ d else 0 := by
  have h1 : ∑ z : Fin d → ZMod L, chr z x = ∏ c, ∑ y : ZMod L, ZMod.stdAddChar (y * x c) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]; rfl
  have h2 : ∀ c, ∑ y : ZMod L, (ZMod.stdAddChar (y * x c) : ℂ) = if x c = 0 then (L : ℂ) else 0 := by
    intro c
    have := AddChar.sum_mulShift (R' := ℂ) (x c) (ZMod.isPrimitive_stdAddChar L)
    simpa [ZMod.card] using this
  rw [h1]
  simp only [h2]
  by_cases h : x = 0
  · subst h; simp
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' h)]
    obtain ⟨c, hc⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ c) (ite_eq_right_iff.2 fun h' => absurd h' hc)

/-- Parseval on `(ℤ/Lℤ)ᵈ`. -/
theorem parseval_lattice (G : (Fin d → ZMod L) → ℝ) :
    ∑ z, ‖∑ x, chr z x * (G x : ℂ)‖ ^ 2 = (L : ℝ) ^ d * ∑ x, G x ^ 2 := by
  have h : ∀ z : Fin d → ZMod L, ((‖∑ x, chr z x * (G x : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ x, ∑ y, chr z (x - y) * ((G x * G y : ℝ) : ℂ) := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, conj_chr, Complex.conj_ofReal, mul_mul_mul_comm, chr_mul, sub_eq_add_neg, Complex.ofReal_mul]
  have h2 : ((∑ z, ‖∑ x, chr z x * (G x : ℂ)‖ ^ 2 : ℝ) : ℂ) = (((L : ℝ) ^ d * ∑ x, G x ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [h]
    rw [Finset.sum_comm]
    have h3 : ∀ x : Fin d → ZMod L, ∑ z, ∑ y, chr z (x - y) * ((G x * G y : ℝ) : ℂ) = (L : ℂ) ^ d * (G x : ℂ) ^ 2 := by
      intro x
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, sum_chr, sub_eq_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      push_cast; ring
    simp only [h3]
    push_cast
    rw [Finset.mul_sum]
  exact_mod_cast h2

theorem kBZ_zero : kBZ (d := d) L 0 = 0 := by ext c; simp [kBZ]

theorem isMode_kBZ (z : Fin d → ZMod L) : IsMode (L : ℝ) (kBZ L z) := ⟨fun c => (z c).valMinAbs, fun _ => rfl⟩

namespace Model

variable {p : ℕ} {W : Type} [MeasurableSpace W] {X : Model p d (Site d L M) W}

theorem N_site : X.N = (L : ℝ) ^ d * M := by
  simp [N, Fintype.card_prod, ZMod.card]

/-- The Fourier sum on the lattice. -/
theorem four_lattice (hL : X.IsLattice) (g : Site d L M → Conf p (Site d L M) × W → ℝ) (z : Fin d → ZMod L)
    (q : Conf p (Site d L M) × W) :
    X.four g (kBZ L z) q = ((√X.N)⁻¹ : ℝ) * ∑ x, chr z x * ((∑ b, g (x, b) q : ℝ) : ℂ) := by
  rw [four, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [hL.2]
  rw [exp_kBZ]

theorem norm_four_lattice (hL : X.IsLattice) (g : Site d L M → Conf p (Site d L M) × W → ℝ) (z : Fin d → ZMod L)
    (q : Conf p (Site d L M) × W) :
    ‖X.four g (kBZ L z) q‖ ^ 2 = 1 / X.N * ‖∑ x, chr z x * ((∑ b, g (x, b) q : ℝ) : ℂ)‖ ^ 2 := by
  rw [four_lattice hL, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_two, invN_sq]

/-- The sum over the whole Brillouin zone. -/
theorem sum_norm_four (hL : X.IsLattice) (g : Site d L M → Conf p (Site d L M) × W → ℝ)
    (q : Conf p (Site d L M) × W) :
    ∑ z, ‖X.four g (kBZ L z) q‖ ^ 2 = (L : ℝ) ^ d / X.N * ∑ x, (∑ b, g (x, b) q) ^ 2 := by
  simp only [norm_four_lattice hL]
  rw [← Finset.mul_sum, parseval_lattice fun x => ∑ b, g (x, b) q]
  ring

/-- The sum over the whole Brillouin zone is at most the sum over all spins. -/
theorem sum_norm_four_le (hL : X.IsLattice) (hM : 0 < M) (g : Site d L M → Conf p (Site d L M) × W → ℝ)
    (q : Conf p (Site d L M) × W) : ∑ z, ‖X.four g (kBZ L z) q‖ ^ 2 ≤ ∑ j, g j q ^ 2 := by
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := by have := NeZero.pos L; positivity
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [sum_norm_four hL, N_site, Fintype.sum_prod_type, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (_ ^ d) (M : ℝ),
    ← mul_assoc, mul_comm _ ((L : ℝ) ^ d)]
  refine mul_le_mul_of_nonneg_left ?_ hLd.le
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin M))) (f := fun b => g (x, b) q)
  rw [Finset.card_univ, Fintype.card_fin] at h
  linarith

/-- The term `k = 0`. -/
theorem norm_four_zero (g : Site d L M → Conf p (Site d L M) × W → ℝ) (q : Conf p (Site d L M) × W) :
    ‖X.four g (kBZ L 0) q‖ ^ 2 = X.N * (1 / X.N * ∑ j, g j q) ^ 2 := by
  have h : X.four g (kBZ L 0) q = (((√X.N)⁻¹ * ∑ j, g j q : ℝ) : ℂ) := by
    simp [four, kBZ_zero]
  rw [h, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, pow_two (√X.N)⁻¹, invN_sq]
  by_cases hN : X.N = 0
  · simp [hN]
  · field_simp

/-- Second moments, summed over the zone without `k = 0`. -/
theorem sum_ex_four (hX : X.Admissible) (hL : X.IsLattice) (hM : 0 < M) {g : Site d L M → Conf p (Site d L M) × W → ℝ}
    (hg : ∀ j, MemLp (g j) 2 X.law) :
    ∑ z : Fin d → ZMod L with z ≠ 0, X.ex (fun q => ‖X.four g (kBZ L z) q‖ ^ 2) ≤
      ∑ j, X.ex (fun q => g j q ^ 2) - X.N * X.ex fun q => (1 / X.N * ∑ j, g j q) ^ 2 := by
  have h1 : ∀ z, Integrable (fun q => ‖X.four g (kBZ L z) q‖ ^ 2) X.law :=
    fun z => (memLp_four hX hg _).norm.integrable_sq
  have h2 : ∀ j, Integrable (fun q => g j q ^ 2) X.law := fun j => (hg j).integrable_sq
  have h3 : ∑ z : Fin d → ZMod L with z ≠ 0, X.ex (fun q => ‖X.four g (kBZ L z) q‖ ^ 2) =
      ∑ z, X.ex (fun q => ‖X.four g (kBZ L z) q‖ ^ 2) - X.ex fun q => ‖X.four g (kBZ L 0) q‖ ^ 2 := by
    rw [Finset.filter_ne' Finset.univ (0 : Fin d → ZMod L), ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin d → ZMod L))]
    ring
  rw [h3]
  have h4 : X.ex (fun q => ‖X.four g (kBZ L 0) q‖ ^ 2) = X.N * X.ex fun q => (1 / X.N * ∑ j, g j q) ^ 2 := by
    simp only [norm_four_zero, ex]; rw [integral_const_mul]
  rw [h4]
  refine sub_le_sub_right ?_ _
  simp only [ex]
  rw [← integral_finsetSum _ fun z _ => h1 z, ← integral_finsetSum _ fun j _ => h2 j]
  exact integral_mono (integrable_finsetSum _ fun z _ => h1 z) (integrable_finsetSum _ fun j _ => h2 j)
    fun q => sum_norm_four_le hL hM g q

theorem ex_const (hX : X.Admissible) (c : ℝ) : X.ex (fun _ => c) = c := by
  have := hX.total
  simp [ex]

section General

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : Model p d ι W}

/-- The mean squares of the components of one spin add up to one. -/
theorem sum_ex_coord_sq (hY : Y.Admissible) (j : ι) : ∑ c, Y.ex (fun q => q.1 j c ^ 2) = 1 := by
  have := hY.total
  have hi : ∀ c, Integrable (fun q : Conf p ι × W => q.1 j c ^ 2) Y.law := fun c => (memLp_coord hY j c).integrable_sq
  have h1 : ∑ c, Y.ex (fun q => q.1 j c ^ 2) = ∫ q, ∑ c, q.1 j c ^ 2 ∂Y.law :=
    (integral_finsetSum Finset.univ fun c _ => hi c).symm
  have h2 : ∫ q, ∑ c, q.1 j c ^ 2 ∂Y.law = ∫ _q, (1 : ℝ) ∂Y.law := by
    refine integral_congr_ae ?_
    filter_upwards [ae_onSph_law hY] with q hq
    have h := EuclideanSpace.real_norm_sq_eq (q.1 j)
    rw [hq j] at h; linarith
  rw [h1, h2]; simp

theorem sq_ex_coord_le (hY : Y.Admissible) (j : ι) : Y.ex (fun q => q.1 j 0) ^ 2 ≤ Y.ex fun q => q.1 j 0 ^ 2 := by
  have := hY.total
  have h := sq_integral_mul_le (memLp_coord hY j 0) (memLp_const (μ := Y.law) (p := 2) (1 : ℝ))
  simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at h
  exact h

/-- `N m² ≤ ∑_j 𝔼 [s_{j,1}²]` -/
theorem N_mul_mag_sq_le (hY : Y.Admissible) (hN : 0 < Y.N) : Y.N * Y.mag ^ 2 ≤ ∑ j, Y.ex fun q => q.1 j 0 ^ 2 := by
  have h5 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun j => Y.ex fun q => q.1 j 0)
  rw [Finset.card_univ] at h5
  have h6 : Y.N * Y.mag ^ 2 = 1 / Y.N * (∑ j, Y.ex fun q => q.1 j 0) ^ 2 := by rw [mag]; field_simp
  rw [h6]
  calc _ ≤ 1 / Y.N * (Y.N * ∑ j, Y.ex (fun q => q.1 j 0) ^ 2) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = ∑ j, Y.ex (fun q => q.1 j 0) ^ 2 := by field_simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => sq_ex_coord_le hY j

/-- `|m| ≤ 1` -/
theorem abs_mag_le (hY : Y.Admissible) : |Y.mag| ≤ 1 := by
  by_cases hN : Y.N = 0
  · simp [mag, hN]
  have hN' : 0 < Y.N := lt_of_le_of_ne N_nonneg (Ne.symm hN)
  have h1 := N_mul_mag_sq_le hY hN'
  have h2 : ∑ j, Y.ex (fun q => q.1 j 0 ^ 2) ≤ ∑ _j : ι, (1 : ℝ) := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← sum_ex_coord_sq hY j]
    exact Finset.single_le_sum (f := fun c => Y.ex fun q => q.1 j c ^ 2) (fun c _ => integral_nonneg fun q => sq_nonneg _)
      (Finset.mem_univ 0)
  have h3 : ∑ _j : ι, (1 : ℝ) = Y.N := by simp [N]
  rw [h3] at h2
  have h4 : Y.mag ^ 2 ≤ 1 := by nlinarith
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

end General

theorem parseval_chi_aux (hX : X.Admissible) (hL : X.IsLattice) (hM : 0 < M) :
    1 / (L : ℝ) ^ d * ∑ a, ∑ z : Fin d → ZMod L with z ≠ 0, X.chi a (kBZ L z) ≤ M * (1 - X.mag ^ 2) := by
  have := hX.total
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := by have := NeZero.pos L; positivity
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hN : 0 < X.N := by rw [N_site]; positivity
  have h1 : ∀ a : Fin (p + 1), ∑ z : Fin d → ZMod L with z ≠ 0, X.chi a (kBZ L z) ≤
      ∑ j, X.ex fun q => q.1 j a.succ ^ 2 := by
    intro a
    refine (sum_ex_four hX hL hM fun j => memLp_coord hX j a.succ).trans (sub_le_self _ ?_)
    exact mul_nonneg hN.le (integral_nonneg fun q => sq_nonneg _)
  have h2 : ∑ a : Fin (p + 1), ∑ j, X.ex (fun q => q.1 j a.succ ^ 2) = ∑ j, (1 - X.ex fun q => q.1 j 0 ^ 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := sum_ex_coord_sq hX j
    rw [Fin.sum_univ_succ] at h; linarith
  have h3 : X.N * X.mag ^ 2 ≤ ∑ j, X.ex fun q => q.1 j 0 ^ 2 := N_mul_mag_sq_le hX hN
  calc _ ≤ 1 / (L : ℝ) ^ d * ∑ j, (1 - X.ex fun q => q.1 j 0 ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← h2]; exact Finset.sum_le_sum fun a _ => h1 a
    _ ≤ 1 / (L : ℝ) ^ d * (X.N * (1 - X.mag ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.sum_sub_distrib]
        have : ∑ _j : Site d L M, (1 : ℝ) = X.N := by simp [N]
        rw [this]; linarith
    _ = _ := by rw [N_site]; field_simp

theorem parseval_Sv_aux (hX : X.Admissible) (hL : X.IsLattice) (hM : 0 < M) :
    1 / ((L : ℝ) ^ d * X.D) * ∑ a, ∑ z : Fin d → ZMod L with z ≠ 0, X.Sv a (kBZ L z) ≤ M * X.sigFluct := by
  have hD := hX.D_pos
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := by have := NeZero.pos L; positivity
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hN : 0 < X.N := by rw [N_site]; positivity
  have h1 : ∀ a : Fin (p + 1), ∑ z : Fin d → ZMod L with z ≠ 0, X.Sv a (kBZ L z) ≤
      ∑ j, X.ex (fun q => X.vel a j q ^ 2) - X.N * X.ex fun q => X.vbar a q ^ 2 :=
    fun a => sum_ex_four hX hL hM fun j => memLp_vel hX a j
  have h2 : ∑ a : Fin (p + 1), ∑ j, X.ex (fun q => X.vel a j q ^ 2) ≤ ∑ j, X.ex fun q => ‖X.v j q‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [ex]
    rw [← integral_finsetSum _ fun a _ => (memLp_vel hX a j).integrable_sq]
    refine integral_mono_ae (integrable_finsetSum _ fun a _ => (memLp_vel hX a j).integrable_sq)
      (hX.v_memLp j).norm.integrable_sq ?_
    filter_upwards [ae_onSph_law hX] with q hq
    have hv : ⟪q.1 j, X.v j q⟫ = 0 := inner_v hX j q hq
    have h := killing_norm_aux (q.1 j) (X.v j q) (hq j) hv
    exact h.1.le.trans h.2
  have h3 : ∑ a : Fin (p + 1), ∑ z : Fin d → ZMod L with z ≠ 0, X.Sv a (kBZ L z) ≤ X.N * X.D * X.sigFluct := by
    refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
    rw [Finset.sum_sub_distrib, sigFluct, sigS, ← Finset.mul_sum]
    have : X.N * X.D * (1 / (X.N * X.D) * ∑ j, X.ex (fun q => ‖X.v j q‖ ^ 2) - 1 / X.D * ∑ a, X.ex fun q => X.vbar a q ^ 2) =
        ∑ j, X.ex (fun q => ‖X.v j q‖ ^ 2) - X.N * ∑ a, X.ex fun q => X.vbar a q ^ 2 := by field_simp
    rw [this]; linarith
  calc _ ≤ 1 / ((L : ℝ) ^ d * X.D) * (X.N * X.D * X.sigFluct) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by rw [N_site]; field_simp

end Model

end NoneqMW
