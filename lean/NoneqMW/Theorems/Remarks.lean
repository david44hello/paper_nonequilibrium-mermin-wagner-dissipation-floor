-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Defs
public import NoneqMW.Theorems.StiffnessAux
public import NoneqMW.Analysis.Kernel
public import NoneqMW.Proofs.Parseval

/-!
# Two supplementary statements of the theorems
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal ComplexConjugate

noncomputable section

namespace NoneqMW

/-! ## Packing of the neighbours of one particle -/

/-- The difference of two minimum-image displacements from the same particle is at least as long as the minimum-image
displacement of the two neighbours. -/
theorem sq_disp_le_sub {L : ℝ} (hL : 0 < L) (x y z : ℝ) :
    disp L (y - z) ^ 2 ≤ (disp L (x - y) - disp L (x - z)) ^ 2 := by
  refine (disp_sq_le hL (y - z) (⌈(x - z) / L - 1 / 2⌉ - ⌈(x - y) / L - 1 / 2⌉)).trans (le_of_eq ?_)
  unfold disp
  push_cast
  ring

/-- A cell of the grid of side `a` contains at most one of the vectors `d_{ij}`, `j` running over the particles. -/
theorem neighbour_cell_injective {d : ℕ} {rhc L a : ℝ} (hL : 0 < L) (ha : 0 < a) (had : d * a ^ 2 < rhc ^ 2)
    {ι : Type} (r : ι → Fin d → ℝ) (hd : ∀ i j, i ≠ j → rhc ^ 2 ≤ ∑ c, disp L (r i c - r j c) ^ 2) (i : ι) :
    Function.Injective fun (j : ι) (c : Fin d) => ⌊disp L (r i c - r j c) / a⌋ := by
  intro j k h
  by_contra hjk
  have hc : ∀ c, |disp L (r i c - r j c) - disp L (r i c - r k c)| < a := by
    intro c
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun h c)
    rwa [← sub_div, abs_div, abs_of_pos ha, div_lt_one ha] at h1
  have h2 : ∑ c, disp L (r j c - r k c) ^ 2 ≤ ∑ _c : Fin d, a ^ 2 :=
    Finset.sum_le_sum fun c _ => (sq_disp_le_sub hL (r i c) _ _).trans
      (sq_le_sq' (abs_lt.mp (hc c)).1.le (abs_lt.mp (hc c)).2.le)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  linarith [hd j k hjk]

/-- Hard-core exclusion bounds the number of neighbours within the distance `Rint`, uniformly in the number of
particles and in the box. -/
theorem card_neighbours_le (d : ℕ) {rhc Rint : ℝ} (hr : 0 < rhc) (hR : 0 < Rint) :
    ∃ n0 : ℕ, ∀ L, 0 < L → ∀ (ι : Type) [Fintype ι] (r : ι → Fin d → ℝ),
      (∀ i j, i ≠ j → rhc ^ 2 ≤ ∑ c, disp L (r i c - r j c) ^ 2) →
      ∀ (i : ι) (t : Finset ι), (∀ j ∈ t, ∑ c, disp L (r i c - r j c) ^ 2 ≤ Rint ^ 2) → t.card ≤ n0 := by
  obtain ⟨a, ha, had⟩ : ∃ a : ℝ, 0 < a ∧ d * a ^ 2 < rhc ^ 2 := by
    refine ⟨rhc / (d + 1), by positivity, ?_⟩
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have h2 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith [mul_pos hr hr, mul_nonneg (mul_pos hr hr).le h2, mul_nonneg (mul_pos hr hr).le (mul_nonneg h2 h2)]
  refine ⟨(Fintype.piFinset fun _ : Fin d => Finset.Icc ⌊-Rint / a⌋ ⌊Rint / a⌋).card, ?_⟩
  intro L hL ι _ r hd i t ht
  refine Finset.card_le_card_of_injOn (fun j c => ⌊disp L (r i c - r j c) / a⌋) (fun j hj => ?_)
    (neighbour_cell_injective hL ha had r hd i).injOn
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro c
  have h1 : disp L (r i c - r j c) ^ 2 ≤ Rint ^ 2 :=
    (Finset.single_le_sum (f := fun c => disp L (r i c - r j c) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ c)).trans (ht j hj)
  have h2 := abs_le.mp (abs_le_of_sq_le_sq h1 hR.le)
  rw [Finset.mem_Icc]
  exact ⟨Int.floor_le_floor (div_le_div_of_nonneg_right h2.1 ha.le),
    Int.floor_le_floor (div_le_div_of_nonneg_right h2.2 ha.le)⟩

/-- **Theorem 3.3(4), example of a finite uniform stiffness.** Hard-core exclusion, a finite interaction range `Rint` and
bounded angular derivatives of the drift bound `C_F^sharp` by a constant that depends on nothing else. -/
theorem CFsharp_le_of_hardCore {p d : ℕ} {rhc Rint B : ℝ} (hr : 0 < rhc) (hR : 0 < Rint) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι W : Type) [Fintype ι] [DecidableEq ι] [MeasurableSpace W] (X : Model p d ι W),
      X.Admissible → X.HardCore rhc →
      (∀ a i j q, OnSph q.1 → i ≠ j → |X.dF a i j q| ≤ B) →
      (∀ a i j q, OnSph q.1 → i ≠ j → Rint ^ 2 < sq (X.dvec q.2 i j) → X.dF a i j q = 0) →
      X.CFsharp ≤ ENNReal.ofReal C := by
  obtain ⟨n0, hn0⟩ := card_neighbours_le d hr hR
  refine ⟨(n0 + 1) * (B * Rint ^ 2), by positivity, ?_⟩
  intro ι W _ _ _ X hX hhc hbd hrange
  have hb : (0 : ℝ) ≤ n0 * (B * Rint ^ 2) := by positivity
  have hess : essSup (fun w => ⨆ s : {s : Conf p ι // OnSph s}, ⨆ i : ι, ⨆ a : Fin (p + 1),
      ENNReal.ofReal (Model.lamMax (Matrix.of fun c c' =>
        ∑ j with j ≠ i, |X.dF a i j (s.1, w)| * (X.dvec w i j c * X.dvec w i j c')))) X.base ≤
      ENNReal.ofReal (n0 * (B * Rint ^ 2)) := by
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [hhc] with w hw
    refine iSup_le fun s => iSup_le fun i => iSup_le fun a => ENNReal.ofReal_le_ofReal ?_
    refine StiffAux.lamMax_le hb fun u hu => ?_
    simp only [Matrix.of_apply]
    rw [StiffAux.qf_rankOne _ (fun j => |X.dF a i j (s.1, w)|) (fun j => X.dvec w i j) u]
    set t : Finset ι := Finset.univ.filter fun j => j ≠ i ∧ sq (X.dvec w i j) ≤ Rint ^ 2 with ht
    have hcard : t.card ≤ n0 := hn0 X.Len hX.Len_pos ι (X.pos w) hw i t fun j hj =>
      (Finset.mem_filter.mp hj).2.2
    have hsub : ∑ j with j ≠ i, |X.dF a i j (s.1, w)| * (∑ c, u c * X.dvec w i j c) ^ 2 =
        ∑ j ∈ t, |X.dF a i j (s.1, w)| * (∑ c, u c * X.dvec w i j c) ^ 2 := by
      symm
      refine Finset.sum_subset (fun j hj => ?_) fun j hj hjt => ?_
      · simp only [ht, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.1
      · simp only [ht, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hj hjt
        rw [hrange a i j (s.1, w) s.2 (Ne.symm hj) (hjt hj), abs_zero, zero_mul]
    rw [hsub]
    calc ∑ j ∈ t, |X.dF a i j (s.1, w)| * (∑ c, u c * X.dvec w i j c) ^ 2 ≤ ∑ _j ∈ t, B * Rint ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := (Finset.mem_filter.mp hj).2
          have hcs : (∑ c, u c * X.dvec w i j c) ^ 2 ≤ Rint ^ 2 := by
            refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
            have hu' : ∑ c, u c ^ 2 = 1 := hu
            rw [hu', one_mul]
            exact hj'.2
          exact mul_le_mul (hbd a i j (s.1, w) s.2 (Ne.symm hj'.1)) hcs (sq_nonneg _) hB.le
      _ = t.card * (B * Rint ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ n0 * (B * Rint ^ 2) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hhalf : (1 / 2 : ℝ≥0∞) ≤ 1 := by
    rw [one_div]
    exact ENNReal.inv_le_one.mpr one_le_two
  calc X.CFsharp ≤ 1 * ENNReal.ofReal (n0 * (B * Rint ^ 2)) := mul_le_mul' hhalf hess
    _ ≤ ENNReal.ofReal ((n0 + 1) * (B * Rint ^ 2)) := by
      rw [one_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-! ## Averages over random signs -/

/-- The sign `±1` of a Boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

section SignAvg

variable {β : Type} [Fintype β] [DecidableEq β]

theorem signAvg_const_mul (a : ℝ) (f : (β → Bool) → ℝ) : signAvg (fun ξ => a * f ξ) = a * signAvg f := by
  rw [signAvg, signAvg, ← Finset.mul_sum, mul_div_assoc]

theorem signAvg_sum {γ : Type} (t : Finset γ) (f : γ → (β → Bool) → ℝ) :
    signAvg (fun ξ => ∑ x ∈ t, f x ξ) = ∑ x ∈ t, signAvg (f x) := by
  simp only [signAvg]
  rw [Finset.sum_comm, Finset.sum_div]

/-- Independent signs are orthonormal. -/
theorem signAvg_sgn_mul (x y : β) : signAvg (fun ξ => sgn (ξ x) * sgn (ξ y)) = if x = y then 1 else 0 := by
  split_ifs with h
  · subst h
    simp only [signAvg, sgn_mul_self, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
    simp
  · have hflip : Function.Involutive fun ξ : β → Bool => Function.update ξ x (!ξ x) := by
      intro ξ
      funext z
      by_cases hz : z = x
      · subst hz; simp
      · simp [Function.update_of_ne hz]
    have h1 : ∑ ξ : β → Bool, sgn (ξ x) * sgn (ξ y) = ∑ ξ : β → Bool, -(sgn (ξ x) * sgn (ξ y)) := by
      rw [← Equiv.sum_comp hflip.toPerm]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      simp only [Function.Involutive.coe_toPerm, Function.update_self, Function.update_of_ne (Ne.symm h), sgn_not]
      ring
    rw [Finset.sum_neg_distrib] at h1
    rw [signAvg, show ∑ ξ : β → Bool, sgn (ξ x) * sgn (ξ y) = 0 by linarith, zero_div]

/-- The mean square of a random sum with independent signs. -/
theorem signAvg_norm_sq (w : β → ℂ) :
    signAvg (fun ξ => ‖∑ x, w x * (sgn (ξ x) : ℂ)‖ ^ 2) = ∑ x, ‖w x‖ ^ 2 := by
  have h : ∀ ξ : β → Bool, ‖∑ x, w x * (sgn (ξ x) : ℂ)‖ ^ 2 =
      ∑ x, ∑ y, (w x * conj (w y)).re * (sgn (ξ x) * sgn (ξ y)) := by
    intro ξ
    have h1 : ((‖∑ x, w x * (sgn (ξ x) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        ∑ x, ∑ y, w x * conj (w y) * ((sgn (ξ x) * sgn (ξ y) : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, Complex.conj_ofReal]
      push_cast
      ring
    have h2 := congrArg Complex.re h1
    rw [Complex.ofReal_re, Complex.re_sum] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun y _ => Complex.re_mul_ofReal _ _
  simp only [h, signAvg_sum, signAvg_const_mul, signAvg_sgn_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

end SignAvg

/-! ## The ring of `2n` sites with random bond currents on every second bond -/

section Ring

variable {n : ℕ}

/-- The parity of a site. -/
def par (n : ℕ) : ZMod (2 * n) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)

theorem par_sub_one (j : ZMod (2 * n)) : par n (j - 1) = 0 ↔ ¬ par n j = 0 := by
  rw [map_sub, map_one]
  generalize par n j = x
  revert x
  decide

theorem par_add_one (j : ZMod (2 * n)) : par n (j + 1) = 0 ↔ ¬ par n j = 0 := by
  rw [map_add, map_one]
  generalize par n j = x
  revert x
  decide

theorem norm_sq_inv_sqrt_mul (x : ℂ) :
    ‖((√(2 * n : ℝ))⁻¹ : ℝ) * x‖ ^ 2 = (2 * n : ℝ)⁻¹ * ‖x‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity)]

variable [NeZero n]

/-- Half of the sites are even. -/
theorem card_even : ((Finset.univ.filter fun j : ZMod (2 * n) => par n j = 0).card : ℝ) = n := by
  have h1 : ∑ j : ZMod (2 * n), (if par n j = 0 then (1 : ℝ) else 0) =
      ∑ j : ZMod (2 * n), if par n j = 0 then (0 : ℝ) else 1 := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * n)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Equiv.coe_addRight, par_add_one]
    by_cases h : par n j = 0 <;> simp [h]
  have h2 : ∑ j : ZMod (2 * n), (if par n j = 0 then (1 : ℝ) else 0) +
      ∑ j : ZMod (2 * n), (if par n j = 0 then (0 : ℝ) else 1) = 2 * n := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ =>
      show ((if par n j = 0 then (1 : ℝ) else 0) + if par n j = 0 then (0 : ℝ) else 1) = 1 by split_ifs <;> norm_num]
    simp [ZMod.card]
  rw [Finset.sum_boole] at h1 h2
  linarith

/-- The weight of the even site `j` in the Fourier sum with the wavenumber `z`. -/
def evw (z j : ZMod (2 * n)) : ℂ := if par n j = 0 then ZMod.stdAddChar (z * j) else 0

theorem norm_stdAddChar (x : ZMod (2 * n)) : ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := AddChar.norm_apply _ _

theorem sum_norm_evw (z : ZMod (2 * n)) : ∑ j, ‖evw z j‖ ^ 2 = n := by
  rw [← card_even (n := n), ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold evw
  split_ifs
  · rw [norm_stdAddChar, one_pow]
  · simp

theorem norm_one_add_stdAddChar (z : ZMod (2 * n)) :
    ‖1 + (ZMod.stdAddChar z : ℂ)‖ ^ 2 = 2 * (1 + Real.cos (2 * Real.pi * (z.valMinAbs : ℝ) / (2 * n))) := by
  have h : (ZMod.stdAddChar z : ℂ) =
      Complex.exp ((2 * Real.pi * (z.valMinAbs : ℝ) / (2 * n) : ℝ) * Complex.I) := by
    conv_lhs => rw [← ZMod.coe_valMinAbs z]
    rw [ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  rw [h, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * (z.valMinAbs : ℝ) / (2 * n))]

/-- The Fourier sum of a field that has the same value `ξ_x` at the sites `x` and `x + 1`, `x` even. -/
theorem sum_pairs (z : ZMod (2 * n)) (g : ZMod (2 * n) → ℂ) :
    ∑ j, (ZMod.stdAddChar (z * j) : ℂ) * (if par n j = 0 then g j else g (j - 1)) =
      (1 + (ZMod.stdAddChar z : ℂ)) * ∑ j, evw z j * g j := by
  have h1 : ∀ j, (ZMod.stdAddChar (z * j) : ℂ) * (if par n j = 0 then g j else g (j - 1)) =
      evw z j * g j + if par n j = 0 then 0 else (ZMod.stdAddChar (z * j) : ℂ) * g (j - 1) := by
    intro j
    unfold evw
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib, add_mul, one_mul]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * n))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.coe_addRight, par_add_one, evw, add_sub_cancel_right]
  by_cases h : par n j = 0
  · simp only [h, not_true_eq_false, ite_false, ite_true]
    rw [mul_add, mul_one, AddChar.map_add_eq_mul]
    ring
  · simp [h]

end Ring

/-- **Theorem 3.5, remark on vector currents.** On a ring of `2n` sites there are fixed unit spins `s_j` and random tangent
velocities `v_j = 𝒥_j - 𝒥_{j-1}` that are divergences of ambient vector bond currents with spectrum at most `1`, while the
spectrum of the Killing-projected velocities is `1 + cos k`, which tends to `2` and not to `0` as `k → 0`. -/
theorem ambient_conservation_insufficient (p n : ℕ) [NeZero n] :
    ∃ (s : ZMod (2 * n) → E p) (Jb v : (ZMod (2 * n) → Bool) → ZMod (2 * n) → E p),
      (∀ j, ‖s j‖ = 1) ∧ (∀ ξ j, ⟪s j, v ξ j⟫ = 0) ∧ (∀ ξ j, v ξ j = Jb ξ j - Jb ξ (j - 1)) ∧
      (∀ z : ZMod (2 * n), signAvg (fun ξ => ∑ c, ‖((√(2 * n : ℝ))⁻¹ : ℝ) *
        ∑ j, (ZMod.stdAddChar (z * j) : ℂ) * (Jb ξ j c : ℂ)‖ ^ 2) ≤ 1) ∧
      ∀ z : ZMod (2 * n), signAvg (fun ξ => ‖((√(2 * n : ℝ))⁻¹ : ℝ) *
        ∑ j, (ZMod.stdAddChar (z * j) : ℂ) * (⟪kill 0 (s j), v ξ j⟫ : ℂ)‖ ^ 2) =
          1 + Real.cos (2 * Real.pi * (z.valMinAbs : ℝ) / (2 * n)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  set s : ZMod (2 * n) → E p := fun j => EuclideanSpace.single 0 (if par n j = 0 then (1 : ℝ) else -1) with hs
  set Jb : (ZMod (2 * n) → Bool) → ZMod (2 * n) → E p := fun ξ j =>
    EuclideanSpace.single 1 (if par n j = 0 then sgn (ξ j) else 0) with hJ
  have hv : ∀ ξ j, Jb ξ j - Jb ξ (j - 1) =
      EuclideanSpace.single 1 (if par n j = 0 then sgn (ξ j) else -sgn (ξ (j - 1))) := by
    intro ξ j
    simp only [hJ, par_sub_one]
    by_cases h : par n j = 0 <;> ext c <;> by_cases hc : c = 1 <;> simp [h, hc]
  refine ⟨s, Jb, fun ξ j => Jb ξ j - Jb ξ (j - 1), fun j => ?_, fun ξ j => ?_, fun ξ j => rfl, fun z => ?_, fun z => ?_⟩
  · simp only [hs]
    split_ifs <;> simp
  · simp only [hv, hs, EuclideanSpace.inner_single_left]
    simp
  · -- only the component `1` of the bond currents contributes
    have h1 : ∀ ξ, ∑ c, ‖((√(2 * n : ℝ))⁻¹ : ℝ) * ∑ j, (ZMod.stdAddChar (z * j) : ℂ) * (Jb ξ j c : ℂ)‖ ^ 2 =
        (2 * n : ℝ)⁻¹ * ‖∑ j, evw z j * (sgn (ξ j) : ℂ)‖ ^ 2 := by
      intro ξ
      simp only [norm_sq_inv_sqrt_mul]
      rw [← Finset.mul_sum, Finset.sum_eq_single (1 : Fin (p + 2))]
      · refine congrArg (fun x : ℂ => (2 * n : ℝ)⁻¹ * ‖x‖ ^ 2) (Finset.sum_congr rfl fun j _ => ?_)
        simp only [hJ, evw]
        split_ifs <;> simp
      · intro c _ hc
        have : ∀ j, Jb ξ j c = 0 := fun j => by simp [hJ, hc]
        simp [this]
      · simp
    simp only [h1]
    rw [signAvg_const_mul, signAvg_norm_sq, sum_norm_evw, mul_inv, mul_assoc, inv_mul_cancel₀ hn.ne']
    norm_num
  · have hk : ∀ ξ j, ⟪kill 0 (s j), Jb ξ j - Jb ξ (j - 1)⟫ =
        if par n j = 0 then sgn (ξ j) else sgn (ξ (j - 1)) := by
      intro ξ j
      rw [hv, EuclideanSpace.inner_single_right]
      simp only [kill, hs]
      by_cases h : par n j = 0 <;> simp [h]
    have h1 : ∀ ξ, ‖((√(2 * n : ℝ))⁻¹ : ℝ) *
        ∑ j, (ZMod.stdAddChar (z * j) : ℂ) * (⟪kill 0 (s j), Jb ξ j - Jb ξ (j - 1)⟫ : ℂ)‖ ^ 2 =
        ((2 * n : ℝ)⁻¹ * ‖1 + (ZMod.stdAddChar z : ℂ)‖ ^ 2) * ‖∑ j, evw z j * (sgn (ξ j) : ℂ)‖ ^ 2 := by
      intro ξ
      rw [norm_sq_inv_sqrt_mul, mul_assoc, ← mul_pow, ← norm_mul,
        ← sum_pairs z fun j => (sgn (ξ j) : ℂ)]
      refine congrArg (fun x : ℂ => (2 * n : ℝ)⁻¹ * ‖x‖ ^ 2) (Finset.sum_congr rfl fun j _ => ?_)
      rw [hk]
      split_ifs <;> rfl
    simp only [h1]
    rw [signAvg_const_mul, signAvg_norm_sq, sum_norm_evw, norm_one_add_stdAddChar]
    field_simp

end NoneqMW
