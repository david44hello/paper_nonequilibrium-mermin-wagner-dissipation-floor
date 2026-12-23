-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Defs
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Order.Interval.Finset.Box
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Lattice sums with power-law weights
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace NoneqMW

/-! ## Sums over square shells -/

/-- The sup norm `max_c |r_c|` of the minimum-image representative. -/
def shell {d L : ℕ} (r : Fin d → ZMod L) : ℕ := Finset.univ.sup fun c => (r c).valMinAbs.natAbs

lemma shell_le {d L : ℕ} [NeZero L] (r : Fin d → ZMod L) : shell r ≤ L :=
  Finset.sup_le fun c _ => ((r c).natAbs_valMinAbs_le).trans (Nat.div_le_self _ _)

lemma natAbs_le_shell {d L : ℕ} (r : Fin d → ZMod L) (c : Fin d) : (r c).valMinAbs.natAbs ≤ shell r :=
  Finset.le_sup (f := fun c => (r c).valMinAbs.natAbs) (Finset.mem_univ c)

lemma one_le_shell {d L : ℕ} {r : Fin d → ZMod L} (hr : r ≠ 0) : 1 ≤ shell r := by
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hr
  refine le_trans ?_ (natAbs_le_shell r c)
  rw [Nat.one_le_iff_ne_zero, Ne, Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero]
  exact hc

lemma cast_valMinAbs_sq {L : ℕ} (x : ZMod L) : (x.valMinAbs : ℝ) ^ 2 = (x.valMinAbs.natAbs : ℝ) ^ 2 := by
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- `|r|² ≤ d (max_c |r_c|)²` -/
lemma sum_sq_le_shell {d L : ℕ} (r : Fin d → ZMod L) :
    ∑ c, ((r c).valMinAbs : ℝ) ^ 2 ≤ d * (shell r : ℝ) ^ 2 := by
  calc ∑ c, ((r c).valMinAbs : ℝ) ^ 2 ≤ ∑ _c : Fin d, (shell r : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [cast_valMinAbs_sq]
        have := natAbs_le_shell r c
        gcongr
    _ = d * (shell r : ℝ) ^ 2 := by simp

/-- `(max_c |r_c|)² ≤ |r|²` -/
lemma shell_sq_le_sum {d L : ℕ} {r : Fin d → ZMod L} (hr : r ≠ 0) :
    (shell r : ℝ) ^ 2 ≤ ∑ c, ((r c).valMinAbs : ℝ) ^ 2 := by
  obtain ⟨c₀, -⟩ := Function.ne_iff.mp hr
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨c₀, Finset.mem_univ _⟩
    fun c => (r c).valMinAbs.natAbs
  have : (shell r : ℝ) ^ 2 = ((r c).valMinAbs : ℝ) ^ 2 := by
    rw [cast_valMinAbs_sq, shell, hc]
  rw [this]
  exact Finset.single_le_sum (f := fun c => ((r c).valMinAbs : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)

/-- In one dimension a shell has at most two points. -/
lemma card_shell_one {L : ℕ} [NeZero L] (n : ℕ) :
    (Finset.univ.filter fun r : Fin 1 → ZMod L => shell r = n).card ≤ 2 := by
  have h : (Finset.univ.filter fun r : Fin 1 → ZMod L => shell r = n).card ≤ ({(n : ℤ), -(n : ℤ)} : Finset ℤ).card := by
    refine Finset.card_le_card_of_injOn (fun r => (r 0).valMinAbs) ?_ ?_
    · intro r hr
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, shell, Finset.univ_unique,
        Finset.sup_singleton, Fin.default_eq_zero, Fin.isValue] at hr
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    · intro r _ r' _ h
      ext c
      rw [Subsingleton.elim c 0, ZMod.injective_valMinAbs h]
  exact h.trans Finset.card_le_two

/-- In two dimensions the shell of radius `n ≥ 1` has at most `8 n` points. -/
lemma card_shell_two {L : ℕ} [NeZero L] {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun r : Fin 2 → ZMod L => shell r = n).card ≤ 8 * n := by
  rw [← Int.card_box (by omega : n ≠ 0)]
  refine Finset.card_le_card_of_injOn (fun r => ((r 0).valMinAbs, (r 1).valMinAbs)) ?_ ?_
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr
    simp only [Finset.mem_coe, Int.mem_box]
    rw [← hr]
    apply le_antisymm
    · exact max_le (natAbs_le_shell r 0) (natAbs_le_shell r 1)
    · refine Finset.sup_le fun c _ => ?_
      fin_cases c
      · exact le_max_left _ _
      · exact le_max_right _ _
  · intro r _ r' _ h
    simp only [Prod.mk.injEq] at h
    funext c
    fin_cases c
    · exact ZMod.injective_valMinAbs h.1
    · exact ZMod.injective_valMinAbs h.2

lemma card_shell {d L : ℕ} [NeZero L] (hd : d = 1 ∨ d = 2) {n : ℕ} (hn : 1 ≤ n) :
    ((Finset.univ.filter fun r : Fin d → ZMod L => shell r = n).card : ℝ) ≤ 8 * (n : ℝ) ^ (d - 1) := by
  rcases hd with rfl | rfl
  · have := card_shell_one (L := L) n
    have h : ((Finset.univ.filter fun r : Fin 1 → ZMod L => shell r = n).card : ℝ) ≤ 2 := by exact_mod_cast this
    simp only [tsub_self, pow_zero, mul_one]
    linarith
  · have := card_shell_two (L := L) hn
    simp only [Nat.add_one_sub_one, pow_one]
    exact_mod_cast this

/-- A sum over the punctured torus of a function of the shell radius is at most a sum over radii. -/
lemma sum_shell_le {d L : ℕ} [NeZero L] (hd : d = 1 ∨ d = 2) {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) :
    ∑ r : Fin d → ZMod L with r ≠ 0, g (shell r) ≤ 8 * ∑ n ∈ Finset.Icc 1 L, (n : ℝ) ^ (d - 1) * g n := by
  rw [← Finset.sum_fiberwise_of_maps_to' (t := Finset.Icc 1 L) (g := shell)
    (fun r hr => Finset.mem_Icc.mpr ⟨one_le_shell (Finset.mem_filter.mp hr).2, shell_le r⟩) g, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (card_shell (L := L) hd (Finset.mem_Icc.mp hn).1)) (hg n)
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))

/-! ## The summand -/

/-- `(1 - cos(k · x)) |x|^{-s} ≤ min(2, |k|² n²) n^{-s}` when `n ≤ |x| ≤ √2 n`. -/
lemma summand_le {d : ℕ} (k x : Fin d → ℝ) {n s : ℝ} (hn : 0 < n) (h1 : n ^ 2 ≤ ∑ c, x c ^ 2)
    (h2 : ∑ c, x c ^ 2 ≤ 2 * n ^ 2) (hs : 0 ≤ s) :
    (1 - Real.cos (∑ c, k c * x c)) * √(∑ c, x c ^ 2) ^ (-s) ≤ min 2 (sq k * n ^ 2) * n ^ (-s) := by
  have hk : 0 ≤ sq k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : n ≤ √(∑ c, x c ^ 2) := Real.le_sqrt_of_sq_le h1
  have hcs : (∑ c, k c * x c) ^ 2 ≤ sq k * ∑ c, x c ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  refine mul_le_mul (le_min ?_ ?_) (Real.rpow_le_rpow_of_nonpos hn hle (by linarith))
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (le_min (by norm_num) (by positivity))
  · linarith [Real.neg_one_le_cos (∑ c, k c * x c)]
  · have h3 := Real.one_sub_sq_div_two_le_cos (x := ∑ c, k c * x c)
    have h4 : sq k * ∑ c, x c ^ 2 ≤ sq k * (2 * n ^ 2) := mul_le_mul_of_nonneg_left h2 hk
    linarith

/-- The lattice sum is at most a sum over shell radii. -/
lemma lattice_sum_le_shells {d L : ℕ} [NeZero L] (hd : d = 1 ∨ d = 2) (k : Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∑ r : Fin d → ZMod L with r ≠ 0, (1 - Real.cos (∑ c, k c * ((r c).valMinAbs : ℝ))) *
        √(∑ c, ((r c).valMinAbs : ℝ) ^ 2) ^ (-s) ≤
      8 * ∑ n ∈ Finset.Icc 1 L, (n : ℝ) ^ (d - 1) * (min 2 (sq k * (n : ℝ) ^ 2) * (n : ℝ) ^ (-s)) := by
  have hk : 0 ≤ sq k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans (Finset.sum_le_sum fun r hr => ?_)
    (sum_shell_le hd (g := fun n => min 2 (sq k * (n : ℝ) ^ 2) * (n : ℝ) ^ (-s)) fun n => by positivity)
  have hr' : r ≠ 0 := (Finset.mem_filter.mp hr).2
  have hpos : (0 : ℝ) < shell r := by exact_mod_cast one_le_shell hr'
  refine summand_le k (fun c => ((r c).valMinAbs : ℝ)) hpos (shell_sq_le_sum hr')
    ((sum_sq_le_shell r).trans ?_) hs
  have : (d : ℝ) ≤ 2 := by rcases hd with rfl | rfl <;> norm_num
  gcongr

/-! ## Sums over radii -/

/-- `∑_{n ≤ M} n^{p - 1} ≤ M^p / p` for `0 < p ≤ 1`. -/
lemma sum_rpow_le {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (p - 1) ≤ (M : ℝ) ^ p / p := by
  induction M with
  | zero => simp [Real.zero_rpow hp.ne']
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have h1 : (-1 : ℝ) ≤ -1 / ((M : ℝ) + 1) := by
      rw [le_div_iff₀ hM]; linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    have hb := rpow_one_add_le_one_add_mul_self h1 hp.le hp'
    have h2 : (M : ℝ) ^ p = ((M : ℝ) + 1) ^ p * (1 + -1 / ((M : ℝ) + 1)) ^ p := by
      rw [← Real.mul_rpow hM.le (by linarith)]
      congr 1
      field_simp
      ring
    have h3 : (M : ℝ) ^ p ≤ ((M : ℝ) + 1) ^ p - p * ((M : ℝ) + 1) ^ (p - 1) := by
      rw [h2, Real.rpow_sub_one hM.ne']
      calc ((M : ℝ) + 1) ^ p * (1 + -1 / ((M : ℝ) + 1)) ^ p
          ≤ ((M : ℝ) + 1) ^ p * (1 + p * (-1 / ((M : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hM.le _)
        _ = _ := by ring
    push_cast
    calc _ ≤ (M : ℝ) ^ p / p + ((M : ℝ) + 1) ^ (p - 1) := by gcongr
      _ ≤ (((M : ℝ) + 1) ^ p - p * ((M : ℝ) + 1) ^ (p - 1)) / p + ((M : ℝ) + 1) ^ (p - 1) := by gcongr
      _ = _ := by field_simp; ring

/-- `∑_{n > x} n^{-ν} ≤ 2 x^{1 - ν}` for `ν ≥ 2` and `x > 0`. -/
lemma sum_tail_le {ν x : ℝ} (hν : 2 ≤ ν) (hx : 0 < x) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N with ¬ n ≤ ⌊x⌋₊, (n : ℝ) ^ (-ν) ≤ 2 * x ^ (1 - ν) := by
  have hterm : ∀ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n ≤ ⌊x⌋₊),
      (n : ℝ) ^ (-ν) ≤ x ^ (2 - ν) * ((n : ℝ) ^ 2)⁻¹ := by
    intro n hn
    have hxn : x < n := (Nat.floor_lt hx.le).mp (not_le.mp (Finset.mem_filter.mp hn).2)
    have hn0 : (0 : ℝ) < n := hx.trans hxn
    have h1 : (n : ℝ) ^ (-ν) = (n : ℝ) ^ (2 - ν) * ((n : ℝ) ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]
      congr 1
      push_cast
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hx hxn.le (by linarith)) (by positivity)
  have hsub : (Finset.Icc 1 N).filter (fun n => ¬ n ≤ ⌊x⌋₊) ⊆ Finset.Ioo ⌊x⌋₊ (N + 1) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo] at hn ⊢
    omega
  calc _ ≤ ∑ n ∈ Finset.Icc 1 N with ¬ n ≤ ⌊x⌋₊, x ^ (2 - ν) * ((n : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hterm
    _ = x ^ (2 - ν) * ∑ n ∈ Finset.Icc 1 N with ¬ n ≤ ⌊x⌋₊, ((n : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ x ^ (2 - ν) * ∑ n ∈ Finset.Ioo ⌊x⌋₊ (N + 1), ((n : ℝ) ^ 2)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx.le _)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ x ^ (2 - ν) * (2 / (⌊x⌋₊ + 1)) :=
        mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le _ _) (Real.rpow_nonneg hx.le _)
    _ ≤ x ^ (2 - ν) * (2 / x) := by
        have := (Nat.lt_floor_add_one x).le
        gcongr
    _ = 2 * x ^ (1 - ν) := by
        rw [show (1 : ℝ) - ν = 2 - ν - 1 by ring, Real.rpow_sub_one hx.ne']
        ring

/-- The split at the radius `1/κ`: `∑_n min(2, κ² n²) n^{-ν} ≤ κ² ∑_{n ≤ 1/κ} n^{2 - ν} + 4 κ^{ν - 1}`. -/
lemma sum_radii_le {ν κ : ℝ} (hν : 2 ≤ ν) (hκ : 0 < κ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, min 2 (κ ^ 2 * (n : ℝ) ^ 2) * (n : ℝ) ^ (-ν) ≤
      κ ^ 2 * ∑ n ∈ Finset.Icc 1 ⌊κ⁻¹⌋₊, (n : ℝ) ^ (2 - ν) + 4 * κ ^ (ν - 1) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n => n ≤ ⌊κ⁻¹⌋₊)]
  refine add_le_add ?_ ?_
  · have hsub : (Finset.Icc 1 N).filter (fun n => n ≤ ⌊κ⁻¹⌋₊) ⊆ Finset.Icc 1 ⌊κ⁻¹⌋₊ := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      omega
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun n hn => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
    have hn0 : (0 : ℝ) < n := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      exact_mod_cast this
    have h1 : (n : ℝ) ^ (2 - ν) = (n : ℝ) ^ 2 * (n : ℝ) ^ (-ν) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn0]
      congr 1
    rw [h1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  · calc _ ≤ ∑ n ∈ Finset.Icc 1 N with ¬ n ≤ ⌊κ⁻¹⌋₊, 2 * (n : ℝ) ^ (-ν) :=
          Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = 2 * ∑ n ∈ Finset.Icc 1 N with ¬ n ≤ ⌊κ⁻¹⌋₊, (n : ℝ) ^ (-ν) := by rw [Finset.mul_sum]
      _ ≤ 2 * (2 * κ⁻¹ ^ (1 - ν)) := by
          have := sum_tail_le hν (inv_pos.mpr hκ) N
          gcongr
      _ = 4 * κ ^ (ν - 1) := by
          rw [Real.inv_rpow hκ.le, ← Real.rpow_neg hκ.le, neg_sub]
          ring

/-- `κ² ∑_{n ≤ 1/κ} n^{2 - ν} ≤ κ^{ν - 1} / (3 - ν)` for `2 ≤ ν < 3`. -/
lemma sum_inner_power_le {ν κ : ℝ} (hν : 2 ≤ ν) (hν' : ν < 3) (hκ : 0 < κ) :
    κ ^ 2 * ∑ n ∈ Finset.Icc 1 ⌊κ⁻¹⌋₊, (n : ℝ) ^ (2 - ν) ≤ κ ^ (ν - 1) / (3 - ν) := by
  have hp : 0 < 3 - ν := by linarith
  have h1 := sum_rpow_le hp (by linarith) ⌊κ⁻¹⌋₊
  rw [show 3 - ν - 1 = 2 - ν by ring] at h1
  have h2 : (⌊κ⁻¹⌋₊ : ℝ) ^ (3 - ν) ≤ κ⁻¹ ^ (3 - ν) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (inv_pos.mpr hκ).le) hp.le
  calc _ ≤ κ ^ 2 * (κ⁻¹ ^ (3 - ν) / (3 - ν)) := by
        have := h1.trans (div_le_div_of_nonneg_right h2 hp.le)
        gcongr
    _ = κ ^ (ν - 1) / (3 - ν) := by
        rw [Real.inv_rpow hκ.le, ← Real.rpow_neg hκ.le, ← mul_div_assoc, ← Real.rpow_natCast,
          ← Real.rpow_add hκ]
        congr 2
        push_cast
        ring

/-- `∑_{n ≤ 1/κ} 1/n ≤ 1 + |ln Λ| + ln(Λ/κ)` for `0 < κ ≤ Λ`. -/
lemma sum_inner_log_le {κ Λ : ℝ} (hκ : 0 < κ) (hκΛ : κ ≤ Λ) :
    ∑ n ∈ Finset.Icc 1 ⌊κ⁻¹⌋₊, (n : ℝ) ^ (2 - 3 : ℝ) ≤ 1 + |Real.log Λ| + Real.log (Λ / κ) := by
  have hΛ : 0 < Λ := hκ.trans_le hκΛ
  have hlog : 0 ≤ Real.log (Λ / κ) := Real.log_nonneg ((one_le_div hκ).mpr hκΛ)
  rcases lt_or_ge κ⁻¹ 1 with h | h
  · rw [Nat.floor_eq_zero.mpr h]
    simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]
    positivity
  · have h1 := harmonic_floor_le_one_add_log κ⁻¹ h
    have h2 : ∑ n ∈ Finset.Icc 1 ⌊κ⁻¹⌋₊, (n : ℝ) ^ (2 - 3 : ℝ) = ((harmonic ⌊κ⁻¹⌋₊ : ℚ) : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [show (2 - 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [h2]
    refine h1.trans ?_
    rw [Real.log_inv, Real.log_div hΛ.ne' hκ.ne']
    linarith [neg_abs_le (Real.log Λ)]

/-! ## The two lattice sums -/

/-- `∑_{r ≠ 0} (1 - cos(k · r)) |r|^{-ν} ≤ C |k|^{ν - 1}` in one dimension, uniformly in the side `L`. The sum runs over
the torus, with the minimum-image representative of `r`. -/
theorem lattice_sum_power {ν : ℝ} (hν : 2 ≤ ν) (hν' : ν < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (k : Fin 1 → ℝ),
      ∑ r : Fin 1 → ZMod L with r ≠ 0, (1 - Real.cos (∑ c, k c * ((r c).valMinAbs : ℝ))) *
        √(∑ c, ((r c).valMinAbs : ℝ) ^ 2) ^ (-ν) ≤ C * √(sq k) ^ (ν - 1) := by
  have hp : 0 < 3 - ν := by linarith
  refine ⟨8 * (1 / (3 - ν) + 4), by positivity, fun L _ k => ?_⟩
  have hk : 0 ≤ sq k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine (lattice_sum_le_shells (Or.inl rfl) k (by linarith : 0 ≤ ν)).trans ?_
  rcases hk.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp [Real.zero_rpow (by linarith : ν - 1 ≠ 0)]
  · have hκ : 0 < √(sq k) := Real.sqrt_pos.mpr hpos
    have h1 := sum_radii_le hν hκ L
    have h2 := sum_inner_power_le hν hν' hκ
    rw [Real.sq_sqrt hk] at h1 h2
    simp only [tsub_self, pow_zero, one_mul]
    calc _ ≤ 8 * (√(sq k) ^ (ν - 1) / (3 - ν) + 4 * √(sq k) ^ (ν - 1)) := by linarith
      _ = _ := by ring

/-- `∑_{r ≠ 0} (1 - cos(k · r)) |r|^{-(d+2)} ≤ C |k|² ln(eΛ/|k|)` for `0 < |k| ≤ Λ` in one and two dimensions, uniformly
in the side `L`. -/
theorem lattice_sum_log {d : ℕ} (hd : d = 1 ∨ d = 2) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (k : Fin d → ℝ), 0 < sq k → sq k ≤ Λ ^ 2 →
      ∑ r : Fin d → ZMod L with r ≠ 0, (1 - Real.cos (∑ c, k c * ((r c).valMinAbs : ℝ))) *
        √(∑ c, ((r c).valMinAbs : ℝ) ^ 2) ^ (-((d : ℝ) + 2)) ≤ C * sq k * Real.log (Real.exp 1 * Λ / √(sq k)) := by
  refine ⟨8 * (5 + |Real.log Λ|), by positivity, fun L _ k hpos hkΛ => ?_⟩
  have hκ : 0 < √(sq k) := Real.sqrt_pos.mpr hpos
  have hκΛ : √(sq k) ≤ Λ := Real.sqrt_le_iff.mpr ⟨hΛ.le, hkΛ⟩
  refine (lattice_sum_le_shells hd k (by positivity : (0 : ℝ) ≤ (d : ℝ) + 2)).trans ?_
  have hweight : ∀ n ∈ Finset.Icc 1 L, (n : ℝ) ^ (d - 1) * (min 2 (sq k * (n : ℝ) ^ 2) * (n : ℝ) ^ (-((d : ℝ) + 2))) =
      min 2 (sq k * (n : ℝ) ^ 2) * (n : ℝ) ^ (-3 : ℝ) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hd1 : 1 ≤ d := by omega
    rw [mul_left_comm, ← Real.rpow_natCast (n : ℝ) (d - 1), ← Real.rpow_add hn0]
    congr 2
    push_cast [hd1]
    ring
  rw [Finset.sum_congr rfl hweight]
  have h1 := sum_radii_le (by norm_num : (2 : ℝ) ≤ 3) hκ L
  have h2 := sum_inner_log_le hκ hκΛ
  have hlog : 0 ≤ Real.log (Λ / √(sq k)) := Real.log_nonneg ((one_le_div hκ).mpr hκΛ)
  have h3 : Real.log (Real.exp 1 * Λ / √(sq k)) = 1 + Real.log (Λ / √(sq k)) := by
    rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (div_pos hΛ hκ).ne', Real.log_exp]
  have h4 : √(sq k) ^ (3 - 1 : ℝ) = sq k := by
    rw [show (3 - 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt hpos.le]
  rw [Real.sq_sqrt hpos.le, h4] at h1
  rw [h3]
  have h5 := mul_le_mul_of_nonneg_left h2 hpos.le
  have h6 : 1 + |Real.log Λ| + Real.log (Λ / √(sq k)) + 4 ≤
      (5 + |Real.log Λ|) * (1 + Real.log (Λ / √(sq k))) := by
    nlinarith [mul_nonneg (abs_nonneg (Real.log Λ)) hlog]
  have h7 := mul_le_mul_of_nonneg_left h6 hpos.le
  linarith

end NoneqMW
