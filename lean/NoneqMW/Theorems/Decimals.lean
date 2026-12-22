-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Theorems.DecimalsAux

/-!
# The amplification on the square lattice at three values of the order parameter

The ratio of the two bounds is `PhiZ α · 2 (e^{2α} - 1)/π³` with `α = 4π (1 - m²)/m²`. For `m = 0.90` and `m = 0.95`
the value of `PhiZ` is enclosed with the polynomial bounds `Dec.lower_PhiZ` and `Dec.upper_PhiZ`. For `m = 0.50` the
parameter `α = 12π` is so large that the asymptotic form with its explicit error is enough.
-/

@[expose] public section

noncomputable section

namespace NoneqMW

namespace Dec

/-! ## The value of `PhiZ` at `m = 0.90` and `m = 0.95` -/

/-- An approximation of `10⁸ ((4 - y)² + 5.7)^(-1/2)` -/
def w90 : List ℤ := [21471042, 3945084, 620335, 76150, -5322, -5570, -760]

/-- An approximation of `10⁵ ((4 - y)² + 68)^(-1/2)` -/
def w95 : List ℤ := [10927, 517, -31, -6]

lemma PhiZ_90 {α : ℝ} (hα : α / (4 * Real.pi) = 19 / 81) (hα0 : 0 < α) : 0.2767 ≤ PhiZ α ∧ PhiZ α ≤ 0.2768 := by
  have hW : PosOn w90 := by decide +kernel
  have hE : PosOn (padd [-(10 * (10 ^ 8) ^ 2)] (psm 2 (pR 57 10 w90))) := by decide +kernel
  have hb : 81 * pavg w90 ≤ 19 * 10 ^ 8 := by decide +kernel
  have hL : 961374 * 10 ^ 21 ≤ pavg (pL 57 10 100000000 w90) := by decide +kernel
  have hU : 10000 * (pavg (pV w90) * (10 * (10 * (10 ^ 8) ^ 2) ^ 2) + pavg (pU 57 10 100000000 w90)) ≤
      82768 * (10 * 10 ^ 8 * (10 * (10 ^ 8) ^ 2) ^ 2) := by decide +kernel
  have hb' : 81 * (pavg w90 : ℝ) ≤ 19 * 10 ^ 8 := by exact_mod_cast hb
  have hL' : 961374 * 10 ^ 21 ≤ (pavg (pL 57 10 100000000 w90) : ℝ) := by exact_mod_cast hL
  have hU' : 10000 * ((pavg (pV w90) : ℝ) * (10 * (10 * (10 ^ 8) ^ 2) ^ 2) + (pavg (pU 57 10 100000000 w90) : ℝ)) ≤
      82768 * (10 * 10 ^ 8 * (10 * (10 ^ 8) ^ 2) ^ 2) := by exact_mod_cast hU
  have h1 := lower_PhiZ (T := 57) (Q := 10) (S := 100000000) (by norm_num) (by norm_num) (by norm_num) hα0 hW
  have h2 := upper_PhiZ (T := 57) (Q := 10) (S := 100000000) (α := α) (by norm_num) (by norm_num) (by norm_num) hW hE
    (by rw [hα]; push_cast; linarith)
  rw [hα] at h1
  push_cast at h1 h2
  constructor <;> linarith

lemma PhiZ_95 {α : ℝ} (hα : α / (4 * Real.pi) = 39 / 361) (hα0 : 0 < α) : 3.336 ≤ PhiZ α ∧ PhiZ α ≤ 3.337 := by
  have hW : PosOn w95 := by decide +kernel
  have hE : PosOn (padd [-(1 * (10 ^ 5) ^ 2)] (psm 2 (pR 68 1 w95))) := by decide +kernel
  have hb : 361 * pavg w95 ≤ 39 * 10 ^ 5 := by decide +kernel
  have hL : 1868227 * 10 ^ 10 ≤ pavg (pL 68 1 100000 w95) := by decide +kernel
  have hU : 1000 * (pavg (pV w95) * (1 * (1 * (10 ^ 5) ^ 2) ^ 2) + pavg (pU 68 1 100000 w95)) ≤
      11337 * (1 * 10 ^ 5 * (1 * (10 ^ 5) ^ 2) ^ 2) := by decide +kernel
  have hb' : 361 * (pavg w95 : ℝ) ≤ 39 * 10 ^ 5 := by exact_mod_cast hb
  have hL' : 1868227 * 10 ^ 10 ≤ (pavg (pL 68 1 100000 w95) : ℝ) := by exact_mod_cast hL
  have hU' : 1000 * ((pavg (pV w95) : ℝ) * (1 * (1 * (10 ^ 5) ^ 2) ^ 2) + (pavg (pU 68 1 100000 w95) : ℝ)) ≤
      11337 * (1 * 10 ^ 5 * (1 * (10 ^ 5) ^ 2) ^ 2) := by exact_mod_cast hU
  have h1 := lower_PhiZ (T := 68) (Q := 1) (S := 100000) (by norm_num) (by norm_num) (by norm_num) hα0 hW
  have h2 := upper_PhiZ (T := 68) (Q := 1) (S := 100000) (α := α) (by norm_num) (by norm_num) (by norm_num) hW hE
    (by rw [hα]; push_cast; linarith)
  rw [hα] at h1
  push_cast at h1 h2
  constructor <;> linarith

/-! ## Exponentials and `π³` -/

lemma pi_cube : 31.006 ≤ Real.pi ^ 3 ∧ Real.pi ^ 3 ≤ 31.0065 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  constructor
  · calc (31.006 : ℝ) ≤ 3.141592 ^ 3 := by norm_num
      _ ≤ _ := by gcongr
  · calc Real.pi ^ 3 ≤ 3.141593 ^ 3 := by gcongr
      _ ≤ _ := by norm_num

lemma exp_90 : 363.33 ≤ Real.exp (152 * Real.pi / 81) ∧ Real.exp (152 * Real.pi / 81) ≤ 363.35 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have h3 : Real.exp (152 * Real.pi / 81) = Real.exp (19 * Real.pi / 81) ^ 8 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h4 : (2.08948 : ℝ) ≤ Real.exp (19 * Real.pi / 81) := by
    refine le_trans ?_ ((Real.sum_le_exp_of_nonneg (x := 0.736916) (by norm_num) 12).trans
      (Real.exp_le_exp.2 (by linarith)))
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h5 : Real.exp (19 * Real.pi / 81) ≤ 2.08949 := by
    refine le_trans (Real.exp_le_exp.2 (show _ ≤ (0.736918 : ℝ) by linarith))
      ((Real.exp_bound' (x := 0.736918) (by norm_num) (by norm_num) (n := 12) (by norm_num)).trans ?_)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [h3]
  constructor
  · calc (363.33 : ℝ) ≤ 2.08948 ^ 8 := by norm_num
      _ ≤ _ := by gcongr
  · calc _ ≤ (2.08949 : ℝ) ^ 8 := by gcongr
      _ ≤ _ := by norm_num

lemma exp_95 : 15.1069 ≤ Real.exp (312 * Real.pi / 361) ∧ Real.exp (312 * Real.pi / 361) ≤ 15.1075 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have h3 : Real.exp (312 * Real.pi / 361) = Real.exp (78 * Real.pi / 361) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h4 : (1.97149 : ℝ) ≤ Real.exp (78 * Real.pi / 361) := by
    refine le_trans ?_ ((Real.sum_le_exp_of_nonneg (x := 0.678792) (by norm_num) 12).trans
      (Real.exp_le_exp.2 (by linarith)))
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h5 : Real.exp (78 * Real.pi / 361) ≤ 1.9715 := by
    refine le_trans (Real.exp_le_exp.2 (show _ ≤ (0.678794 : ℝ) by linarith))
      ((Real.exp_bound' (x := 0.678794) (by norm_num) (by norm_num) (n := 12) (by norm_num)).trans ?_)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [h3]
  constructor
  · calc (15.1069 : ℝ) ≤ 1.97149 ^ 4 := by norm_num
      _ ≤ _ := by gcongr
  · calc _ ≤ (1.9715 : ℝ) ^ 4 := by gcongr
      _ ≤ _ := by norm_num

/-- `α e^{-α}` is negligible at `α = 12π`. -/
lemma small_50 : 12 * Real.pi * Real.exp (-(12 * Real.pi)) ≤ 1 / 10 ^ 14 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have h3 : Real.exp (-(12 * Real.pi)) ≤ (1 / 2.7) ^ 37 := by
    have h4 : Real.exp (-1) ≤ 1 / 2.7 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
    calc Real.exp (-(12 * Real.pi)) ≤ Real.exp ((37 : ℕ) * -1) := Real.exp_le_exp.2 (by push_cast; linarith)
      _ = Real.exp (-1) ^ 37 := Real.exp_nat_mul _ _
      _ ≤ _ := by gcongr
  calc 12 * Real.pi * Real.exp (-(12 * Real.pi)) ≤ 38 * (1 / 2.7) ^ 37 := by gcongr; linarith
    _ ≤ _ := by norm_num

end Dec

open Dec

/-- **Corollary 3.4, `m = 0.50`.** For `C_F = D = 1`, `n = 2` the ratio of the two bounds is `10.51`. -/
theorem ratio_050 : |sigZ2 1 1 1 0.50 / sigDisk 1 1 1 Real.pi 0.50 - 10.51| ≤ 0.005 := by
  have hpi := Real.pi_gt_three
  have hpi0 := Real.pi_pos
  rw [Dec.ratio_eq (by norm_num) (by norm_num)]
  have hα : alphaW 1 1 1 0.50 = 12 * Real.pi := by unfold alphaW; ring
  rw [hα]
  have hX := small_50
  have hX0 : 0 ≤ 12 * Real.pi * Real.exp (-(12 * Real.pi)) := by positivity
  have hsm : 64 * Real.exp (-(12 * Real.pi)) ≤ 1 / 4 := by
    have h1 : Real.exp (-(12 * Real.pi)) ≤ 12 * Real.pi * Real.exp (-(12 * Real.pi)) :=
      le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)
    have h2 : (1 : ℝ) / 10 ^ 14 ≤ 1 / 256 := by norm_num
    linarith
  have hlow := Watson.lower_opt (α := 12 * Real.pi) (by linarith) hsm
  have hupp := PhiZ_large (α := 12 * Real.pi) (by linarith)
  have hE : Real.exp (-(2 * (12 * Real.pi))) * Real.exp (2 * (12 * Real.pi)) = 1 := by rw [← Real.exp_add]; simp
  have hE2 : Real.exp (-(2 * (12 * Real.pi))) ≤ 1 / 10 ^ 14 := by
    refine le_trans ?_ hX
    calc Real.exp (-(2 * (12 * Real.pi))) ≤ Real.exp (-(12 * Real.pi)) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)
  have hw := abs_le.1 watson_const.1
  generalize 12 * Real.pi * Real.exp (-(12 * Real.pi)) = X at *
  have hE1 : 1 ≤ Real.exp (2 * (12 * Real.pi)) := Real.one_le_exp (by positivity)
  have hE0 := Real.exp_pos (-(2 * (12 * Real.pi)))
  set P := PhiZ (12 * Real.pi)
  set F := Real.exp (2 * (12 * Real.pi))
  set G := Real.exp (-(2 * (12 * Real.pi)))
  have hid : ∀ r : ℝ, 1024 / Real.pi * G * r * (2 * (F - 1) / Real.pi ^ 3) = 1024 / Real.pi ^ 4 * (2 * r * (1 - G)) := by
    intro r
    calc _ = 1024 / Real.pi ^ 4 * (2 * r * (G * F - G)) := by field_simp
      _ = _ := by rw [hE]
  have hc : 0 ≤ 2 * (F - 1) / Real.pi ^ 3 := div_nonneg (by linarith) (by positivity)
  have h1 := mul_le_mul_of_nonneg_right hlow hc
  have h2 := mul_le_mul_of_nonneg_right hupp hc
  rw [hid] at h1 h2
  have h3 : 1 - 1 / 10 ^ 6 ≤ 2 * (1 / 2 - 960 * X) * (1 - G) := by nlinarith
  have h4 : 2 * (1 / 2 + 552960 * X) * (1 - G) ≤ 1 + 1 / 10 ^ 6 := by nlinarith
  have h5 : 10.512 * (1 - 1 / 10 ^ 6) ≤ 1024 / Real.pi ^ 4 * (2 * (1 / 2 - 960 * X) * (1 - G)) :=
    mul_le_mul (by linarith [hw.1]) h3 (by norm_num) (by positivity)
  have h6 : 1024 / Real.pi ^ 4 * (2 * (1 / 2 + 552960 * X) * (1 - G)) ≤ 10.5124 * (1 + 1 / 10 ^ 6) := by
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith [hw.2]) (by norm_num)
  rw [abs_le]
  constructor <;> linarith

/-- **Corollary 3.4, `m = 0.90`.** The ratio is `6.47`. -/
theorem ratio_090 : |sigZ2 1 1 1 0.90 / sigDisk 1 1 1 Real.pi 0.90 - 6.47| ≤ 0.005 := by
  have hpi0 := Real.pi_pos
  rw [Dec.ratio_eq (by norm_num) (by norm_num)]
  have hα : alphaW 1 1 1 0.90 = 76 * Real.pi / 81 := by unfold alphaW; ring
  have h2α : 2 * (76 * Real.pi / 81) = 152 * Real.pi / 81 := by ring
  rw [hα, h2α]
  obtain ⟨h1, h2⟩ := PhiZ_90 (α := 76 * Real.pi / 81) (by field_simp; norm_num) (by positivity)
  obtain ⟨h3, h4⟩ := exp_90
  obtain ⟨h5, h6⟩ := pi_cube
  have h7 : 23.37 ≤ 2 * (Real.exp (152 * Real.pi / 81) - 1) / Real.pi ^ 3 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h8 : 2 * (Real.exp (152 * Real.pi / 81) - 1) / Real.pi ^ 3 ≤ 23.374 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h9 := mul_le_mul h1 h7 (by norm_num) (by linarith)
  have h10 := mul_le_mul h2 h8 (by linarith) (by norm_num)
  rw [abs_le]
  constructor <;> linarith

/-- **Corollary 3.4, `m = 0.95`.** The ratio is `3.04`. -/
theorem ratio_095 : |sigZ2 1 1 1 0.95 / sigDisk 1 1 1 Real.pi 0.95 - 3.04| ≤ 0.005 := by
  have hpi0 := Real.pi_pos
  rw [Dec.ratio_eq (by norm_num) (by norm_num)]
  have hα : alphaW 1 1 1 0.95 = 156 * Real.pi / 361 := by unfold alphaW; ring
  have h2α : 2 * (156 * Real.pi / 361) = 312 * Real.pi / 361 := by ring
  rw [hα, h2α]
  obtain ⟨h1, h2⟩ := PhiZ_95 (α := 156 * Real.pi / 361) (by field_simp; norm_num) (by positivity)
  obtain ⟨h3, h4⟩ := exp_95
  obtain ⟨h5, h6⟩ := pi_cube
  have h7 : 0.9099 ≤ 2 * (Real.exp (312 * Real.pi / 361) - 1) / Real.pi ^ 3 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h8 : 2 * (Real.exp (312 * Real.pi / 361) - 1) / Real.pi ^ 3 ≤ 0.91 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h9 := mul_le_mul h1 h7 (by norm_num) (by linarith)
  have h10 := mul_le_mul h2 h8 (by linarith) (by norm_num)
  rw [abs_le]
  constructor <;> linarith

end NoneqMW
