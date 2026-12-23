-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Analysis.ClosedOneInt
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum.RealSqrt

/-!
# The numerical value of `Igam 2 = Γ(1/4)² / (3 √π)`

The part of the integral beyond `1` is folded back by `u ↦ 1/u`, and an integration by parts gives
`Igam 2 = (8/3) ∫₀¹ (1 + u⁴)^(-1/2) du`. With `w = (16 u⁴ - 9)/25` one has `1 + u⁴ = (25/16) (1 + w)`, and `|w| ≤ 9/25`
on the interval, so that the Taylor polynomial of degree 16 of `(1 + w)^(-1/2)` is accurate to `10⁻⁸`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

noncomputable section

namespace NoneqMW.ClosedOne

/-! ## Reduction to an integral over the unit interval -/

theorem phi_fold {u : ℝ} (hu : 0 < u) :
    u ^ (-2 : ℝ) * (2 * phi ((u⁻¹) ^ (2 : ℝ))) = 2 / (√(1 + u ^ 4) + 1) := by
  have h1 : √((u⁻¹ ^ 2) ^ 2 + 1) = √(1 + u ^ 4) / u ^ 2 := by
    rw [show (u⁻¹ ^ 2) ^ 2 + 1 = (1 + u ^ 4) / (u ^ 2) ^ 2 by field_simp, Real.sqrt_div (by positivity),
      Real.sqrt_sq (by positivity)]
  have h2 : √(1 + u ^ 4) ^ 2 = 1 + u ^ 4 := Real.sq_sqrt (by positivity)
  have h3 : 0 < √(1 + u ^ 4) := Real.sqrt_pos.2 (by positivity)
  rw [Real.rpow_neg hu.le, Real.rpow_two, Real.rpow_two, phi, h1]
  field_simp
  linear_combination h2

theorem integral_phi_Ioi_one :
    ∫ u in Ioi (1 : ℝ), 2 * phi (u ^ (2 : ℝ)) = ∫ u in Ioc (0 : ℝ) 1, 2 / (√(1 + u ^ 4) + 1) := by
  have h := integral_comp_rpow_Ioi (fun u : ℝ => (Ioi (1 : ℝ)).indicator (fun u => 2 * phi (u ^ (2 : ℝ))) u)
    (p := -1) (by norm_num)
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right zero_le_one] at h
  rw [← h, integral_Ioc_eq_integral_Ioo, ← Ioi_inter_Iio, ← setIntegral_indicator measurableSet_Iio]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : (0 : ℝ) < u := hu
  have h1 : u ^ (-1 : ℝ) ∈ Ioi (1 : ℝ) ↔ u ∈ Iio (1 : ℝ) := by
    rw [Real.rpow_neg_one, mem_Ioi, mem_Iio, one_lt_inv₀ hu0]
  by_cases h2 : u ∈ Iio (1 : ℝ)
  · simp only [indicator_of_mem h2, indicator_of_mem (h1.2 h2), smul_eq_mul]
    rw [← phi_fold hu0, Real.rpow_neg_one, show (-1 : ℝ) - 1 = -2 by norm_num]
    norm_num
  · simp only [indicator_of_notMem h2, indicator_of_notMem (fun h => h2 (h1.1 h)), smul_zero]

theorem hasDerivAt_parts (u : ℝ) :
    HasDerivAt (fun u : ℝ => 2 / 3 * (u * √(1 + u ^ 4) - u ^ 3 - u / (√(1 + u ^ 4) + 1)))
      (2 * phi (u ^ 2) + 2 / (√(1 + u ^ 4) + 1) - 8 / 3 * (√(1 + u ^ 4))⁻¹) u := by
  have h0 : 0 < 1 + u ^ 4 := by positivity
  have hr : 0 < √(1 + u ^ 4) := Real.sqrt_pos.2 h0
  have hr2 : √(1 + u ^ 4) ^ 2 = 1 + u ^ 4 := Real.sq_sqrt h0.le
  have h1 : HasDerivAt (fun u : ℝ => √(1 + u ^ 4)) (4 * u ^ 3 / (2 * √(1 + u ^ 4))) u := by
    have := ((hasDerivAt_pow 4 u).const_add 1).sqrt h0.ne'
    simpa using this
  have h2 := (((hasDerivAt_id u).mul h1).sub (hasDerivAt_pow 3 u)).sub
    ((hasDerivAt_id u).div (h1.add_const 1) (by positivity : √(1 + u ^ 4) + 1 ≠ 0))
  refine (h2.const_mul (2 / 3)).congr_deriv ?_
  have h3 : phi (u ^ 2) = √(1 + u ^ 4) - u ^ 2 := by
    rw [phi]
    ring_nf
  rw [h3]
  have hX : u * (4 * u ^ 3 / (2 * √(1 + u ^ 4))) = 2 * (√(1 + u ^ 4) ^ 2 - 1) / √(1 + u ^ 4) := by
    rw [hr2]
    field_simp
    ring
  generalize √(1 + u ^ 4) = r at hr hX
  simp only [id]
  rw [hX]
  push_cast
  field_simp
  ring

theorem continuous_inv_sqrt : Continuous fun u : ℝ => (√(1 + u ^ 4))⁻¹ :=
  (by fun_prop : Continuous fun u : ℝ => √(1 + u ^ 4)).inv₀ fun u => (Real.sqrt_pos.2 (by positivity)).ne'

theorem Igam_two_eq : Igam 2 = 8 / 3 * ∫ u in (0 : ℝ)..1, (√(1 + u ^ 4))⁻¹ := by
  have hc1 : Continuous fun u : ℝ => 2 / (√(1 + u ^ 4) + 1) :=
    continuous_const.div (by fun_prop) fun u => by positivity
  have hc2 : Continuous fun u : ℝ => 2 * phi (u ^ 2) := by
    have := continuous_phi
    fun_prop
  have hc3 := continuous_inv_sqrt
  have h1 := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (integrableOn_phi_Ioc 2 1)
    (integrableOn_phi_Ioi one_lt_two one_pos)
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one, integral_phi one_lt_two, integral_phi_Ioi_one,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one] at h1
  simp only [Real.rpow_two] at h1
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun u _ => hasDerivAt_parts u)
    (((hc2.add hc1).sub (continuous_const.mul hc3)).intervalIntegrable 0 1)
  have i1 : IntervalIntegrable (fun u : ℝ => 2 * phi (u ^ 2) + 2 / (√(1 + u ^ 4) + 1)) volume 0 1 :=
    (hc2.add hc1).intervalIntegrable 0 1
  have i2 : IntervalIntegrable (fun u : ℝ => 8 / 3 * (√(1 + u ^ 4))⁻¹) volume 0 1 :=
    (continuous_const.mul hc3).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_add (hc2.intervalIntegrable 0 1) (hc1.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul (8 / 3 : ℝ)] at h2
  have h3 : (2 : ℝ) / 3 * (1 * √(1 + 1 ^ 4) - 1 ^ 3 - 1 / (√(1 + 1 ^ 4) + 1)) -
      2 / 3 * (0 * √(1 + 0 ^ 4) - 0 ^ 3 - 0 / (√(1 + 0 ^ 4) + 1)) = 0 := by
    have h4 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h5 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    rw [show (1 : ℝ) + 1 ^ 4 = 2 by norm_num]
    field_simp
    linear_combination 4 * h4
  rw [h3] at h2
  linarith

/-! ## The Taylor polynomial -/

/-- The Taylor coefficients of `(1 + w)^(-1/2)`. -/
def tc : ℕ → ℝ
  | 0 => 1
  | k + 1 => -((2 * k + 1) / (2 * k + 2)) * tc k

/-- The integrals `∫₀¹ w(u)^k du` for `w(u) = (16 u⁴ - 9)/25`. -/
def ti : ℕ → ℝ
  | 0 => 1
  | k + 1 => ((7 / 25) ^ (k + 1) - 36 * (k + 1) / 25 * ti k) / (4 * k + 5)

/-- The substitution `w(u) = (16 u⁴ - 9)/25`. -/
def tw (u : ℝ) : ℝ := (16 * u ^ 4 - 9) / 25

theorem continuous_tw : Continuous tw := by
  unfold tw
  fun_prop

theorem integral_tw (k : ℕ) : ∫ u in (0 : ℝ)..1, tw u ^ k = ti k := by
  induction k with
  | zero => simp [ti]
  | succ k ih =>
    have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => u * tw u ^ (k + 1))
        ((4 * k + 5) * tw u ^ (k + 1) + 36 * (k + 1) / 25 * tw u ^ k) u := by
      intro u _
      have h1 : HasDerivAt tw (64 * u ^ 3 / 25) u := by
        have := (((hasDerivAt_pow 4 u).const_mul 16).sub_const 9).div_const 25
        refine this.congr_deriv ?_
        push_cast
        ring
      refine ((hasDerivAt_id u).mul (h1.pow (k + 1))).congr_deriv ?_
      have h2 : u * (64 * u ^ 3 / 25) = 4 * tw u + 36 / 25 := by
        unfold tw
        ring
      simp only [id, Nat.add_sub_cancel, Pi.pow_apply]
      push_cast
      linear_combination ((k + 1) * tw u ^ k) * h2
    have hc := continuous_tw
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ih] at h
    have h1 : tw 1 = 7 / 25 := by norm_num [tw]
    rw [h1] at h
    have h5 : (0 : ℝ) < 4 * k + 5 := by positivity
    rw [ti, eq_div_iff h5.ne']
    linarith

/-- The Taylor polynomial of degree 16 of `(1 + w)^(-1/2)`. -/
def tp (w : ℝ) : ℝ := ∑ k ∈ Finset.range 17, tc k * w ^ k

/-- The coefficients of the remainder. -/
def rc : Fin 17 → ℝ := ![583401555/2147483648, -1101980715/8589934592, 1565972595/17179869184,
  -9917826435/137438953472, 16529710725/274877906944, -56802096855/1099511627776, 99609474195/2199023255552,
  -1418249180205/35184372088832, 2552848524369/70368744177664, -9273167716725/281474976710656,
  16966462415045/562949953421312, -124934859601695/4503599627370496, 231201291906585/9007199254740992,
  -859594546832175/36028797018963968, 1604312403073875/72057594037927936, -96151790024227575/4611686018427387904,
  90324408810638025/4611686018427387904]

theorem tp_sq (w : ℝ) : tp w ^ 2 * (1 + w) - 1 = w ^ 17 * ∑ j : Fin 17, rc j * w ^ (j : ℕ) := by
  simp only [tp, Finset.sum_range_succ, Finset.sum_range_zero, tc, Fin.sum_univ_succ, rc]
  norm_num
  ring

theorem abs_sum_le {n : ℕ} (a : Fin n → ℝ) {w ρ : ℝ} (hw : |w| ≤ ρ) :
    |∑ j, a j * w ^ (j : ℕ)| ≤ ∑ j, |a j| * ρ ^ (j : ℕ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_pow]
  gcongr

theorem tp_sq_bound {w : ℝ} (hw : |w| ≤ 9 / 25) : |tp w ^ 2 * (1 + w) - 1| ≤ 1 / 10 ^ 8 := by
  have h1 := abs_sum_le rc hw
  have h2 : ∑ j : Fin 17, |rc j| * (9 / 25) ^ (j : ℕ) ≤ 17 / 50 := by
    simp only [Fin.sum_univ_succ, rc]
    norm_num [abs_of_pos, abs_of_neg]
  rw [tp_sq, abs_mul, abs_pow]
  calc |w| ^ 17 * |∑ j : Fin 17, rc j * w ^ (j : ℕ)| ≤ (9 / 25) ^ 17 * (17 / 50) := by
        gcongr
        exact h1.trans h2
    _ ≤ 1 / 10 ^ 8 := by norm_num

theorem tp_pos {w : ℝ} (hw : |w| ≤ 9 / 25) : 0 < tp w := by
  have h1 : tp w = 1 + w * ∑ k ∈ Finset.range 16, tc (k + 1) * w ^ k := by
    rw [tp, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    congr 1
    · simp [tc]
    · refine Finset.sum_congr rfl fun k _ => ?_
      ring
  have h2 : |∑ k ∈ Finset.range 16, tc (k + 1) * w ^ k| ≤ ∑ k ∈ Finset.range 16, |tc (k + 1)| * (9 / 25) ^ k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_pow]
    gcongr
  have h3 : ∑ k ∈ Finset.range 16, |tc (k + 1)| * (9 / 25) ^ k ≤ 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, tc]
    norm_num [abs_of_pos, abs_of_neg]
  have h4 : |w * ∑ k ∈ Finset.range 16, tc (k + 1) * w ^ k| ≤ 9 / 25 * 1 := by
    rw [abs_mul]
    gcongr
    exact h2.trans h3
  have h5 := (abs_le.1 h4).1
  rw [h1]
  linarith

/-- The polynomial approximates `(1 + u⁴)^(-1/2)` on the unit interval. -/
theorem inv_sqrt_approx {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    |(√(1 + u ^ 4))⁻¹ - 4 / 5 * tp (tw u)| ≤ 1 / 10 ^ 8 := by
  have hu : 0 ≤ u ^ 4 := by positivity
  have hu1 : u ^ 4 ≤ 1 := pow_le_one₀ h0 h1
  have hw : |tw u| ≤ 9 / 25 := by
    rw [abs_le, tw]
    constructor <;> linarith
  have h2 := tp_sq_bound hw
  have h3 := tp_pos hw
  have hr : 1 ≤ √(1 + u ^ 4) := Real.one_le_sqrt.2 (by linarith)
  have hr2 : √(1 + u ^ 4) ^ 2 = 25 / 16 * (1 + tw u) := by
    rw [Real.sq_sqrt (by positivity), tw]
    ring
  generalize √(1 + u ^ 4) = r at hr hr2
  generalize tp (tw u) = q at h2 h3
  have h4 : q ^ 2 * (1 + tw u) - 1 = (4 / 5 * q * r - 1) * (4 / 5 * q * r + 1) := by
    linear_combination (-(16 / 25) * q ^ 2) * hr2
  have hr0 : 0 < r := by linarith
  have h5 : 1 ≤ |4 / 5 * q * r + 1| := by
    rw [abs_of_pos (by positivity)]
    have : 0 < 4 / 5 * q * r := by positivity
    linarith
  rw [h4, abs_mul] at h2
  have h6 : |4 / 5 * q * r - 1| ≤ 1 / 10 ^ 8 := (le_mul_of_one_le_right (abs_nonneg _) h5).trans h2
  have h7 : r⁻¹ - 4 / 5 * q = -(4 / 5 * q * r - 1) * r⁻¹ := by
    field_simp
    ring
  rw [h7, abs_mul, abs_neg, abs_of_pos (inv_pos.2 hr0)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ hr)).trans h6

theorem continuous_tp : Continuous fun u : ℝ => tp (tw u) := by
  have := continuous_tw
  unfold tp
  fun_prop

theorem integral_tp : ∫ u in (0 : ℝ)..1, tp (tw u) = ∑ k ∈ Finset.range 17, tc k * ti k := by
  have := continuous_tw
  unfold tp
  rw [intervalIntegral.integral_finsetSum fun k _ => Continuous.intervalIntegrable (by fun_prop) 0 1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_tw]

theorem sum_value : |4 / 5 * ∑ k ∈ Finset.range 17, tc k * ti k - 0.9270373368| ≤ 1 / 10 ^ 10 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, tc, ti]
  norm_num [abs_le]

theorem integral_value : |(∫ u in (0 : ℝ)..1, (√(1 + u ^ 4))⁻¹) - 0.9270373368| ≤ 1 / 10 ^ 8 + 1 / 10 ^ 10 := by
  have h1 : |(∫ u in (0 : ℝ)..1, (√(1 + u ^ 4))⁻¹) - 4 / 5 * ∑ k ∈ Finset.range 17, tc k * ti k| ≤ 1 / 10 ^ 8 := by
    have i1 : IntervalIntegrable (fun u : ℝ => 4 / 5 * tp (tw u)) volume 0 1 :=
      (continuous_const.mul continuous_tp).intervalIntegrable 0 1
    rw [← integral_tp, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (continuous_inv_sqrt.intervalIntegrable 0 1) i1]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1 / 10 ^ 8)
      (f := fun u : ℝ => (√(1 + u ^ 4))⁻¹ - 4 / 5 * tp (tw u)) fun u hu => by
        rw [uIoc_of_le zero_le_one] at hu
        exact inv_sqrt_approx hu.1.le hu.2
    simpa using h
  exact (abs_sub_le _ _ _).trans (add_le_add h1 sum_value)

/-- `Igam 2` to eight digits. -/
theorem Igam_two_bounds : 2.47209952 ≤ Igam 2 ∧ Igam 2 ≤ 2.4720996 := by
  have h := abs_le.1 integral_value
  rw [Igam_two_eq]
  constructor
  · have := h.1
    norm_num at this ⊢
    linarith
  · have := h.2
    norm_num at this ⊢
    linarith

end NoneqMW.ClosedOne
