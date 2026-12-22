-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Theorems.Cor34

/-!
# Rational bounds for the optimized bound on the square lattice

With `y = 2 cos k_x + 2 cos k_y = 4 - λ(k)` and the average `A(f) = (2π)⁻² ∫_{BZ} f(y) dk`,
`PhiZ α = sup_{t > 0} (2 A(√(λ² + t)) - 8 - t α/(4π))`.

* Upper bound: `2 √(λ² + t) ≤ (λ² + t) w + 1/w` for every positive polynomial `w(y)`. If `A(w) ≤ α/(4π)`, the terms
  with `t` drop out, and `PhiZ α ≤ A(λ² w) + A(1/w) - 8`.
* Lower bound: `2 √X ≥ X w (3 - X w²)` with `X = λ² + t₀`, for one value `t₀`.

If `w` is close to `(λ² + t₀)^(-1/2)`, both errors are quadratic in the error of `w`. The averages of the powers of `y`
are integers, `A(y^(2n)) = (2n choose n)²`, so polynomials with integer coefficients have exact averages.
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace NoneqMW

namespace Dec

/-! ## Polynomials with integer coefficients as lists -/

/-- The value at `y` of the polynomial with the coefficients `l`, constant term first. -/
def pev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: l, y => c + y * pev l y

/-- The sum of two polynomials. -/
def padd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

/-- An integer multiple of a polynomial. -/
def psm (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => (c * a) :: psm c p

/-- The product of two polynomials. -/
def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => padd (psm a q) (0 :: pmul p q)

/-- The polynomial `h ↦ l(a + h)`. -/
def shift (a : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: l => padd [c] (pmul [a, 1] (shift a l))

/-- The sum of the negative coefficients. -/
def low : List ℤ → ℤ
  | [] => 0
  | c :: l => min c 0 + low l

/-- A lower bound on `[0, 1]`: the constant term plus the negative coefficients. -/
def lowb : List ℤ → ℤ
  | [] => 0
  | c :: l => c + low l

/-- A criterion for `l ≥ 0` on `[-4, 4]`: the lower bound is nonnegative on every unit interval. -/
def PosOn (l : List ℤ) : Prop := ∀ a ∈ [-4, -3, -2, -1, 0, 1, 2, 3], 0 ≤ lowb (shift a l)

instance (l : List ℤ) : Decidable (PosOn l) := by unfold PosOn; infer_instance

lemma continuous_pev : ∀ l : List ℤ, Continuous (pev l)
  | [] => continuous_const
  | _ :: l => continuous_const.add (continuous_id.mul (continuous_pev l))

lemma pev_padd : ∀ (p q : List ℤ) (y : ℝ), pev (padd p q) y = pev p y + pev q y
  | [], q, y => by simp [padd, pev]
  | a :: p, [], y => by simp [padd, pev]
  | a :: p, b :: q, y => by
    simp only [padd, pev, pev_padd p q y]
    push_cast
    ring

lemma pev_psm (c : ℤ) : ∀ (p : List ℤ) (y : ℝ), pev (psm c p) y = c * pev p y
  | [], y => by simp [psm, pev]
  | a :: p, y => by
    simp only [psm, pev, pev_psm c p y]
    push_cast
    ring

lemma pev_pmul : ∀ (p q : List ℤ) (y : ℝ), pev (pmul p q) y = pev p y * pev q y
  | [], q, y => by simp [pmul, pev]
  | a :: p, q, y => by
    simp only [pmul, pev, pev_padd, pev_psm, pev_pmul p q y]
    push_cast
    ring

lemma pev_shift (a : ℤ) : ∀ (l : List ℤ) (h : ℝ), pev (shift a l) h = pev l (a + h)
  | [], h => by simp [shift, pev]
  | c :: l, h => by
    simp only [shift, pev, pev_padd, pev_pmul, pev_shift a l h]
    push_cast
    ring

lemma low_nonpos : ∀ l : List ℤ, low l ≤ 0
  | [] => le_rfl
  | c :: l => add_nonpos (min_le_right c 0) (low_nonpos l)

lemma low_le_pev {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) : ∀ l : List ℤ, (low l : ℝ) ≤ pev l h
  | [] => by simp [low, pev]
  | c :: l => by
    have h2 := low_le_pev h0 h1 l
    have h3 : (low l : ℝ) ≤ 0 := by exact_mod_cast low_nonpos l
    have h4 : ((min c 0 : ℤ) : ℝ) ≤ c := by exact_mod_cast min_le_left c 0
    have h5 : (low l : ℝ) ≤ h * pev l h := by nlinarith
    simp only [low, pev]
    push_cast at h4 ⊢
    linarith

lemma lowb_le_pev {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) : ∀ l : List ℤ, (lowb l : ℝ) ≤ pev l h
  | [] => by simp [lowb, pev]
  | c :: l => by
    have h2 := low_le_pev h0 h1 l
    have h3 : (low l : ℝ) ≤ 0 := by exact_mod_cast low_nonpos l
    have h5 : (low l : ℝ) ≤ h * pev l h := by nlinarith
    simp only [lowb, pev]
    push_cast
    linarith

lemma unit_interval {y : ℝ} (h1 : -4 ≤ y) (h2 : y ≤ 4) :
    ∃ a ∈ [(-4 : ℤ), -3, -2, -1, 0, 1, 2, 3], 0 ≤ y - a ∧ y - a ≤ 1 := by
  rcases h2.eq_or_lt with h | h
  · exact ⟨3, by simp, by push_cast; linarith, by push_cast; linarith⟩
  · refine ⟨⌊y⌋, ?_, by linarith [Int.floor_le y], by linarith [Int.lt_floor_add_one y]⟩
    have h3 : -4 ≤ ⌊y⌋ := Int.le_floor.2 (by push_cast; linarith)
    have h4 : ⌊y⌋ < 4 := Int.floor_lt.2 (by push_cast; linarith)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

lemma PosOn.nonneg {l : List ℤ} (hl : PosOn l) {y : ℝ} (h1 : -4 ≤ y) (h2 : y ≤ 4) : 0 ≤ pev l y := by
  obtain ⟨a, ha, h3, h4⟩ := unit_interval h1 h2
  have h5 := lowb_le_pev h3 h4 (shift a l)
  rw [pev_shift, add_sub_cancel] at h5
  exact le_trans (by exact_mod_cast hl a ha) h5

/-! ## Averages over the zone -/

/-- The average of `f(2 cos k_x + 2 cos k_y)` over the zone. -/
def Av (f : ℝ → ℝ) : ℝ := 1 / (2 * Real.pi) ^ 2 * ∫ k in zone, f (4 - lamSq k)

lemma continuous_arg {f : ℝ → ℝ} (hf : Continuous f) : Continuous fun k => f (4 - lamSq k) :=
  hf.comp (continuous_const.sub Watson.continuous_lamSq)

lemma arg_mem (k : Fin 2 → ℝ) : -4 ≤ 4 - lamSq k ∧ 4 - lamSq k ≤ 4 := by
  unfold lamSq
  constructor <;> linarith [Real.cos_le_one (k 0), Real.cos_le_one (k 1), Real.neg_one_le_cos (k 0),
    Real.neg_one_le_cos (k 1)]

lemma Av_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ y, -4 ≤ y → y ≤ 4 → f y ≤ g y) :
    Av f ≤ Av g := by
  unfold Av
  gcongr ?_ * ?_
  exact setIntegral_mono_on (Watson.integrableOn_zone (continuous_arg hf)) (Watson.integrableOn_zone (continuous_arg hg))
    Watson.measurableSet_zone fun k _ => h _ (arg_mem k).1 (arg_mem k).2

lemma Av_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) : Av (fun y => f y + g y) = Av f + Av g := by
  unfold Av
  rw [integral_add (Watson.integrableOn_zone (continuous_arg hf)) (Watson.integrableOn_zone (continuous_arg hg)), mul_add]

lemma Av_mul (c : ℝ) (f : ℝ → ℝ) : Av (fun y => c * f y) = c * Av f := by
  unfold Av
  rw [integral_const_mul]
  ring

/-- The average of `(2 cos x)^j` over a period. -/
def mu (j : ℕ) : ℝ := if Even j then ((j / 2).centralBinom : ℝ) else 0

lemma mu_even (n : ℕ) : mu (2 * n) = (n.centralBinom : ℝ) := by simp [mu]

lemma mu_odd (n : ℕ) : mu (2 * n + 1) = 0 := by simp [mu]

lemma integral_cos_rec (j : ℕ) : ∫ x in (-Real.pi)..Real.pi, Real.cos x ^ (j + 2) =
    (j + 1) / (j + 2) * ∫ x in (-Real.pi)..Real.pi, Real.cos x ^ j := by
  rw [integral_cos_pow]
  simp

lemma integral_two_cos_rec (j : ℕ) : ∫ x in (-Real.pi)..Real.pi, (2 * Real.cos x) ^ (j + 2) =
    4 * ((j + 1) / (j + 2)) * ∫ x in (-Real.pi)..Real.pi, (2 * Real.cos x) ^ j := by
  simp only [mul_pow, intervalIntegral.integral_const_mul]
  rw [integral_cos_rec]
  ring

lemma integral_two_cos_even : ∀ n : ℕ, ∫ x in (-Real.pi)..Real.pi, (2 * Real.cos x) ^ (2 * n) =
    2 * Real.pi * (n.centralBinom : ℝ)
  | 0 => by simp; ring
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, integral_two_cos_rec, integral_two_cos_even n]
    have h : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) = 2 * (2 * n + 1) * (n.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n + 1).centralBinom : ℝ) = 2 * (2 * n + 1) * (n.centralBinom : ℝ) / (n + 1) := by
      rw [← h]; field_simp
    rw [h2]
    push_cast
    field_simp
    ring

lemma integral_two_cos_odd : ∀ n : ℕ, ∫ x in (-Real.pi)..Real.pi, (2 * Real.cos x) ^ (2 * n + 1) = 0
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, integral_two_cos_rec, integral_two_cos_odd n, mul_zero]

lemma integral_two_cos (j : ℕ) : ∫ x in (-Real.pi)..Real.pi, (2 * Real.cos x) ^ j = 2 * Real.pi * mu j := by
  rcases Nat.even_or_odd' j with ⟨n, rfl | rfl⟩
  · rw [integral_two_cos_even, mu_even]
  · rw [integral_two_cos_odd, mu_odd, mul_zero]

lemma Av_pow (j : ℕ) : Av (fun y => y ^ j) = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (mu i * mu (j - i)) := by
  have hpi := Real.pi_pos
  unfold Av
  rw [Watson.integral_zone (continuous_arg (f := fun y => y ^ j) (by fun_prop))]
  have h1 : ∀ x y : ℝ, (4 - lamSq ![x, y]) ^ j =
      ∑ i ∈ Finset.range (j + 1), (2 * Real.cos x) ^ i * ((j.choose i : ℝ) * (2 * Real.cos y) ^ (j - i)) := fun x y => by
    have h2 : 4 - lamSq ![x, y] = 2 * Real.cos x + 2 * Real.cos y := by
      simp only [lamSq, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [h2, add_pow]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∀ x : ℝ, ∫ y in (-Real.pi)..Real.pi, (4 - lamSq ![x, y]) ^ j =
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (2 * Real.pi * mu (j - i)) * (2 * Real.cos x) ^ i := fun x => by
    simp only [h1]
    rw [intervalIntegral.integral_finsetSum fun i _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_two_cos]
    ring
  simp only [h3]
  rw [intervalIntegral.integral_finsetSum fun i _ => (by fun_prop : Continuous _).intervalIntegrable _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_two_cos]
  field_simp

lemma sum_even_odd (f : ℕ → ℝ) : ∀ n : ℕ, ∑ i ∈ Finset.range (2 * n + 1), f i =
    ∑ i ∈ Finset.range (n + 1), f (2 * i) + ∑ i ∈ Finset.range n, f (2 * i + 1)
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_even_odd f n, Finset.sum_range_succ (fun i => f (2 * i)) (n + 1), Finset.sum_range_succ (fun i => f (2 * i + 1)) n]
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    ring

lemma choose_identity (i j : ℕ) :
    ((2 * (i + j)).choose (2 * i) : ℝ) * ((i.centralBinom : ℝ) * (j.centralBinom : ℝ)) =
      ((i + j).centralBinom : ℝ) * ((i + j).choose i : ℝ) ^ 2 := by
  have h0 : ∀ n : ℕ, (n.centralBinom : ℝ) = ((2 * n).factorial : ℝ) / (n.factorial * n.factorial) := fun n => by
    rw [Nat.centralBinom, two_mul, Nat.cast_add_choose]
  rw [h0, h0, h0, Nat.cast_add_choose, show 2 * (i + j) = 2 * i + 2 * j by ring, Nat.cast_add_choose]
  have h1 : ∀ n : ℕ, (n.factorial : ℝ) ≠ 0 := fun n => by exact_mod_cast n.factorial_ne_zero
  have h2 := h1 i
  have h3 := h1 j
  have h4 := h1 (2 * i)
  have h5 := h1 (2 * j)
  have h6 := h1 (i + j)
  field_simp

lemma Av_pow_even (n : ℕ) : Av (fun y => y ^ (2 * n)) = (n.centralBinom : ℝ) ^ 2 := by
  rw [Av_pow, sum_even_odd]
  have h1 : ∑ i ∈ Finset.range n, ((2 * n).choose (2 * i + 1) : ℝ) * (mu (2 * i + 1) * mu (2 * n - (2 * i + 1))) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [mu_odd]; ring
  have h2 : ∀ i ∈ Finset.range (n + 1), ((2 * n).choose (2 * i) : ℝ) * (mu (2 * i) * mu (2 * n - 2 * i)) =
      (n.centralBinom : ℝ) * (n.choose i : ℝ) ^ 2 := fun i hi => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    rw [show 2 * (i + j) - 2 * i = 2 * j by omega, mu_even, mu_even, choose_identity]
  have h3 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) ^ 2 = (n.centralBinom : ℝ) := by
    rw [Nat.centralBinom, ← Nat.sum_range_choose_sq]
    push_cast
    rfl
  rw [h1, add_zero, Finset.sum_congr rfl h2, ← Finset.mul_sum, h3, pow_two]

lemma Av_pow_odd (n : ℕ) : Av (fun y => y ^ (2 * n + 1)) = 0 := by
  rw [Av_pow]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rcases Nat.even_or_odd' i with ⟨a, rfl | rfl⟩
  · rw [show 2 * n + 1 - 2 * a = 2 * (n - a) + 1 by omega, mu_odd]; ring
  · rw [mu_odd]; ring

/-- The average of `y^(2n) l(y)`, where `b = (2n choose n)`. -/
def pavgFrom : ℕ → ℕ → List ℤ → ℤ
  | _, _, [] => 0
  | _, b, [c] => c * (b : ℤ) ^ 2
  | n, b, c :: _ :: l => c * (b : ℤ) ^ 2 + pavgFrom (n + 1) (2 * (2 * n + 1) * b / (n + 1)) l

/-- The average of the polynomial `l`. -/
def pavg (l : List ℤ) : ℤ := pavgFrom 0 1 l

lemma centralBinom_step (n : ℕ) : 2 * (2 * n + 1) * n.centralBinom / (n + 1) = (n + 1).centralBinom := by
  rw [← Nat.succ_mul_centralBinom_succ]
  exact Nat.mul_div_cancel_left _ n.succ_pos

lemma Av_pavgFrom : ∀ (n : ℕ) (l : List ℤ), Av (fun y => y ^ (2 * n) * pev l y) = pavgFrom n n.centralBinom l
  | n, [] => by
    have h := Av_mul 0 fun _ => 0
    simp only [zero_mul] at h
    simp [pev, pavgFrom, h]
  | n, [c] => by
    have h : (fun y : ℝ => y ^ (2 * n) * pev [c] y) = fun y => (c : ℝ) * y ^ (2 * n) := by
      funext y; simp only [pev]; ring
    rw [h, Av_mul, Av_pow_even, pavgFrom]
    push_cast
    ring
  | n, c :: d :: l => by
    have h : (fun y : ℝ => y ^ (2 * n) * pev (c :: d :: l) y) = fun y =>
        ((c : ℝ) * y ^ (2 * n) + (d : ℝ) * y ^ (2 * n + 1)) + y ^ (2 * (n + 1)) * pev l y := by
      funext y; simp only [pev]; ring
    have hc := continuous_pev l
    rw [h, Av_add (by fun_prop) (by fun_prop), Av_add (by fun_prop) (by fun_prop), Av_mul, Av_mul, Av_pow_even, Av_pow_odd,
      Av_pavgFrom (n + 1) l, pavgFrom, centralBinom_step]
    push_cast
    ring

lemma Av_pev (l : List ℤ) : Av (pev l) = pavg l := by
  have h := Av_pavgFrom 0 l
  simpa [pavg] using h

lemma Av_comb (a b c d : ℝ) (p q r s : List ℤ) :
    Av (fun y => a * pev p y + b * pev q y + c * pev r y + d * pev s y) =
      a * pavg p + b * pavg q + c * pavg r + d * pavg s := by
  have hp := continuous_pev p
  have hq := continuous_pev q
  have hr := continuous_pev r
  have hs := continuous_pev s
  rw [Av_add (by fun_prop) (by fun_prop), Av_add (by fun_prop) (by fun_prop), Av_add (by fun_prop) (by fun_prop),
    Av_mul, Av_mul, Av_mul, Av_mul, Av_pev, Av_pev, Av_pev, Av_pev]

/-! ## The objective as an average -/

lemma objective_eq {u : ℝ} (hu : 0 < u) :
    u ^ 2 * gZ u = Av fun y => 2 * (√((4 - y) ^ 2 + u ^ 2) - (4 - y)) := by
  rw [gZ, Av, mul_left_comm, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only [wf, sub_sub_cancel]
  field_simp

lemma sqrt_lower {X w : ℝ} (hX : 0 ≤ X) (hw : 0 ≤ w) : X * w * (3 - X * w ^ 2) ≤ 2 * √X := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ X = s ^ 2 := ⟨√X, Real.sqrt_nonneg X, (Real.sq_sqrt hX).symm⟩
  rw [Real.sqrt_sq hs]
  have h1 : 2 * s - s ^ 2 * w * (3 - s ^ 2 * w ^ 2) = s * ((s * w - 1) ^ 2 * (s * w + 2)) := by ring
  have h2 : 0 ≤ s * ((s * w - 1) ^ 2 * (s * w + 2)) := by positivity
  linarith

lemma sqrt_upper {X w : ℝ} (hX : 0 ≤ X) (hw : 0 < w) : 2 * √X ≤ X * w + 1 / w := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ X = s ^ 2 := ⟨√X, Real.sqrt_nonneg X, (Real.sq_sqrt hX).symm⟩
  rw [Real.sqrt_sq hs]
  have h1 : s ^ 2 * w + 1 / w - 2 * s = (s * w - 1) ^ 2 / w := by field_simp; ring
  have h2 : 0 ≤ (s * w - 1) ^ 2 / w := by positivity
  linarith

lemma inv_upper {X w : ℝ} (hw : 0 < w) (hE : 1 - X * w ^ 2 ≤ 1 / 2) :
    1 / w ≤ X * w * (1 + (1 - X * w ^ 2) + 2 * (1 - X * w ^ 2) ^ 2) := by
  rw [div_le_iff₀ hw]
  have h1 : X * w * (1 + (1 - X * w ^ 2) + 2 * (1 - X * w ^ 2) ^ 2) * w - 1 =
      (1 - X * w ^ 2) ^ 2 * (1 - 2 * (1 - X * w ^ 2)) := by ring
  have h2 : 0 ≤ (1 - X * w ^ 2) ^ 2 * (1 - 2 * (1 - X * w ^ 2)) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith

/-! ## Certified bounds

The polynomials have the variable `y`. The data are `t₀ = T/Q` and `w = W/S`. -/

/-- `Q ((4 - y)² + T/Q)` -/
def pX (T Q : ℤ) : List ℤ := [16 * Q + T, -8 * Q, Q]

/-- `Q S² X w²` -/
def pR (T Q : ℤ) (W : List ℤ) : List ℤ := pmul (pX T Q) (pmul W W)

/-- `Q S · Q S² · X w (3 - X w²)` -/
def pL (T Q S : ℤ) (W : List ℤ) : List ℤ :=
  pmul (pmul (pX T Q) W) (padd [3 * (Q * S ^ 2)] (psm (-1) (pR T Q W)))

/-- `Q S² (1 - X w²)` -/
def pE (T Q S : ℤ) (W : List ℤ) : List ℤ := padd [Q * S ^ 2] (psm (-1) (pR T Q W))

/-- `Q S (Q S²)² · X w (1 + e + 2 e²)` with `e = 1 - X w²` -/
def pU (T Q S : ℤ) (W : List ℤ) : List ℤ :=
  pmul (pmul (pX T Q) W) (padd (padd [(Q * S ^ 2) ^ 2] (psm (Q * S ^ 2) (pE T Q S W))) (psm 2 (pmul (pE T Q S W) (pE T Q S W))))

/-- `S (4 - y)² w` -/
def pV (W : List ℤ) : List ℤ := pmul [16, -8, 1] W

lemma pev_pX (T Q : ℤ) (y : ℝ) : pev (pX T Q) y = Q * (4 - y) ^ 2 + T := by
  simp only [pX, pev]
  push_cast
  ring

lemma pev_pR (T Q : ℤ) (W : List ℤ) (y : ℝ) : pev (pR T Q W) y = (Q * (4 - y) ^ 2 + T) * pev W y ^ 2 := by
  rw [pR, pev_pmul, pev_pmul, pev_pX]
  ring

lemma continuous_objective (u : ℝ) : Continuous fun y : ℝ => 2 * (√((4 - y) ^ 2 + u ^ 2) - (4 - y)) := by fun_prop

/-- The lower bound with one value `t₀ = T/Q`. -/
theorem lower_PhiZ {T Q S : ℤ} {W : List ℤ} {α : ℝ} (hT : 0 < T) (hQ : 0 < Q) (hS : 0 < S) (hα : 0 < α) (hW : PosOn W) :
    (pavg (pL T Q S W) : ℝ) / (Q * S * (Q * S ^ 2)) - 8 - T / Q * (α / (4 * Real.pi)) ≤ PhiZ α := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  set u := √((T : ℝ) / Q) with hu
  have hu0 : 0 < u := Real.sqrt_pos.2 (by positivity)
  have hu2 : u ^ 2 = (T : ℝ) / Q := Real.sq_sqrt (by positivity)
  have h1 : u ^ 2 * (gZ u - α / (4 * Real.pi)) ≤ PhiZ α := le_ciSup (bddAbove_PhiZ hα) ⟨u, hu0⟩
  refine le_trans ?_ h1
  have h2 := Av_comb (1 / (Q * S * (Q * S ^ 2))) 1 0 0 (pL T Q S W) [-8, 2] [] []
  have h3 : pavg [-8, 2] = -8 := by decide +kernel
  have h4 : Av (fun y => 1 / (Q * S * (Q * S ^ 2)) * pev (pL T Q S W) y + 1 * pev [-8, 2] y + 0 * pev [] y + 0 * pev [] y) ≤
      Av fun y => 2 * (√((4 - y) ^ 2 + u ^ 2) - (4 - y)) := by
    have hp := continuous_pev (pL T Q S W)
    have hq := continuous_pev [-8, 2]
    have hr := continuous_pev []
    refine Av_mono (by fun_prop) (continuous_objective u) fun y hy1 hy2 => ?_
    have h5 := hW.nonneg hy1 hy2
    have h6 := sqrt_lower (X := (4 - y) ^ 2 + u ^ 2) (w := pev W y / S) (by positivity) (by positivity)
    have h7 : 1 / (Q * S * (Q * S ^ 2) : ℝ) * pev (pL T Q S W) y =
        ((4 - y) ^ 2 + u ^ 2) * (pev W y / S) * (3 - ((4 - y) ^ 2 + u ^ 2) * (pev W y / S) ^ 2) := by
      rw [pL, pev_pmul, pev_pmul, pev_padd, pev_psm, pev_pR, pev_pX, hu2]
      simp only [pev]
      push_cast
      field_simp
      ring
    rw [h7]
    simp only [pev]
    push_cast
    linarith
  rw [h2, h3, ← objective_eq hu0] at h4
  have h8 : u ^ 2 * (gZ u - α / (4 * Real.pi)) = u ^ 2 * gZ u - T / Q * (α / (4 * Real.pi)) := by rw [← hu2]; ring
  rw [h8]
  push_cast at h4
  have h9 : 1 / (Q * S * (Q * S ^ 2) : ℝ) * (pavg (pL T Q S W) : ℝ) = (pavg (pL T Q S W) : ℝ) / (Q * S * (Q * S ^ 2)) := by ring
  rw [h9] at h4
  linarith

/-- The upper bound with the polynomial `w = W/S`, whose average is at most `α/(4π)`. -/
theorem upper_PhiZ {T Q S : ℤ} {W : List ℤ} {α : ℝ} (hT : 0 < T) (hQ : 0 < Q) (hS : 0 < S) (hW : PosOn W)
    (hE : PosOn (padd [-(Q * S ^ 2)] (psm 2 (pR T Q W)))) (hb : (pavg W : ℝ) / S ≤ α / (4 * Real.pi)) :
    PhiZ α ≤ (pavg (pV W) : ℝ) / S + (pavg (pU T Q S W) : ℝ) / (Q * S * (Q * S ^ 2) ^ 2) - 8 := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have : Nonempty {u : ℝ // 0 < u} := ⟨⟨1, one_pos⟩⟩
  refine ciSup_le fun ⟨u, hu0⟩ => ?_
  have h2 := Av_comb (1 / S) (1 / (Q * S * (Q * S ^ 2) ^ 2)) (u ^ 2 / S) 1 (pV W) (pU T Q S W) W [-8, 2]
  have h3 : pavg [-8, 2] = -8 := by decide +kernel
  have h4 : Av (fun y => 2 * (√((4 - y) ^ 2 + u ^ 2) - (4 - y))) ≤ Av (fun y => 1 / S * pev (pV W) y +
      1 / (Q * S * (Q * S ^ 2) ^ 2) * pev (pU T Q S W) y + u ^ 2 / S * pev W y + 1 * pev [-8, 2] y) := by
    have hp := continuous_pev (pV W)
    have hq := continuous_pev (pU T Q S W)
    have hr := continuous_pev W
    have hs := continuous_pev [-8, 2]
    refine Av_mono (continuous_objective u) (by fun_prop) fun y hy1 hy2 => ?_
    have h5 := hW.nonneg hy1 hy2
    have h6 := hE.nonneg hy1 hy2
    rw [pev_padd, pev_psm, pev_pR] at h6
    simp only [pev, mul_zero, add_zero] at h6
    push_cast at h6
    have hN : (0 : ℝ) < Q * S ^ 2 := by positivity
    have h7 : 0 < pev W y := by
      refine lt_of_le_of_ne h5 fun h => ?_
      rw [← h] at h6
      nlinarith
    have hw : 0 < pev W y / S := by positivity
    have hX : ((4 - y) ^ 2 + (T : ℝ) / Q) * (pev W y / S) ^ 2 =
        (Q * (4 - y) ^ 2 + T) * pev W y ^ 2 / (Q * S ^ 2) := by field_simp
    have h8 : 1 - ((4 - y) ^ 2 + (T : ℝ) / Q) * (pev W y / S) ^ 2 ≤ 1 / 2 := by
      have h9 : 1 / 2 ≤ (Q * (4 - y) ^ 2 + T) * pev W y ^ 2 / (Q * S ^ 2) := by
        rw [le_div_iff₀ hN]
        linarith
      rw [hX]
      linarith
    have h10 := sqrt_upper (X := (4 - y) ^ 2 + u ^ 2) (w := pev W y / S) (by positivity) hw
    have h11 := inv_upper hw h8
    have h12 : 1 / (Q * S * (Q * S ^ 2) ^ 2 : ℝ) * pev (pU T Q S W) y =
        ((4 - y) ^ 2 + (T : ℝ) / Q) * (pev W y / S) * (1 + (1 - ((4 - y) ^ 2 + (T : ℝ) / Q) * (pev W y / S) ^ 2) +
          2 * (1 - ((4 - y) ^ 2 + (T : ℝ) / Q) * (pev W y / S) ^ 2) ^ 2) := by
      rw [pU, pev_pmul, pev_pmul, pev_padd, pev_padd, pev_psm, pev_psm, pev_pmul, pE, pev_padd, pev_psm, pev_pR, pev_pX]
      simp only [pev, mul_zero, add_zero]
      push_cast
      rw [hX]
      field_simp
      ring
    have h13 : 1 / (S : ℝ) * pev (pV W) y = (4 - y) ^ 2 * (pev W y / S) := by
      rw [pV, pev_pmul]
      simp only [pev]
      push_cast
      ring
    rw [h12, h13]
    simp only [pev]
    push_cast
    have h14 : ((4 - y) ^ 2 + u ^ 2) * (pev W y / S) = (4 - y) ^ 2 * (pev W y / S) + u ^ 2 / S * pev W y := by ring
    linarith
  rw [h2, h3, ← objective_eq hu0] at h4
  have h15 : u ^ 2 * ((pavg W : ℝ) / S) ≤ u ^ 2 * (α / (4 * Real.pi)) := by gcongr
  have h16 : u ^ 2 / S * (pavg W : ℝ) = u ^ 2 * ((pavg W : ℝ) / S) := by ring
  have h17 : 1 / (Q * S * (Q * S ^ 2) ^ 2 : ℝ) * (pavg (pU T Q S W) : ℝ) =
      (pavg (pU T Q S W) : ℝ) / (Q * S * (Q * S ^ 2) ^ 2) := by ring
  have h18 : 1 / (S : ℝ) * (pavg (pV W) : ℝ) = (pavg (pV W) : ℝ) / S := by ring
  rw [h16, h17, h18] at h4
  push_cast at h4
  simp only [mul_sub]
  linarith

/-! ## The bound at large `α` -/

/-- The upper bound for the objective at every `u`, for `α ≥ 13`. -/
lemma upper_large {α u : ℝ} (hα : 13 ≤ α) (hu : 0 < u) :
    u ^ 2 * (gZ u - α / (4 * Real.pi)) ≤
      1024 / Real.pi * Real.exp (-(2 * α)) * (1 / 2 + 552960 * (α * Real.exp (-α))) := by
  have hpi := Real.pi_pos
  have hα1 : 1 ≤ α := by linarith
  have he := Real.exp_pos (-α)
  have h0 : u ^ 2 * (gZ u - α / (4 * Real.pi)) = u ^ 2 / (4 * Real.pi) * (4 * Real.pi * gZ u - α) := by
    field_simp
  have hE : Real.exp (-(2 * α)) = Real.exp (-α) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hα2 : 4 * Real.pi * gZ (1 / 1024) ≤ α := by
    have h1 := (abs_le.1 (Watson.gZ_bound (u := 1 / 1024) (by norm_num) (by norm_num))).2
    have h2 := Watson.small_log (u := 1 / 1024) (by norm_num) le_rfl
    have h3 : Real.log (64 / (1 / 1024)) = 16 * Real.log 2 := by
      rw [show (64 / (1 / 1024) : ℝ) = 2 ^ 16 by norm_num, Real.log_pow]
      norm_num
    rw [h3] at h1
    linarith [Real.log_two_lt_d9]
  rw [h0]
  rcases le_or_gt u (1 / 1024) with h1 | h1
  · set y := u / (64 * Real.exp (-α)) with hy
    have hy0 : 0 < y := by positivity
    have huy : u = 64 * Real.exp (-α) * y := by rw [hy]; field_simp
    have h2 := Watson.objective_le hα1 hy0 (by rw [← huy]; exact h1)
    rw [← huy] at h2
    calc u ^ 2 / (4 * Real.pi) * (4 * Real.pi * gZ u - α)
        = 1024 / Real.pi * Real.exp (-α) ^ 2 * (y ^ 2 * (4 * Real.pi * gZ u - α)) := by
          generalize 4 * Real.pi * gZ u - α = r
          rw [huy]
          field_simp
          ring
      _ ≤ _ := by rw [hE]; gcongr
  · have h2 : 4 * Real.pi * gZ u ≤ 4 * Real.pi * gZ (1 / 1024) := by
      gcongr
      exact Watson.gZ_anti (by norm_num) h1.le
    have h3 : u ^ 2 / (4 * Real.pi) * (4 * Real.pi * gZ u - α) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    refine h3.trans ?_
    positivity

lemma PhiZ_large {α : ℝ} (hα : 13 ≤ α) :
    PhiZ α ≤ 1024 / Real.pi * Real.exp (-(2 * α)) * (1 / 2 + 552960 * (α * Real.exp (-α))) := by
  have : Nonempty {u : ℝ // 0 < u} := ⟨⟨1, one_pos⟩⟩
  exact ciSup_le fun u => upper_large hα u.2

/-- The ratio of the two bounds in terms of `PhiZ`. -/
lemma ratio_eq {m : ℝ} (hm : 0 < m) (hm1 : m < 1) :
    sigZ2 1 1 1 m / sigDisk 1 1 1 Real.pi m =
      PhiZ (alphaW 1 1 1 m) * (2 * (Real.exp (2 * alphaW 1 1 1 m) - 1) / Real.pi ^ 3) := by
  have hpi := Real.pi_pos
  have h1 : 0 < 1 - m ^ 2 := by nlinarith
  have hα : 0 < alphaW 1 1 1 m := by unfold alphaW; positivity
  have h2 : 0 < Real.exp (2 * alphaW 1 1 1 m) - 1 := by linarith [Real.add_one_lt_exp (show 2 * alphaW 1 1 1 m ≠ 0 by positivity)]
  have h3 : 8 * Real.pi * 1 * (1 - m ^ 2) / (1 * 1 * m ^ 2) = 2 * alphaW 1 1 1 m := by unfold alphaW; ring
  rw [sigZ2_eq one_pos one_pos one_pos hm hm1, sigDisk, h3]
  field_simp

end Dec

end NoneqMW
