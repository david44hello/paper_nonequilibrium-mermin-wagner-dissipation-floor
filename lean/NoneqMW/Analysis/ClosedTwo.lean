-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Defs
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Closed forms: two dimensions, and the marginal cases

With `X = C Λ² / D` the inequality is evaluated at `s = X / sinh t`, where `t` is chosen so that the `arsinh` term of
`∫₀^X wf x s dx = arsinh (X/s) + X (√(X² + s²) - X) / s²` cancels the first term on the right-hand side.
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace NoneqMW

namespace ClosedTwo

theorem sq_nonneg' {d : ℕ} (k : Fin d → ℝ) : 0 ≤ sq k := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The Euclidean norm of a wavevector is `√(sq k)`. -/
theorem norm_toLp_eq {d : ℕ} (k : Fin d → ℝ) : ‖WithLp.toLp 2 k‖ = √(sq k) := by
  simp [EuclideanSpace.norm_eq, sq]

/-- Integrals of radial functions in polar coordinates. -/
theorem integral_radial {d : ℕ} [NeZero d] (F : ℝ → ℝ) :
    ∫ k : Fin d → ℝ, F (√(sq k)) =
      d * (√Real.pi ^ d / Real.Gamma (d / 2 + 1)) * ∫ y in Set.Ioi (0 : ℝ), y ^ (d - 1) * F y := by
  have h1 := (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding (fun x : EuclideanSpace ℝ (Fin d) => F ‖x‖)
  have h2 := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d))) F
  have h3 : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) =
      √Real.pi ^ d / Real.Gamma (d / 2 + 1) := by
    rw [Measure.real, EuclideanSpace.volume_ball]
    have : 0 ≤ √Real.pi ^ d / Real.Gamma (d / 2 + 1) :=
      div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le
    simp [ENNReal.toReal_ofReal this]
  rw [h2, h3] at h1
  simp only [norm_toLp_eq, finrank_euclideanSpace, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul] at h1
  rw [h1]
  ring

/-- Radial integrals over a disk in the variable `u = |k|²`. -/
theorem integral_disk_two (g : ℝ → ℝ) (R : ℝ) (hR : 0 ≤ R) :
    ∫ k in {k : Fin 2 → ℝ | sq k ≤ R}, g (sq k) = Real.pi * ∫ u in (0 : ℝ)..R, g u := by
  have hmeas : MeasurableSet {k : Fin 2 → ℝ | sq k ≤ R} := by
    apply measurableSet_le _ measurable_const
    unfold sq
    fun_prop
  have h1 : ∫ k in {k : Fin 2 → ℝ | sq k ≤ R}, g (sq k) =
      ∫ k : Fin 2 → ℝ, (fun y => (Set.Iic R).indicator g (y ^ 2)) (√(sq k)) := by
    rw [← integral_indicator hmeas]
    congr 1
    ext k
    simp only [Real.sq_sqrt (sq_nonneg' k)]
    simp [Set.indicator, Set.mem_Iic]
  have h2 := integral_comp_rpow_Ioi_of_pos (g := (Set.Iic R).indicator g) (p := 2) (by norm_num)
  have h3 : ∫ y in Set.Ioi (0 : ℝ), (Set.Iic R).indicator g y = ∫ u in (0 : ℝ)..R, g u := by
    rw [setIntegral_indicator measurableSet_Iic, intervalIntegral.integral_of_le hR]
    rfl
  rw [h1, integral_radial (d := 2) fun y => (Set.Iic R).indicator g (y ^ 2), ← h3, ← h2]
  have h4 : Real.Gamma ((2 : ℕ) / 2 + 1) = 1 := by
    norm_num [Real.Gamma_two]
  rw [h4, Real.sq_sqrt Real.pi_pos.le, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  norm_num
  ring

/-- Radial integrals over an interval centred at the origin. -/
theorem integral_disk_one (g : ℝ → ℝ) (R : ℝ) (hR : 0 ≤ R) :
    ∫ k in {k : Fin 1 → ℝ | sq k ≤ R ^ 2}, g (√(sq k)) = 2 * ∫ u in (0 : ℝ)..R, g u := by
  have hmeas : MeasurableSet {k : Fin 1 → ℝ | sq k ≤ R ^ 2} := by
    apply measurableSet_le _ measurable_const
    unfold sq
    fun_prop
  have h1 : ∫ k in {k : Fin 1 → ℝ | sq k ≤ R ^ 2}, g (√(sq k)) =
      ∫ k : Fin 1 → ℝ, (Set.Iic R).indicator g (√(sq k)) := by
    rw [← integral_indicator hmeas]
    congr 1
    ext k
    simp [Set.indicator, Set.mem_Iic, Real.sqrt_le_left hR]
  have h3 : ∫ y in Set.Ioi (0 : ℝ), (Set.Iic R).indicator g y = ∫ u in (0 : ℝ)..R, g u := by
    rw [setIntegral_indicator measurableSet_Iic, intervalIntegral.integral_of_le hR]
    rfl
  rw [h1, integral_radial (d := 1) ((Set.Iic R).indicator g), ← h3]
  have h4 : Real.Gamma ((1 : ℕ) / 2 + 1) = √Real.pi / 2 := by
    rw [Real.Gamma_add_one (by norm_num), Nat.cast_one, Real.Gamma_one_half_eq]; ring
  have : √Real.pi ≠ 0 := by positivity
  rw [h4]
  simp only [Nat.cast_one, pow_one, one_mul, Nat.sub_self, pow_zero]
  field_simp

/-- An antiderivative of `x ↦ wf x s`. -/
theorem hasDerivAt_wf_prim {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun x => Real.arsinh (x / s) + x * (√(x ^ 2 + s ^ 2) - x) / s ^ 2) (wf x s) x := by
  have hp : 0 < x ^ 2 + s ^ 2 := by positivity
  have h1 : HasDerivAt (fun x => Real.arsinh (x / s)) ((√(1 + (x / s) ^ 2))⁻¹ * (1 / s)) x := by
    simpa using ((hasDerivAt_id x).div_const s).arsinh
  have h2 : HasDerivAt (fun x => √(x ^ 2 + s ^ 2)) ((2 * x) / (2 * √(x ^ 2 + s ^ 2))) x := by
    have := (((hasDerivAt_id x).pow 2).add_const (s ^ 2)).sqrt (by simpa using hp.ne')
    simpa using this
  have h3 := h1.add ((((hasDerivAt_id x).mul (h2.sub (hasDerivAt_id x)))).div_const (s ^ 2))
  refine h3.congr_deriv ?_
  have h4 : √(1 + (x / s) ^ 2) = √(x ^ 2 + s ^ 2) / s := by
    rw [show 1 + (x / s) ^ 2 = (x ^ 2 + s ^ 2) / s ^ 2 by field_simp; ring, Real.sqrt_div hp.le,
      Real.sqrt_sq hs.le]
  have h5 : √(x ^ 2 + s ^ 2) ^ 2 = x ^ 2 + s ^ 2 := Real.sq_sqrt hp.le
  have h6 : 0 < √(x ^ 2 + s ^ 2) := Real.sqrt_pos.2 hp
  rw [h4]
  simp only [wf, id, Pi.sub_apply]
  generalize √(x ^ 2 + s ^ 2) = r at *
  field_simp
  linear_combination (-1 : ℝ) * h5

theorem continuous_wf (s : ℝ) : Continuous fun x => wf x s := by
  unfold wf; fun_prop

/-- The integral of `wf` over `[0, X]`. -/
theorem integral_wf {s : ℝ} (hs : 0 < s) (X : ℝ) :
    ∫ x in (0 : ℝ)..X, wf x s = Real.arsinh (X / s) + X * (√(X ^ 2 + s ^ 2) - X) / s ^ 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_wf_prim hs x)
    ((continuous_wf s).intervalIntegrable _ _)]
  simp

/-- The integral of `wf` at the value of `s` that is optimal for the closed forms. -/
theorem integral_wf_sinh {X t : ℝ} (hX : 0 < X) (ht : 0 < t) :
    ∫ x in (0 : ℝ)..X, wf x (X / Real.sinh t) =
      t + X ^ 2 / (X / Real.sinh t) ^ 2 * (2 / (Real.exp (2 * t) - 1)) := by
  have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.2 ht
  have hs : 0 < X / Real.sinh t := by positivity
  have hsq : √(X ^ 2 + (X / Real.sinh t) ^ 2) = X * Real.cosh t / Real.sinh t := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity)
      (div_nonneg (mul_nonneg hX.le (Real.cosh_pos t).le) hsh.le)]
    field_simp
    linear_combination -Real.cosh_sq t
  have he : 0 < Real.exp (2 * t) - 1 := by
    have := Real.add_one_lt_exp (x := 2 * t) (by positivity)
    linarith
  have hE : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [two_mul, Real.exp_add, pow_two]
  have hco : (Real.cosh t - Real.sinh t) * (Real.exp (2 * t) - 1) = 2 * Real.sinh t := by
    rw [Real.cosh_sub_sinh, hE, Real.sinh_eq]
    have : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    linear_combination Real.exp t * this
  have hco' : Real.cosh t = Real.sinh t + 2 * Real.sinh t / (Real.exp (2 * t) - 1) := by
    rw [← sub_eq_iff_eq_add', eq_div_iff he.ne', hco]
  rw [integral_wf hs, hsq, show X / (X / Real.sinh t) = Real.sinh t by field_simp, Real.arsinh_sinh, hco']
  generalize Real.exp (2 * t) - 1 = r at *
  field_simp
  ring

/-- The logarithm `ln(eΛ/k)` is at least `1` for `0 < k ≤ Λ`. -/
theorem one_le_log {Λ k : ℝ} (hk : 0 < k) (hkΛ : k ≤ Λ) : 1 ≤ Real.log (Real.exp 1 * Λ / k) := by
  have hΛ : 0 < Λ := hk.trans_le hkΛ
  rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hk]
  gcongr

/-- The derivative of `x(k)`. -/
theorem hasDerivAt_xlog {C D Λ k : ℝ} (hΛ : 0 < Λ) (hk : 0 < k) :
    HasDerivAt (xlog C D Λ) (C / D * k * (2 * Real.log (Real.exp 1 * Λ / k) - 1)) k := by
  have hne : Real.exp 1 * Λ / k ≠ 0 := by positivity
  have h1 : HasDerivAt (fun k => Real.log (Real.exp 1 * Λ / k)) (-1 / k) k := by
    refine (((hasDerivAt_inv hk.ne').const_mul (Real.exp 1 * Λ)).log
      (by simpa [div_eq_mul_inv] using hne)).congr_deriv ?_
    have := Real.exp_pos 1
    field_simp
  have h2 := (((hasDerivAt_id k).pow 2).const_mul (C / D)).mul h1
  refine h2.congr_deriv ?_
  simp only [id, Pi.pow_apply]
  field_simp
  ring

/-- `t / (eᵗ - 1) → 1` as `t → 0`. -/
theorem tendsto_div_exp_sub_one : Tendsto (fun t : ℝ => t / (Real.exp t - 1)) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_exp 0).tendsto_slope_zero
  simp only [zero_add, Real.exp_zero, smul_eq_mul] at h
  have h2 := h.inv₀ one_ne_zero
  rw [inv_one] at h2
  refine h2.congr fun t => ?_
  rw [mul_inv, inv_inv, div_eq_mul_inv]

/-- The inequality at the optimal value of `s`, solved for `σ`. -/
theorem solve_sigma {M n1 D B σ X t a Q : ℝ} (hM : 0 < M) (hn : 0 < n1) (hD : 0 < D) (hX : 0 < X) (ht : 0 < t)
    (hat : a * t = M * B)
    (H : a * (t + X ^ 2 / (X / Real.sinh t) ^ 2 * Q) ≤ M * B + M * σ / (n1 * D * (X / Real.sinh t) ^ 2)) :
    a * X ^ 2 * Q * n1 * D / M ≤ σ := by
  have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.2 ht
  have hS : 0 < (X / Real.sinh t) ^ 2 := by positivity
  generalize (X / Real.sinh t) ^ 2 = S at *
  have h1 : a * (X ^ 2 / S * Q) ≤ M * σ / (n1 * D * S) := by linarith
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_le_iff₀ hM]
  calc a * X ^ 2 * Q * n1 * D = a * (X ^ 2 / S * Q) * (n1 * D * S) := by field_simp
    _ ≤ σ * M := by linarith

theorem wf_nonneg {x : ℝ} (s : ℝ) : 0 ≤ wf x s := by
  have : x ≤ √(x ^ 2 + s ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg s])
  exact mul_nonneg (by positivity) (by linarith)

/-- For `x ≥ 0` the function `wf` is at most `2 / s`. -/
theorem wf_le {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) : wf x s ≤ 2 / s := by
  have h : √(x ^ 2 + s ^ 2) ≤ x + s := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  calc wf x s ≤ 2 / s ^ 2 * s := by unfold wf; gcongr; linarith
    _ = 2 / s := by field_simp

/-- For `x ≥ s` the function `wf` is at least `1 / (√2 x)`. -/
theorem le_wf {x s : ℝ} (hs : 0 < s) (hx : s ≤ x) : 1 / (√2 * x) ≤ wf x s := by
  have hx0 : 0 < x := hs.trans_le hx
  have h2 : 0 < √2 := by positivity
  have h1 : √(x ^ 2 + s ^ 2) ≤ √2 * x := by
    rw [← Real.sqrt_sq hx0.le, ← Real.sqrt_mul (by norm_num), Real.sqrt_sq hx0.le]
    apply Real.sqrt_le_sqrt
    nlinarith
  have h3 : x ≤ √(x ^ 2 + s ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg s])
  have h4 : √(x ^ 2 + s ^ 2) ^ 2 = x ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
  unfold wf
  generalize √(x ^ 2 + s ^ 2) = r at *
  have hr : 0 < r := hx0.trans_le h3
  have h5 : 2 / s ^ 2 * (r - x) = 2 / (r + x) := by
    field_simp
    linear_combination h4
  rw [h5, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- An antiderivative of `1 / (u ln(eΛ/√u))`. -/
theorem hasDerivAt_loglog {Λ u : ℝ} (hΛ : 0 < Λ) (hu : 0 < u) (huΛ : u ≤ Λ ^ 2) :
    HasDerivAt (fun u => -2 * Real.log (Real.log (Real.exp 1 * Λ / √u)))
      (1 / (u * Real.log (Real.exp 1 * Λ / √u))) u := by
  have hsu : 0 < √u := Real.sqrt_pos.2 hu
  have hL := one_le_log hsu ((Real.sqrt_le_left hΛ.le).2 huΛ)
  have hne : Real.exp 1 * Λ / √u ≠ 0 := by positivity
  have h1 : HasDerivAt (fun u => Real.log (Real.exp 1 * Λ / √u)) (-1 / (2 * u)) u := by
    have h := (((Real.hasDerivAt_sqrt hu.ne').inv hsu.ne').const_mul (Real.exp 1 * Λ)).log
      (by simpa [div_eq_mul_inv] using hne)
    refine h.congr_deriv ?_
    have := Real.exp_pos 1
    have h2 : √u ^ 2 = u := Real.sq_sqrt hu.le
    simp only [Pi.inv_apply]
    field_simp
    rw [h2]
  refine ((h1.log (by linarith)).const_mul (-2)).congr_deriv ?_
  generalize Real.log (Real.exp 1 * Λ / √u) = L at *
  have : 0 < L := by linarith
  field_simp

end ClosedTwo

open ClosedTwo

/-- Two dimensions with quadratic stiffness. Here `B` is `(1 - m²)/((n-1) m²)`. -/
theorem closed_two {M n1 C D Λ B σ : ℝ} (hM : 0 < M) (hn : 0 < n1) (hC : 0 < C) (hD : 0 < D) (hΛ : 0 < Λ) (hB : 0 < B)
    (H : ∀ s, 0 < s → 1 / (2 * Real.pi) ^ 2 * ∫ k in {k : Fin 2 → ℝ | sq k ≤ Λ ^ 2}, wf (C * sq k / D) s ≤
      M * B + M * σ / (n1 * D * s ^ 2)) :
    n1 * C * Λ ^ 4 / (2 * Real.pi * M) * (1 / (Real.exp (8 * Real.pi * M * C * B / D) - 1)) ≤ σ := by
  have hpi := Real.pi_pos
  set t := 4 * Real.pi * M * C * B / D with ht
  have ht0 : 0 < t := by positivity
  have hX : 0 < C / D * Λ ^ 2 := by positivity
  have h := H _ (div_pos hX (Real.sinh_pos_iff.2 ht0))
  rw [integral_disk_two (fun u => wf (C * u / D) _) _ (by positivity)] at h
  have h1 : ∀ s, ∫ u in (0 : ℝ)..Λ ^ 2, wf (C * u / D) s = D / C * ∫ x in (0 : ℝ)..C / D * Λ ^ 2, wf x s := by
    intro s
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := Λ ^ 2) (fun x => wf x s) (div_pos hC hD).ne'
    simp only [mul_zero, smul_eq_mul, inv_div] at this
    rw [← this]
    simp only [div_mul_eq_mul_div]
  rw [h1, integral_wf_sinh hX ht0] at h
  have hZ : ∀ Z, D / (4 * Real.pi * C) * Z = 1 / (2 * Real.pi) ^ 2 * (Real.pi * (D / C * Z)) := by
    intro Z
    field_simp
    ring
  have h2 := solve_sigma (a := D / (4 * Real.pi * C)) (Q := 2 / (Real.exp (2 * t) - 1)) hM hn hD hX ht0 (by rw [ht]; field_simp)
    (le_of_eq_of_le (hZ _) h)
  refine le_of_eq_of_le ?_ h2
  rw [show 8 * Real.pi * M * C * B / D = 2 * t by rw [ht]; ring]
  generalize Real.exp (2 * t) - 1 = q
  field_simp
  ring

/-- One dimension with linear stiffness. -/
theorem closed_one_linear {M n1 C D Λ B σ : ℝ} (hM : 0 < M) (hn : 0 < n1) (hC : 0 < C) (hD : 0 < D) (hΛ : 0 < Λ)
    (hB : 0 < B)
    (H : ∀ s, 0 < s → 1 / (2 * Real.pi) ^ 1 * ∫ k in {k : Fin 1 → ℝ | sq k ≤ Λ ^ 2}, wf (C * √(sq k) / D) s ≤
      M * B + M * σ / (n1 * D * s ^ 2)) :
    2 * n1 * C * Λ ^ 2 / (Real.pi * M) * (1 / (Real.exp (2 * Real.pi * M * C * B / D) - 1)) ≤ σ := by
  have hpi := Real.pi_pos
  set t := Real.pi * M * C * B / D with ht
  have ht0 : 0 < t := by positivity
  have hX : 0 < C / D * Λ := by positivity
  have h := H _ (div_pos hX (Real.sinh_pos_iff.2 ht0))
  rw [integral_disk_one (fun u => wf (C * u / D) _) _ hΛ.le] at h
  have h1 : ∀ s, ∫ u in (0 : ℝ)..Λ, wf (C * u / D) s = D / C * ∫ x in (0 : ℝ)..C / D * Λ, wf x s := by
    intro s
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := Λ) (fun x => wf x s) (div_pos hC hD).ne'
    simp only [mul_zero, smul_eq_mul, inv_div] at this
    rw [← this]
    simp only [div_mul_eq_mul_div]
  rw [h1, integral_wf_sinh hX ht0] at h
  have h2 := solve_sigma (a := D / (Real.pi * C)) (Q := 2 / (Real.exp (2 * t) - 1)) hM hn hD hX ht0 (by rw [ht]; field_simp)
    (le_of_eq_of_le (by ring) h)
  refine le_of_eq_of_le ?_ h2
  rw [show 2 * Real.pi * M * C * B / D = 2 * t by rw [ht]; ring]
  generalize Real.exp (2 * t) - 1 = q
  field_simp

theorem xlog_strictMonoOn {C D Λ : ℝ} (hC : 0 < C) (hD : 0 < D) (hΛ : 0 < Λ) :
    StrictMonoOn (xlog C D Λ) (Set.Ioc 0 Λ) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc 0 Λ)
  · exact fun k hk => (hasDerivAt_xlog hΛ hk.1).continuousAt.continuousWithinAt
  · intro k hk
    rw [interior_Ioc] at hk
    have hk0 := hk.1
    rw [(hasDerivAt_xlog hΛ hk.1).deriv]
    have := one_le_log hk.1 hk.2.le
    have h : 0 < 2 * Real.log (Real.exp 1 * Λ / k) - 1 := by linarith
    positivity

/-- Two dimensions with the marginal stiffness `C |k|² ln(eΛ/|k|)`. -/
theorem closed_two_log {n1 C D Λ B σ : ℝ} (hn : 0 < n1) (hC : 0 < C) (hD : 0 < D) (hΛ : 0 < Λ) (hB : 0 < B)
    (H : ∀ s, 0 < s → 1 / (2 * Real.pi) ^ 2 * ∫ k in {k : Fin 2 → ℝ | sq k ≤ Λ ^ 2}, wf (xlog C D Λ (√(sq k))) s ≤
      B + σ / (n1 * D * s ^ 2)) :
    let k0 := Real.exp 1 * Λ * Real.exp (-Real.exp (4 * Real.pi * √2 * C * B / D))
    0 < k0 ∧ k0 < Λ ∧ 0 < xlog C D Λ k0 ∧ n1 * B * D * xlog C D Λ k0 ^ 2 ≤ σ := by
  intro k0
  have hpi := Real.pi_pos
  have h2 : 0 < √2 := by positivity
  set τ := 4 * Real.pi * √2 * C * B / D with hτ
  have hτ0 : 0 < τ := by positivity
  have hk0eq : k0 = Real.exp 1 * Λ * Real.exp (-Real.exp τ) := rfl
  have hk0 : 0 < k0 := by positivity
  have hkΛ : k0 < Λ := by
    have h1 : Real.exp 1 * Real.exp (-Real.exp τ) < 1 := by
      rw [← Real.exp_add, Real.exp_lt_one_iff]
      linarith [Real.add_one_lt_exp hτ0.ne']
    calc k0 = Real.exp 1 * Real.exp (-Real.exp τ) * Λ := by rw [hk0eq]; ring
      _ < 1 * Λ := by gcongr
      _ = Λ := one_mul _
  have hlog : Real.log (Real.exp 1 * Λ / k0) = Real.exp τ := by
    have : Real.exp 1 * Λ / k0 = Real.exp (Real.exp τ) := by
      rw [hk0eq, Real.exp_neg]
      field_simp
    rw [this, Real.log_exp]
  have hs : 0 < xlog C D Λ k0 := by
    unfold xlog
    rw [hlog]
    positivity
  refine ⟨hk0, hkΛ, hs, ?_⟩
  have h := H _ hs
  rw [integral_disk_two (fun u => wf (xlog C D Λ (√u)) _) _ (by positivity)] at h
  set s := xlog C D Λ k0 with hsdef
  have hxnn : ∀ u ∈ Set.Ioc 0 (Λ ^ 2), 0 ≤ xlog C D Λ (√u) := by
    intro u hu
    have hL := one_le_log (Real.sqrt_pos.2 hu.1) ((Real.sqrt_le_left hΛ.le).2 hu.2)
    have : 0 ≤ Real.log (Real.exp 1 * Λ / √u) := by linarith
    unfold xlog
    positivity
  have hint : IntervalIntegrable (fun u => wf (xlog C D Λ (√u)) s) volume 0 (Λ ^ 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    refine Measure.integrableOn_of_bounded (M := 2 / s) (by simp) ?_ ?_
    · apply Measurable.aestronglyMeasurable
      unfold wf xlog
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_of_nonneg (wf_nonneg s)]
      exact wf_le (hxnn u hu) hs
  have hsq : k0 ^ 2 ≤ Λ ^ 2 := by gcongr
  have hderiv : ∀ u ∈ Set.uIcc (k0 ^ 2) (Λ ^ 2),
      HasDerivAt (fun u => -2 * Real.log (Real.log (Real.exp 1 * Λ / √u)))
        (1 / (u * Real.log (Real.exp 1 * Λ / √u))) u := by
    intro u hu
    rw [Set.uIcc_of_le hsq] at hu
    exact hasDerivAt_loglog hΛ ((pow_pos hk0 2).trans_le hu.1) hu.2
  have hcont : ContinuousOn (fun u => 1 / (u * Real.log (Real.exp 1 * Λ / √u))) (Set.uIcc (k0 ^ 2) (Λ ^ 2)) := by
    rw [Set.uIcc_of_le hsq]
    intro u hu
    have hu0 : 0 < u := (pow_pos hk0 2).trans_le hu.1
    have hsu := Real.sqrt_pos.2 hu0
    have hL := one_le_log hsu ((Real.sqrt_le_left hΛ.le).2 hu.2)
    have h1 : Real.exp 1 * Λ / √u ≠ 0 := by positivity
    have h3 : u * Real.log (Real.exp 1 * Λ / √u) ≠ 0 := mul_ne_zero hu0.ne' (by linarith)
    exact (ContinuousAt.div continuousAt_const (continuousAt_id.mul
      ((continuousAt_const.div Real.continuous_sqrt.continuousAt hsu.ne').log h1)) h3).continuousWithinAt
  have hval : ∫ u in (k0 ^ 2)..(Λ ^ 2), 1 / (u * Real.log (Real.exp 1 * Λ / √u)) = 2 * τ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable, Real.sqrt_sq hΛ.le,
      Real.sqrt_sq hk0.le, hlog, Real.log_exp, mul_div_assoc, div_self hΛ.ne', mul_one, Real.log_exp, Real.log_one]
    ring
  have hlow : D / (√2 * C) * (2 * τ) ≤ ∫ u in (0 : ℝ)..(Λ ^ 2), wf (xlog C D Λ (√u)) s := by
    refine le_trans ?_ (intervalIntegral.integral_mono_interval (a := k0 ^ 2) (b := Λ ^ 2) (by positivity) hsq le_rfl
      (Eventually.of_forall fun u => wf_nonneg s) hint)
    rw [← hval, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hsq (hcont.intervalIntegrable.const_mul _)
      (hint.mono_set ?_) fun u hu => ?_
    · rw [Set.uIcc_of_le hsq, Set.uIcc_of_le (by positivity)]
      exact Set.Icc_subset_Icc_left (by positivity)
    · have hu0 : 0 < u := (pow_pos hk0 2).trans_le hu.1
      have hsu := Real.sqrt_pos.2 hu0
      have huΛ : √u ≤ Λ := (Real.sqrt_le_left hΛ.le).2 hu.2
      have hle : s ≤ xlog C D Λ (√u) :=
        (xlog_strictMonoOn hC hD hΛ).monotoneOn ⟨hk0, hkΛ.le⟩ ⟨hsu, huΛ⟩ (Real.le_sqrt_of_sq_le hu.1)
      refine le_of_eq_of_le ?_ (le_wf hs hle)
      have hL := one_le_log hsu huΛ
      unfold xlog
      rw [Real.sq_sqrt hu0.le]
      generalize Real.log (Real.exp 1 * Λ / √u) = L at *
      have : 0 < L := by linarith
      field_simp
  have h3 : 2 * B ≤ B + σ / (n1 * D * s ^ 2) := by
    refine le_trans ?_ h
    calc 2 * B = 1 / (2 * Real.pi) ^ 2 * (Real.pi * (D / (√2 * C) * (2 * τ))) := by
          rw [hτ]; field_simp; ring
      _ ≤ _ := by gcongr
  have h4 : B ≤ σ / (n1 * D * s ^ 2) := by linarith
  rw [le_div_iff₀ (by positivity)] at h4
  linarith

/-- The logarithmic upper bound for `m²` that comes from inverting the two-dimensional bound. -/
theorem invert_two {M n1 C D Λ m σ : ℝ} (hM : 0 < M) (hn : 0 < n1) (hC : 0 < C) (hD : 0 < D) (hΛ : 0 < Λ)
    (hm : 0 < m) (hm1 : m < 1) (hσ : 0 < σ)
    (H : n1 * C * Λ ^ 4 / (2 * Real.pi * M) *
      (1 / (Real.exp (8 * Real.pi * M * C * (1 - m ^ 2) / (n1 * D * m ^ 2)) - 1)) ≤ σ) :
    m ^ 2 ≤ (1 + n1 * D / (8 * Real.pi * M * C) * Real.log (1 + n1 * C * Λ ^ 4 / (2 * Real.pi * M * σ)))⁻¹ := by
  have hpi := Real.pi_pos
  have hm2 : 0 < 1 - m ^ 2 := by nlinarith
  set t := 8 * Real.pi * M * C * (1 - m ^ 2) / (n1 * D * m ^ 2) with ht
  have ht0 : 0 < t := by positivity
  have he : 0 < Real.exp t - 1 := by
    have := Real.add_one_lt_exp ht0.ne'
    linarith
  have h1 : 1 + n1 * C * Λ ^ 4 / (2 * Real.pi * M * σ) ≤ Real.exp t := by
    rw [mul_one_div, div_le_iff₀ he] at H
    have : n1 * C * Λ ^ 4 / (2 * Real.pi * M * σ) ≤ Real.exp t - 1 := by
      rw [show n1 * C * Λ ^ 4 / (2 * Real.pi * M * σ) = n1 * C * Λ ^ 4 / (2 * Real.pi * M) / σ by field_simp,
        div_le_iff₀ hσ]
      linarith
    linarith
  have h0 : 0 < n1 * C * Λ ^ 4 / (2 * Real.pi * M * σ) := by positivity
  have h2 : Real.log (1 + n1 * C * Λ ^ 4 / (2 * Real.pi * M * σ)) ≤ t :=
    (Real.log_le_iff_le_exp (by positivity)).2 h1
  have h3 : 0 ≤ Real.log (1 + n1 * C * Λ ^ 4 / (2 * Real.pi * M * σ)) := Real.log_nonneg (by linarith)
  rw [le_inv_comm₀ (by positivity) (by positivity)]
  calc 1 + n1 * D / (8 * Real.pi * M * C) * Real.log (1 + n1 * C * Λ ^ 4 / (2 * Real.pi * M * σ))
      ≤ 1 + n1 * D / (8 * Real.pi * M * C) * t := by gcongr
    _ = (m ^ 2)⁻¹ := by rw [ht]; field_simp; ring

/-- The upper bound for `m²` tends to `0` as the dissipation tends to `0`. -/
theorem invert_two_tendsto {M n1 C D Λ : ℝ} (hM : 0 < M) (hn : 0 < n1) (hC : 0 < C) (hD : 0 < D) (hΛ : 0 < Λ) :
    Tendsto (fun σ => (1 + n1 * D / (8 * Real.pi * M * C) * Real.log (1 + n1 * C * Λ ^ 4 / (2 * Real.pi * M * σ)))⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  apply Tendsto.inv_tendsto_atTop
  apply tendsto_atTop_add_const_left
  apply Tendsto.const_mul_atTop (by positivity)
  apply Real.tendsto_log_atTop.comp
  apply tendsto_atTop_add_const_left
  have h : Tendsto (fun σ : ℝ => n1 * C * Λ ^ 4 / (2 * Real.pi * M) * σ⁻¹) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero
  refine h.congr fun σ => ?_
  rw [← div_eq_mul_inv, div_div]

/-- The two-dimensional bound for `m → 1⁻`. -/
theorem bound_two_large_m {M n1 C D Λ : ℝ} (hM : 0 < M) (hn : 0 < n1) (hC : 0 < C) (hD : 0 < D) (hΛ : 0 < Λ) :
    Asymptotics.IsEquivalent (𝓝[<] (1 : ℝ))
      (fun m => n1 * C * Λ ^ 4 / (2 * Real.pi * M) *
        (1 / (Real.exp (8 * Real.pi * M * C * (1 - m ^ 2) / (n1 * D * m ^ 2)) - 1)))
      (fun m => n1 ^ 2 * D * Λ ^ 4 / (16 * Real.pi ^ 2 * M ^ 2) * (m ^ 2 / (1 - m ^ 2))) := by
  have hpi := Real.pi_pos
  have hev : ∀ᶠ m : ℝ in 𝓝[<] 1, 0 < m ∧ m < 1 := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with m hm using hm
  apply Asymptotics.isEquivalent_of_tendsto_one
  have ht : Tendsto (fun m : ℝ => 8 * Real.pi * M * C * (1 - m ^ 2) / (n1 * D * m ^ 2)) (𝓝[<] 1) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have : ContinuousAt (fun m : ℝ => 8 * Real.pi * M * C * (1 - m ^ 2) / (n1 * D * m ^ 2)) 1 := by
        apply ContinuousAt.div (by fun_prop) (by fun_prop)
        positivity
      have h := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      simpa using h
    · filter_upwards [hev] with m hm
      have hm0 := hm.1
      have : 0 < 1 - m ^ 2 := by nlinarith [hm.1, hm.2]
      have h : 0 < 8 * Real.pi * M * C * (1 - m ^ 2) / (n1 * D * m ^ 2) := by positivity
      exact h.ne'
  refine (tendsto_div_exp_sub_one.comp ht).congr' ?_
  filter_upwards [hev] with m hm
  have hm0 := hm.1
  have h1 : 0 < 1 - m ^ 2 := by nlinarith [hm.1, hm.2]
  simp only [Function.comp, Pi.div_apply]
  generalize Real.exp (8 * Real.pi * M * C * (1 - m ^ 2) / (n1 * D * m ^ 2)) - 1 = r
  generalize 1 - m ^ 2 = q at *
  by_cases hr : r = 0
  · simp [hr]
  field_simp
  ring

end NoneqMW
