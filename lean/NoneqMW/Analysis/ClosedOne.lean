-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Analysis.ClosedOneInt
public import NoneqMW.Analysis.ClosedOneNum
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Closed forms: one dimension
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace NoneqMW

open ClosedOne

/-- Optimization over `s` of the lower bound `b s^(1 + 1/γ) - a s²`. -/
theorem ClosedOne.optimize_power{γ a b y : ℝ} (hγ : 1 < γ) (ha : 0 < a) (hb : 0 < b)
    (H : ∀ s, 0 < s → b * (s ^ (1 / γ) * s) - a * s ^ 2 ≤ y) :
    (γ - 1) * (γ + 1) ^ ((γ + 1) / (γ - 1)) / (2 * γ) ^ (2 * γ / (γ - 1)) *
      b ^ (2 * γ / (γ - 1)) * a ^ (-((γ + 1) / (γ - 1))) ≤ y := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  have hγ2 : 0 < γ + 1 := by linarith
  set q : ℝ := (γ + 1) * b / (2 * γ * a) with hq
  have hq0 : 0 < q := by positivity
  have h := H (q ^ (γ / (γ - 1))) (Real.rpow_pos_of_pos hq0 _)
  set e : ℝ := 2 * γ / (γ - 1) with he
  have h1 : (q ^ (γ / (γ - 1))) ^ 2 = q ^ e := by
    rw [← Real.rpow_two, ← Real.rpow_mul hq0.le]
    congr 1
    rw [he]
    ring
  have h2 : (q ^ (γ / (γ - 1))) ^ (1 / γ) * q ^ (γ / (γ - 1)) = q ^ e / q := by
    rw [← Real.rpow_mul hq0.le, ← Real.rpow_add hq0, eq_div_iff hq0.ne']
    nth_rewrite 2 [← Real.rpow_one q]
    rw [← Real.rpow_add hq0]
    congr 1
    rw [he]
    field_simp
    ring
  rw [h1, h2] at h
  have h3 : q ^ e = (γ + 1) ^ e * b ^ e / ((2 * γ) ^ e * a ^ e) := by
    rw [hq, Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hγ2.le hb.le,
      Real.mul_rpow (by positivity) ha.le]
  have h4 : (γ + 1) ^ e = (γ + 1) ^ ((γ + 1) / (γ - 1)) * (γ + 1) := by
    have : (γ + 1) ^ ((γ + 1) / (γ - 1)) * (γ + 1) = (γ + 1) ^ ((γ + 1) / (γ - 1)) * (γ + 1) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
    rw [this, ← Real.rpow_add hγ2]
    congr 1
    rw [he]
    field_simp
    ring
  have h5 : a ^ (-((γ + 1) / (γ - 1))) = a / a ^ e := by
    nth_rewrite 2 [← Real.rpow_one a]
    rw [← Real.rpow_sub ha]
    congr 1
    rw [he]
    field_simp
    ring
  refine le_trans (le_of_eq ?_) h
  have hae : 0 < a ^ e := Real.rpow_pos_of_pos ha _
  have hge : 0 < (2 * γ) ^ e := Real.rpow_pos_of_pos (by positivity) _
  have h6 : b * (q ^ e / q) - a * q ^ e = q ^ e * (a * (γ - 1) / (γ + 1)) := by
    have : b / q = 2 * γ * a / (γ + 1) := by
      rw [hq]
      field_simp
    calc b * (q ^ e / q) - a * q ^ e = q ^ e * (b / q - a) := by ring
      _ = _ := by
        rw [this]
        field_simp
        ring
  rw [h6, h3, h5, h4]
  field_simp

/-- The integral over the interval of wavevectors in terms of the integral of `2 (√(u^(2γ) + 1) - u^γ)`. -/
theorem ClosedOne.integral_wf_power {a Λ s γ : ℝ} (ha : 0 < a) (hΛ : 0 < Λ) (hs : 0 < s) (hγ : 0 < γ) :
    1 / (2 * Real.pi) ^ 1 * ∫ k in {k : Fin 1 → ℝ | sq k ≤ Λ ^ 2}, wf (a * √(sq k) ^ γ) s =
      1 / Real.pi * (s ^ (1 / γ) / (s * a ^ (1 / γ)) *
        ∫ u in Set.Ioc 0 ((a / s) ^ (1 / γ) * Λ), 2 * phi (u ^ γ)) := by
  have hb : 0 < (a / s) ^ (1 / γ) := Real.rpow_pos_of_pos (by positivity) _
  rw [integral_fin_one (fun x => wf (a * x ^ γ) s) hΛ]
  have h1 : ∫ x in Set.Ioc 0 Λ, wf (a * x ^ γ) s =
      ∫ x in Set.Ioc 0 Λ, 1 / s * (2 * phi (((a / s) ^ (1 / γ) * x) ^ γ)) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    rw [← wf_mul _ hs, Real.mul_rpow hb.le hx.1.le, ← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne',
      Real.rpow_one]
    congr 1
    field_simp
  rw [h1, integral_const_mul, integral_scale (fun u => 2 * phi (u ^ γ)) hb, Real.div_rpow ha.le hs.le]
  have := (Real.rpow_pos_of_pos ha (1 / γ)).ne'
  have := (Real.rpow_pos_of_pos hs (1 / γ)).ne'
  have := Real.pi_pos.ne'
  field_simp

/-- One dimension with stiffness `C |k|^γ`, `γ > 1`. Here `B` is `(1 - m²)/((n-1) m²)`. -/
theorem closed_one_power {M n1 C D Λ B σ γ : ℝ} (hM : 0 < M) (hn : 0 < n1) (hC : 0 < C) (hD : 0 < D) (hΛ : 0 < Λ)
    (hB : 0 < B) (hγ : 1 < γ)
    (H : ∀ s, 0 < s → 1 / (2 * Real.pi) ^ 1 * ∫ k in {k : Fin 1 → ℝ | sq k ≤ Λ ^ 2}, wf (C * √(sq k) ^ γ / D) s ≤
      M * B + M * σ / (n1 * D * s ^ 2)) :
    n1 * D * ((γ - 1) * (γ + 1) ^ ((γ + 1) / (γ - 1)) / (2 * γ) ^ (2 * γ / (γ - 1))) *
      (Igam γ / (Real.pi * M)) ^ (2 * γ / (γ - 1)) * (D / C) ^ (2 / (γ - 1)) *
      (B + D / (Real.pi * M * (γ - 1) * C * Λ ^ (γ - 1))) ^ (-((γ + 1) / (γ - 1))) ≤ σ := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  have hπ := Real.pi_pos
  have hG : 0 < Igam γ := by
    have h1 : 1 / (2 * γ) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      linarith
    have h2 := Real.Gamma_pos_of_pos (show 0 < 1 / (2 * γ) by positivity)
    have h3 := Real.Gamma_pos_of_pos (show 0 < 1 / 2 - 1 / (2 * γ) by linarith)
    unfold Igam
    positivity
  have hc : 0 < C / D := by positivity
  have hDC : 0 < D / C := by positivity
  have hΛγ : 0 < Λ ^ (γ - 1) := Real.rpow_pos_of_pos hΛ _
  set A : ℝ := B + D / (Real.pi * M * (γ - 1) * C * Λ ^ (γ - 1)) with hA
  have hA0 : 0 < A := by positivity
  set b : ℝ := Igam γ / (Real.pi * M) * (D / C) ^ (1 / γ) with hb
  have hb0 : 0 < b := by positivity
  have key : ∀ s, 0 < s → b * (s ^ (1 / γ) * s) - A * s ^ 2 ≤ σ / (n1 * D) := by
    intro s hs
    have h := H s hs
    have hr : ∀ k : Fin 1 → ℝ, C * √(sq k) ^ γ / D = C / D * √(sq k) ^ γ := fun k => by ring
    simp only [hr] at h
    rw [integral_wf_power hc hΛ hs hγ0] at h
    have hsγ : 0 < s ^ (1 / γ) := Real.rpow_pos_of_pos hs _
    have haγ : 0 < (C / D) ^ (1 / γ) := Real.rpow_pos_of_pos hc _
    have hU : 0 < (C / D / s) ^ (1 / γ) * Λ := by positivity
    have h1 := phi_Ioc hγ hU
    have h2 : 1 / Real.pi * (s ^ (1 / γ) / (s * (C / D) ^ (1 / γ)) *
        (Igam γ - ((C / D / s) ^ (1 / γ) * Λ) ^ (1 - γ) / (γ - 1))) ≤ M * B + M * σ / (n1 * D * s ^ 2) :=
      le_trans (by gcongr) h
    have h3 : ((C / D / s) ^ (1 / γ) * Λ) ^ (1 - γ) =
        (C / D) ^ (1 / γ) / s ^ (1 / γ) * (s / (C / D)) / Λ ^ (γ - 1) := by
      rw [Real.mul_rpow (by positivity) hΛ.le, ← Real.rpow_mul (by positivity),
        show 1 / γ * (1 - γ) = 1 / γ - 1 by field_simp, Real.rpow_sub (by positivity), Real.rpow_one,
        Real.div_rpow hc.le hs.le, show 1 - γ = -(γ - 1) by ring, Real.rpow_neg hΛ.le]
      field_simp
    have h4 : (D / C) ^ (1 / γ) = 1 / (C / D) ^ (1 / γ) := by
      rw [one_div ((C / D) ^ (1 / γ)), ← Real.inv_rpow hc.le, inv_div]
    have h5 : 1 / Real.pi * (s ^ (1 / γ) / (s * (C / D) ^ (1 / γ)) *
        (Igam γ - ((C / D / s) ^ (1 / γ) * Λ) ^ (1 - γ) / (γ - 1))) =
        M / s ^ 2 * (b * (s ^ (1 / γ) * s) - (A - B) * s ^ 2) := by
      rw [h3, hb, hA, h4]
      generalize s ^ (1 / γ) = x1 at hsγ
      generalize (C / D) ^ (1 / γ) = x2 at haγ
      field_simp
      ring
    rw [h5] at h2
    have h6 : M * B + M * σ / (n1 * D * s ^ 2) = M / s ^ 2 * (B * s ^ 2 + σ / (n1 * D)) := by
      field_simp
    rw [h6] at h2
    have h7 := le_of_mul_le_mul_left h2 (by positivity)
    linarith
  have h := optimize_power hγ hA0 hb0 key
  rw [le_div_iff₀ (by positivity)] at h
  refine le_trans (le_of_eq ?_) h
  have h8 : b ^ (2 * γ / (γ - 1)) = (Igam γ / (Real.pi * M)) ^ (2 * γ / (γ - 1)) * (D / C) ^ (2 / (γ - 1)) := by
    rw [hb, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hDC.le]
    congr 2
    field_simp
  rw [h8]
  ring

theorem c1inf_eq_Igam : c1inf = Igam 2 := by
  rw [c1inf, Igam, show (1 : ℝ) / (2 * 2) = 1 / 4 by norm_num, show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num,
    show (2 : ℝ) + 1 = 3 by norm_num, pow_two]

theorem ClosedOne.sqrt_sq_rpow_two (k : Fin 1 → ℝ) : √(sq k) ^ (2 : ℝ) = sq k := by
  have h : 0 ≤ sq k := Finset.sum_nonneg fun c _ => sq_nonneg _
  rw [Real.rpow_two, Real.sq_sqrt h]

/-- One dimension with quadratic stiffness. -/
theorem closed_one {M n1 C D Λ B σ : ℝ} (hM : 0 < M) (hn : 0 < n1) (hC : 0 < C) (hD : 0 < D) (hΛ : 0 < Λ)
    (hB : 0 < B)
    (H : ∀ s, 0 < s → 1 / (2 * Real.pi) ^ 1 * ∫ k in {k : Fin 1 → ℝ | sq k ≤ Λ ^ 2}, wf (C * sq k / D) s ≤
      M * B + M * σ / (n1 * D * s ^ 2)) :
    27 * c1inf ^ 4 / (256 * Real.pi ^ 4 * M ^ 4) * (D ^ 3 / C ^ 2) * (n1 / (B + D / (Real.pi * M * C * Λ)) ^ 3) ≤ σ := by
  have hr : ∀ k : Fin 1 → ℝ, √(sq k) ^ (2 : ℝ) = sq k := sqrt_sq_rpow_two
  have h := closed_one_power (γ := 2) hM hn hC hD hΛ hB one_lt_two (by simpa only [hr] using H)
  have hA0 : 0 < B + D / (Real.pi * M * C * Λ) := by
    have := Real.pi_pos
    positivity
  refine le_trans (le_of_eq ?_) h
  rw [← c1inf_eq_Igam, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, show ((2 : ℝ) + 1) / 1 = (3 : ℕ) by norm_num,
    show (2 : ℝ) * 2 / 1 = (4 : ℕ) by norm_num, show (2 : ℝ) / 1 = (2 : ℕ) by norm_num, Real.rpow_neg (by
      rw [mul_one]
      exact hA0.le), Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast,
      mul_one]
  have := Real.pi_pos
  field_simp
  ring

theorem ClosedOne.c1_eq {U : ℝ} (hU : 0 ≤ U) : c1 U = ∫ u in Set.Ioc 0 U, 2 * phi (u ^ (2 : ℝ)) := by
  rw [c1, intervalIntegral.integral_of_le hU]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
  simp only [phi, Real.rpow_two]
  ring_nf

/-- The integral over the interval of wavevectors in terms of `c₁(U)`, `U = Λ √(C/(D s))`. -/
theorem integral_wf_one {C D Λ s : ℝ} (hC : 0 < C) (hD : 0 < D) (hΛ : 0 < Λ) (hs : 0 < s) :
    1 / (2 * Real.pi) ^ 1 * ∫ k in {k : Fin 1 → ℝ | sq k ≤ Λ ^ 2}, wf (C * sq k / D) s =
      1 / Real.pi * √(D / C) * (c1 (Λ * √(C / (D * s))) / √s) := by
  have hr : ∀ k : Fin 1 → ℝ, C * sq k / D = C / D * √(sq k) ^ (2 : ℝ) := fun k => by
    rw [sqrt_sq_rpow_two]
    ring
  have hc : 0 < C / D := by positivity
  simp only [hr]
  rw [integral_wf_power hc hΛ hs two_pos, c1_eq (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, div_div, mul_comm (√(C / (D * s))) Λ]
  have h1 : √(D / C) = 1 / √(C / D) := by
    rw [one_div, ← Real.sqrt_inv, inv_div]
  have h2 : 0 < √(C / D) := Real.sqrt_pos.2 hc
  have h3 : 0 < √s := Real.sqrt_pos.2 hs
  have h4 : √s / (s * √(C / D)) = 1 / √(C / D) / √s := by
    rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
    nth_rewrite 3 [← Real.mul_self_sqrt hs.le]
    ring
  rw [h1, h4]
  ring

theorem c1_tendsto : Tendsto c1 atTop (𝓝 c1inf) := by
  rw [c1inf_eq_Igam, ← integral_phi one_lt_two]
  refine (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_phi one_lt_two) tendsto_id).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with U hU
  rw [c1_eq hU, id, intervalIntegral.integral_of_le hU]

theorem c1_tail {U : ℝ} (hU : 0 < U) : c1inf - c1 U ≤ 1 / U := by
  have h := phi_Ioc (γ := 2) one_lt_two hU
  rw [← c1inf_eq_Igam, ← c1_eq hU.le, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one,
    show (2 : ℝ) - 1 = 1 by norm_num, div_one] at h
  rw [one_div]
  linarith

/-- `c₁(∞) ≈ 2.47210` -/
theorem c1inf_approx : |c1inf - 2.47210| ≤ 0.000005 := by
  have h := Igam_two_bounds
  rw [c1inf_eq_Igam, abs_le]
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- The coefficient of the asymptotic formulas is `0.0404379` up to `0.00000005`. -/
theorem coeff_approx : |27 * c1inf ^ 4 / (256 * Real.pi ^ 4) - 0.0404379| ≤ 0.00000005 := by
  obtain ⟨h1, h2⟩ := Igam_two_bounds
  rw [← c1inf_eq_Igam] at h1 h2
  have h3 := Real.pi_gt_d20.le
  have h4 := Real.pi_lt_d20.le
  have h5 : (2.47209952 : ℝ) ^ 4 ≤ c1inf ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
  have h6 : c1inf ^ 4 ≤ (2.4720996 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) h2 4
  have h7 := pow_le_pow_left₀ (by norm_num) h3 4
  have h8 := pow_le_pow_left₀ Real.pi_pos.le h4 4
  have h9 : 0 < 256 * Real.pi ^ 4 := by
    have := Real.pi_pos
    positivity
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ h9, div_le_iff₀ h9]
  constructor
  · norm_num at h5 h8 ⊢
    linarith
  · norm_num at h6 h7 ⊢
    linarith

/-- The one-dimensional bound for small `m`, with `M = 1`. -/
theorem bound_one_small_m {n1 C D Λ : ℝ} (hn : 0 < n1) (hC : 0 < C) (hD : 0 < D) (hΛ : 0 < Λ) :
    Asymptotics.IsEquivalent (𝓝[>] (0 : ℝ))
      (fun m => 27 * c1inf ^ 4 / (256 * Real.pi ^ 4) * (D ^ 3 / C ^ 2) *
        (n1 / ((1 - m ^ 2) / (n1 * m ^ 2) + D / (Real.pi * C * Λ)) ^ 3))
      (fun m => 27 * c1inf ^ 4 / (256 * Real.pi ^ 4) * (D ^ 3 / C ^ 2) * n1 ^ 4 * m ^ 6 / (1 - m ^ 2) ^ 3) := by
  set K : ℝ := 27 * c1inf ^ 4 / (256 * Real.pi ^ 4) * (D ^ 3 / C ^ 2)
  set E : ℝ := D / (Real.pi * C * Λ) with hE
  have hE0 : 0 < E := by
    have := Real.pi_pos
    positivity
  refine Asymptotics.isEquivalent_iff_exists_eq_mul.2
    ⟨fun m => ((1 - m ^ 2) / (1 - m ^ 2 + E * n1 * m ^ 2)) ^ 3, ?_, ?_⟩
  · have h : ContinuousAt (fun m : ℝ => ((1 - m ^ 2) / (1 - m ^ 2 + E * n1 * m ^ 2)) ^ 3) 0 := by
      refine ContinuousAt.pow (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)) 3
    have h1 := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h1
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with m hm
    have hm0 : 0 < m := hm.1
    have hm1 : 0 < 1 - m ^ 2 := by nlinarith [hm.2]
    have h2 : 0 < 1 - m ^ 2 + E * n1 * m ^ 2 := by positivity
    have h3 : (1 - m ^ 2) / (n1 * m ^ 2) + E = (1 - m ^ 2 + E * n1 * m ^ 2) / (n1 * m ^ 2) := by
      field_simp
    simp only [Pi.mul_apply]
    rw [h3]
    field_simp

/-- The tail bound for every exponent `γ > 1`: `I_γ(∞) - I_γ(U) ≤ 1/((γ-1) U^{γ-1})`. -/
theorem Igam_tail {γ U : ℝ} (hγ : 1 < γ) (hU : 0 < U) :
    Igam γ - ∫ u in (0 : ℝ)..U, 2 * (√(u ^ (2 * γ) + 1) - u ^ γ) ≤ 1 / ((γ - 1) * U ^ (γ - 1)) := by
  have h := phi_Ioc hγ hU
  have h1 : ∫ u in (0 : ℝ)..U, 2 * (√(u ^ (2 * γ) + 1) - u ^ γ) = ∫ u in Set.Ioc 0 U, 2 * phi (u ^ γ) := by
    rw [intervalIntegral.integral_of_le hU.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    simp only [phi]
    rw [← Real.rpow_natCast (u ^ γ) 2, ← Real.rpow_mul hu.1.le, mul_comm γ]
    norm_num
  have h2 : U ^ (1 - γ) / (γ - 1) = 1 / ((γ - 1) * U ^ (γ - 1)) := by
    rw [show 1 - γ = -(γ - 1) by ring, Real.rpow_neg hU.le]
    field_simp
  rw [h1, ← h2]
  linarith

/-- The asymptotic form of the one-dimensional bound in the scaling limit `D/(C_F Λ) ≪ (1 - m²)/((n-1) m²)`. -/
theorem bound_one_scaling {β : Type} {l : Filter β} {n1 C D Λ m : β → ℝ} (hn : ∀ i, 0 < n1 i) (hC : ∀ i, 0 < C i)
    (hD : ∀ i, 0 < D i) (hΛ : ∀ i, 0 < Λ i) (hm : ∀ i, 0 < m i) (hm1 : ∀ i, m i < 1)
    (h : Tendsto (fun i => D i / (C i * Λ i) / ((1 - m i ^ 2) / (n1 i * m i ^ 2))) l (𝓝 0)) :
    Asymptotics.IsEquivalent l
      (fun i => 27 * c1inf ^ 4 / (256 * Real.pi ^ 4) * (D i ^ 3 / C i ^ 2) *
        (n1 i / ((1 - m i ^ 2) / (n1 i * m i ^ 2) + D i / (Real.pi * C i * Λ i)) ^ 3))
      (fun i => 27 * c1inf ^ 4 / (256 * Real.pi ^ 4) * (D i ^ 3 / C i ^ 2) * n1 i ^ 4 * m i ^ 6 / (1 - m i ^ 2) ^ 3) := by
  refine Asymptotics.isEquivalent_iff_exists_eq_mul.2
    ⟨fun i => (1 / (1 + D i / (C i * Λ i) / ((1 - m i ^ 2) / (n1 i * m i ^ 2)) / Real.pi)) ^ 3, ?_, ?_⟩
  · have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).div ((h.div_const Real.pi).const_add 1) (by simp)).pow 3
    simpa using h1
  · refine Eventually.of_forall fun i => ?_
    have h1 : 0 < 1 - m i ^ 2 := by nlinarith [hm i, hm1 i]
    have := hn i
    have := hC i
    have := hD i
    have := hΛ i
    have := hm i
    have := Real.pi_pos
    simp only [Pi.mul_apply]
    have h2 : (1 - m i ^ 2) / (n1 i * m i ^ 2) + D i / (Real.pi * C i * Λ i) =
        (1 - m i ^ 2) / (n1 i * m i ^ 2) * (1 + D i / (C i * Λ i) / ((1 - m i ^ 2) / (n1 i * m i ^ 2)) / Real.pi) := by
      field_simp
    have h3 : 0 < 1 + D i / (C i * Λ i) / ((1 - m i ^ 2) / (n1 i * m i ^ 2)) / Real.pi := by positivity
    rw [h2]
    generalize 1 + D i / (C i * Λ i) / ((1 - m i ^ 2) / (n1 i * m i ^ 2)) / Real.pi = w at h3 ⊢
    field_simp

end NoneqMW
