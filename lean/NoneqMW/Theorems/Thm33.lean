-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Defs
public import NoneqMW.Proofs.LatticeBounds
public import NoneqMW.Analysis.ClosedTwo
public import NoneqMW.Analysis.ClosedOne
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Lower bounds for the entropy production and the no-go theorem: statements

`n - 1` is `p + 1`. All limits of dissipation rates are taken in the extended real numbers.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace NoneqMW

/-- The logarithmic stiffness is a continuous function of the wavevector. -/
theorem continuous_log_stiffness {d : ℕ} (C c : ℝ) (hc : 0 < c) :
    Continuous fun k : Fin d → ℝ => C * sq k * Real.log (c / √(sq k)) := by
  have h : ∀ k : Fin d → ℝ, C * sq k * Real.log (c / √(sq k)) =
      C * (sq k * Real.log c - √(sq k) * (√(sq k) * Real.log √(sq k))) := by
    intro k
    rcases (sq_nonneg' k).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have h1 : 0 < √(sq k) := Real.sqrt_pos.2 h0
      rw [Real.log_div hc.ne' h1.ne', ← mul_assoc (√(sq k)), Real.mul_self_sqrt h0.le]; ring
  simp only [h]
  have h1 : Continuous fun k : Fin d → ℝ => √(sq k) := Real.continuous_sqrt.comp continuous_sq
  have h2 : Continuous fun k : Fin d → ℝ => √(sq k) * Real.log √(sq k) := Real.continuous_mul_log.comp h1
  exact continuous_const.mul ((continuous_sq.mul continuous_const).sub (h1.mul h2))

theorem log_stiffness_nonneg {d : ℕ} {C Λ : ℝ} (hC : 0 < C) (hΛ : 0 < Λ) (k : Fin d → ℝ) (hk : sq k ≤ Λ ^ 2) :
    0 ≤ C * sq k * Real.log (Real.exp 1 * Λ / √(sq k)) := by
  rcases (sq_nonneg' k).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · have h1 : 0 < √(sq k) := Real.sqrt_pos.2 h0
    have h2 : √(sq k) ≤ Λ := Real.sqrt_le_iff.2 ⟨hΛ.le, hk⟩
    refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
    rw [le_div_iff₀ h1]
    have := Real.add_one_le_exp (1 : ℝ)
    nlinarith

section Lattice

variable {p : ℕ} {D : ℝ} {Ls Ms : ℕ → ℕ} [∀ i, NeZero (Ls i)] {W : ℕ → Type} [∀ i, MeasurableSpace (W i)]

/-- **Theorem 3.3(1).** Two dimensions, `M` layers, quadratic stiffness. -/
theorem bound_two {M : ℕ} {X : ∀ i, ℝ → Model p 2 (Site 2 (Ls i) M) (W i)} (hX : LatticeFamily D Ls (fun _ => M) W X)
    {m CF Λ : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hCF : 0 < CF) (hΛ : 0 < Λ) (hΛ' : Λ ≤ Real.pi)
    (hK : StiffAt X Λ fun k => CF * sq k) :
    (((p + 1) * CF * Λ ^ 4 / (2 * Real.pi * M) *
      (1 / (Real.exp (8 * Real.pi * M * CF * (1 - m ^ 2) / ((p + 1) * D * m ^ 2)) - 1)) : ℝ) : EReal) ≤
      sigLim fun i h => (X i h).sigFluct := by
  have hD := noise_pos hX
  have hM' : (0 : ℝ) < M := by exact_mod_cast hX.layers 0
  have hm0 := hm.1
  have hm1 : 0 < 1 - m ^ 2 := by nlinarith [hm.2.1]
  have hB : 0 < (1 - m ^ 2) / ((p + 1) * m ^ 2) := by positivity
  have hn : (0 : ℝ) < p + 1 := by positivity
  refine family_ereal two_pos hX hm hΛ hΛ' _ (by have := continuous_sq (d := 2); fun_prop)
    (fun k _ => mul_nonneg hCF.le (sq_nonneg' k)) hK fun σ hσ => ?_
  have h := closed_two hM' hn hCF hD hΛ hB fun y hy => family_bound two_pos hX hm hΛ hΛ' hy _
    (by have := continuous_sq (d := 2); fun_prop) (fun k _ => mul_nonneg hCF.le (sq_nonneg' k)) hK hσ
  have e : 8 * Real.pi * M * CF * ((1 - m ^ 2) / ((p + 1) * m ^ 2)) / D =
      8 * Real.pi * M * CF * (1 - m ^ 2) / ((p + 1) * D * m ^ 2) := by field_simp
  rwa [e] at h

/-- **Theorem 3.3(1), upper bound for the order.** Inverting the bound, under its hypotheses: if the limiting dissipation is `σ`,
then `σ > 0` and `m² ≤ [1 + ((n-1) D/(8π M C_F)) ln(1 + (n-1) C_F Λ⁴/(2π M σ))]⁻¹`. -/
theorem order_le {M : ℕ} {X : ∀ i, ℝ → Model p 2 (Site 2 (Ls i) M) (W i)} (hX : LatticeFamily D Ls (fun _ => M) W X)
    {m CF Λ σ : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hCF : 0 < CF) (hΛ : 0 < Λ) (hΛ' : Λ ≤ Real.pi)
    (hK : StiffAt X Λ fun k => CF * sq k) (hσ : sigLim (fun i h => (X i h).sigFluct) = σ) :
    0 < σ ∧ m ^ 2 ≤ (1 + (p + 1) * D / (8 * Real.pi * M * CF) *
      Real.log (1 + (p + 1) * CF * Λ ^ 4 / (2 * Real.pi * M * σ)))⁻¹ := by
  have hD := noise_pos hX
  have hM' : (0 : ℝ) < M := by exact_mod_cast hX.layers 0
  have hm0 := hm.1
  have hm1 : 0 < 1 - m ^ 2 := by nlinarith [hm.2.1]
  have h := bound_two hX hm hCF hΛ hΛ' hK
  rw [hσ, EReal.coe_le_coe_iff] at h
  have h1 : 1 < Real.exp (8 * Real.pi * M * CF * (1 - m ^ 2) / ((p + 1) * D * m ^ 2)) :=
    Real.one_lt_exp_iff.2 (by positivity)
  have hσ0 : 0 < σ := by
    refine lt_of_lt_of_le ?_ h
    have : 0 < Real.exp (8 * Real.pi * M * CF * (1 - m ^ 2) / ((p + 1) * D * m ^ 2)) - 1 := by linarith
    positivity
  exact ⟨hσ0, invert_two hM' (by positivity) hCF hD hΛ hm0 hm.2.1 hσ0 h⟩

/-- **Theorem 3.3(2), family of inequalities.** One dimension, for every `s = x_* > 0`. -/
theorem bound_one_family {M : ℕ} {X : ∀ i, ℝ → Model p 1 (Site 1 (Ls i) M) (W i)}
    (hX : LatticeFamily D Ls (fun _ => M) W X) {m CF Λ : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hCF : 0 < CF)
    (hΛ : 0 < Λ) (hΛ' : Λ ≤ Real.pi) (hK : StiffAt X Λ fun k => CF * sq k) {σ : ℝ}
    (hσ : sigLim (fun i h => (X i h).sigFluct) = σ) (s : ℝ) (hs : 0 < s) :
    1 / Real.pi * √(D / CF) * (c1 (Λ * √(CF / (D * s))) / √s) ≤
      M * (1 - m ^ 2) / ((p + 1) * m ^ 2) + M * σ / ((p + 1) * D * s ^ 2) := by
  have hD := noise_pos hX
  rw [← integral_wf_one hCF hD hΛ hs]
  refine (family_bound one_pos hX hm hΛ hΛ' hs _ (by have := continuous_sq (d := 1); fun_prop)
    (fun k _ => mul_nonneg hCF.le (sq_nonneg' k)) hK hσ).trans (le_of_eq ?_)
  ring

/-- **Theorem 3.3(2).** One dimension, `M` layers, quadratic stiffness, exact cutoff. -/
theorem bound_one {M : ℕ} {X : ∀ i, ℝ → Model p 1 (Site 1 (Ls i) M) (W i)} (hX : LatticeFamily D Ls (fun _ => M) W X)
    {m CF Λ : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hCF : 0 < CF) (hΛ : 0 < Λ) (hΛ' : Λ ≤ Real.pi)
    (hK : StiffAt X Λ fun k => CF * sq k) :
    ((27 * c1inf ^ 4 / (256 * Real.pi ^ 4 * M ^ 4) * (D ^ 3 / CF ^ 2) *
      ((p + 1) / ((1 - m ^ 2) / ((p + 1) * m ^ 2) + D / (Real.pi * M * CF * Λ)) ^ 3) : ℝ) : EReal) ≤
      sigLim fun i h => (X i h).sigFluct := by
  have hD := noise_pos hX
  have hM' : (0 : ℝ) < M := by exact_mod_cast hX.layers 0
  have hm0 := hm.1
  have hm1 : 0 < 1 - m ^ 2 := by nlinarith [hm.2.1]
  have hB : 0 < (1 - m ^ 2) / ((p + 1) * m ^ 2) := by positivity
  have hn : (0 : ℝ) < p + 1 := by positivity
  refine family_ereal one_pos hX hm hΛ hΛ' _ (by have := continuous_sq (d := 1); fun_prop)
    (fun k _ => mul_nonneg hCF.le (sq_nonneg' k)) hK fun σ hσ => ?_
  exact closed_one hM' hn hCF hD hΛ hB fun y hy => family_bound one_pos hX hm hΛ hΛ' hy _
    (by have := continuous_sq (d := 1); fun_prop) (fun k _ => mul_nonneg hCF.le (sq_nonneg' k)) hK hσ

/-- **Theorem 3.3(3), `d = 1`, `ν ∈ (2, 3)`, `γ = ν - 1`.** -/
theorem bound_power {X : ∀ i, ℝ → Model p 1 (Site 1 (Ls i) 1) (W i)} (hX : LatticeFamily D Ls (fun _ => 1) W X)
    {m C Λ γ : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hC : 0 < C) (hΛ : 0 < Λ) (hΛ' : Λ ≤ Real.pi)
    (hγ : 1 < γ) (hγ' : γ < 2) (hK : StiffAt X Λ fun k => C * √(sq k) ^ γ) :
    (((p + 1) * D * ((γ - 1) * (γ + 1) ^ ((γ + 1) / (γ - 1)) / (2 * γ) ^ (2 * γ / (γ - 1))) *
      (Igam γ / Real.pi) ^ (2 * γ / (γ - 1)) * (D / C) ^ (2 / (γ - 1)) *
      ((1 - m ^ 2) / ((p + 1) * m ^ 2) + D / (Real.pi * (γ - 1) * C * Λ ^ (γ - 1))) ^ (-((γ + 1) / (γ - 1))) : ℝ) :
        EReal) ≤ sigLim fun i h => (X i h).sigFluct := by
  have hD := noise_pos hX
  have hm0 := hm.1
  have hm1 : 0 < 1 - m ^ 2 := by nlinarith [hm.2.1]
  have hB : 0 < (1 - m ^ 2) / ((p + 1) * m ^ 2) := by positivity
  have hn : (0 : ℝ) < p + 1 := by positivity
  have hc : Continuous fun k : Fin 1 → ℝ => C * √(sq k) ^ γ :=
    continuous_const.mul ((Real.continuous_sqrt.comp continuous_sq).rpow_const fun _ => Or.inr (by linarith))
  refine family_ereal one_pos hX hm hΛ hΛ' _ hc (fun k _ => by positivity) hK fun σ hσ => ?_
  have h := closed_one_power (M := 1) one_pos hn hC hD hΛ hB hγ fun y hy => by
    simpa using family_bound one_pos hX hm hΛ hΛ' hy _ hc (fun k _ => by positivity) hK hσ
  simpa only [mul_one] using h

/-- **Theorem 3.3(3), `d = 1`, `ν = 2`.** Linear stiffness. -/
theorem bound_one_linear {X : ∀ i, ℝ → Model p 1 (Site 1 (Ls i) 1) (W i)} (hX : LatticeFamily D Ls (fun _ => 1) W X)
    {m C Λ : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hC : 0 < C) (hΛ : 0 < Λ) (hΛ' : Λ ≤ Real.pi)
    (hK : StiffAt X Λ fun k => C * √(sq k)) :
    ((2 * (p + 1) * C * Λ ^ 2 / Real.pi *
      (1 / (Real.exp (2 * Real.pi * C * (1 - m ^ 2) / ((p + 1) * D * m ^ 2)) - 1)) : ℝ) : EReal) ≤
      sigLim fun i h => (X i h).sigFluct := by
  have hD := noise_pos hX
  have hm0 := hm.1
  have hm1 : 0 < 1 - m ^ 2 := by nlinarith [hm.2.1]
  have hB : 0 < (1 - m ^ 2) / ((p + 1) * m ^ 2) := by positivity
  have hn : (0 : ℝ) < p + 1 := by positivity
  have hc : Continuous fun k : Fin 1 → ℝ => C * √(sq k) :=
    continuous_const.mul (Real.continuous_sqrt.comp continuous_sq)
  refine family_ereal one_pos hX hm hΛ hΛ' _ hc (fun k _ => by positivity) hK fun σ hσ => ?_
  have h := closed_one_linear (M := 1) one_pos hn hC hD hΛ hB fun y hy => by
    simpa using family_bound one_pos hX hm hΛ hΛ' hy _ hc (fun k _ => by positivity) hK hσ
  have e : 2 * Real.pi * 1 * C * ((1 - m ^ 2) / ((p + 1) * m ^ 2)) / D =
      2 * Real.pi * C * (1 - m ^ 2) / ((p + 1) * D * m ^ 2) := by field_simp
  rwa [e, mul_one] at h

/-- **Theorem 3.3(3), `(d, ν) = (2, 4)`.** Stiffness with a logarithm in two dimensions. -/
theorem bound_two_log {X : ∀ i, ℝ → Model p 2 (Site 2 (Ls i) 1) (W i)} (hX : LatticeFamily D Ls (fun _ => 1) W X)
    {m C Λ : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hC : 0 < C) (hΛ : 0 < Λ) (hΛ' : Λ ≤ Real.pi)
    (hK : StiffAt X Λ fun k => C * sq k * Real.log (Real.exp 1 * Λ / √(sq k))) :
    let k0 := Real.exp 1 * Λ *
      Real.exp (-Real.exp (4 * Real.pi * √2 * C * (1 - m ^ 2) / ((p + 1) * D * m ^ 2)))
    0 < k0 ∧ k0 < Λ ∧ 0 < (1 - m ^ 2) / m ^ 2 * D * xlog C D Λ k0 ^ 2 ∧
      (((1 - m ^ 2) / m ^ 2 * D * xlog C D Λ k0 ^ 2 : ℝ) : EReal) ≤ sigLim fun i h => (X i h).sigFluct := by
  have hD := noise_pos hX
  have hm0 := hm.1
  have hm1 : 0 < 1 - m ^ 2 := by nlinarith [hm.2.1]
  have hB : 0 < (1 - m ^ 2) / ((p + 1) * m ^ 2) := by positivity
  have hn : (0 : ℝ) < p + 1 := by positivity
  have hc := continuous_log_stiffness (d := 2) C (Real.exp 1 * Λ) (by positivity)
  intro k0
  have hk0 : k0 = Real.exp 1 * Λ *
      Real.exp (-Real.exp (4 * Real.pi * √2 * C * ((1 - m ^ 2) / ((p + 1) * m ^ 2)) / D)) := by
    have e : 4 * Real.pi * √2 * C * ((1 - m ^ 2) / ((p + 1) * m ^ 2)) / D =
        4 * Real.pi * √2 * C * (1 - m ^ 2) / ((p + 1) * D * m ^ 2) := by field_simp
    rw [e]
  have key : ∀ σ : ℝ, sigLim (fun i h => (X i h).sigFluct) = σ → _ := fun σ hσ =>
    closed_two_log hn hC hD hΛ hB fun y hy => by
      have h := family_bound two_pos hX hm hΛ hΛ' hy _ hc (fun k hk => log_stiffness_nonneg hC hΛ k hk) hK hσ
      have e : ∀ k : Fin 2 → ℝ, xlog C D Λ √(sq k) = C * sq k * Real.log (Real.exp 1 * Λ / √(sq k)) / D := by
        intro k; rw [xlog, Real.sq_sqrt (sq_nonneg' k)]; ring
      simpa only [e, Nat.cast_one, one_mul] using h
  have e2 : (p + 1 : ℝ) * ((1 - m ^ 2) / ((p + 1) * m ^ 2)) * D = (1 - m ^ 2) / m ^ 2 * D := by field_simp
  have hpos : 0 < k0 ∧ k0 < Λ := by
    refine ⟨by positivity, ?_⟩
    have h1 : 1 < Real.exp (4 * Real.pi * √2 * C * (1 - m ^ 2) / ((p + 1) * D * m ^ 2)) :=
      Real.one_lt_exp_iff.2 (by positivity)
    calc k0 = Λ * Real.exp (1 - Real.exp (4 * Real.pi * √2 * C * (1 - m ^ 2) / ((p + 1) * D * m ^ 2))) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
      _ < Λ * 1 := mul_lt_mul_of_pos_left (by rw [Real.exp_lt_one_iff]; linarith) hΛ
      _ = Λ := mul_one Λ
  have hx : 0 < xlog C D Λ k0 := by
    have h1 : 1 < Real.exp 1 * Λ / k0 := by
      rw [one_lt_div hpos.1]
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith [hpos.2]
    have := Real.log_pos h1
    have := hpos.1
    unfold xlog; positivity
  refine ⟨hpos.1, hpos.2, by positivity, ?_⟩
  refine family_ereal two_pos hX hm hΛ hΛ' _ hc (fun k hk => log_stiffness_nonneg hC hΛ k hk) hK fun σ hσ => ?_
  have h := (key σ hσ).2.2.2
  rw [← hk0, e2] at h
  exact h

/-- **Theorem 3.3(3), `(d, ν) = (1, 3)`.** Stiffness with a logarithm in one dimension: for every `δ ∈ (0, 1)` the
power-law bound holds with `γ = 2 - δ` and `C_ν = C (eΛ)^δ / δ`, and it is strictly positive. -/
theorem bound_one_log {X : ∀ i, ℝ → Model p 1 (Site 1 (Ls i) 1) (W i)} (hX : LatticeFamily D Ls (fun _ => 1) W X)
    {m C Λ δ : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hC : 0 < C) (hΛ : 0 < Λ) (hΛ' : Λ ≤ Real.pi)
    (hδ : 0 < δ) (hδ' : δ < 1) (hK : StiffAt X Λ fun k => C * sq k * Real.log (Real.exp 1 * Λ / √(sq k))) :
    let γ := 2 - δ
    let Cν := C * (Real.exp 1 * Λ) ^ δ / δ
    let b : ℝ := (p + 1) * D * ((γ - 1) * (γ + 1) ^ ((γ + 1) / (γ - 1)) / (2 * γ) ^ (2 * γ / (γ - 1))) *
      (Igam γ / Real.pi) ^ (2 * γ / (γ - 1)) * (D / Cν) ^ (2 / (γ - 1)) *
      ((1 - m ^ 2) / ((p + 1) * m ^ 2) + D / (Real.pi * (γ - 1) * Cν * Λ ^ (γ - 1))) ^ (-((γ + 1) / (γ - 1)))
    0 < b ∧ (b : EReal) ≤ sigLim fun i h => (X i h).sigFluct := by
  intro γ Cν b
  have hD := noise_pos hX
  have hm0 := hm.1
  have hm1 : 0 < 1 - m ^ 2 := by nlinarith [hm.2.1]
  have hγ1 : 1 < γ := by change 1 < 2 - δ; linarith
  have hγ2 : γ < 2 := by change 2 - δ < 2; linarith
  have hCν : 0 < Cν := by positivity
  have hI : 0 < Igam γ := by
    have h1 : 1 / (2 * γ) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
    have h2 : 0 < Real.Gamma (1 / (2 * γ)) := Real.Gamma_pos_of_pos (by positivity)
    have h3 : 0 < Real.Gamma (1 / 2 - 1 / (2 * γ)) := Real.Gamma_pos_of_pos (by linarith)
    unfold Igam; positivity
  refine ⟨?_, ?_⟩
  · have h1 : 0 < γ - 1 := by linarith
    have h2 : 0 < γ := by linarith
    positivity
  · refine bound_power hX hm hCν hΛ hΛ' hγ1 hγ2 fun ε hε => ?_
    filter_upwards [hK ε hε] with h hh
    filter_upwards [hh] with i hi a z h0 h1
    refine (hi a z h0 h1).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    set t := √(sq (kBZ (Ls i) z)) with ht
    have ht0 : 0 < t := Real.sqrt_pos.2 h0
    have hts : sq (kBZ (Ls i) z) = t ^ 2 := (Real.sq_sqrt h0.le).symm
    have h2 : Real.log (Real.exp 1 * Λ / t) ≤ (Real.exp 1 * Λ / t) ^ δ / δ :=
      Real.log_le_rpow_div (by positivity) hδ
    rw [hts]
    calc C * t ^ 2 * Real.log (Real.exp 1 * Λ / t) ≤ C * t ^ 2 * ((Real.exp 1 * Λ / t) ^ δ / δ) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Cν * t ^ γ := by
          rw [Real.div_rpow (by positivity) ht0.le, show t ^ γ = t ^ (2 : ℝ) / t ^ δ from Real.rpow_sub ht0 2 δ,
            Real.rpow_two]
          simp only [Cν]; ring

/-- **Theorem 3.5.** With quadratic stiffness and a current spectrum `≤ C_v |k|²` there is no spontaneous order in one
and two dimensions. The number of layers may vary as long as it is bounded. -/
theorem no_go {d : ℕ} (hd : d = 1 ∨ d = 2) {X : ∀ i, ℝ → Model p d (Site d (Ls i) (Ms i)) (W i)}
    (hX : LatticeFamily D Ls Ms W X) (Mbar : ℕ) (hM : ∀ i, Ms i ≤ Mbar) {CF Cv Λ : ℝ} (hΛ : 0 < Λ) (hΛ' : Λ ≤ Real.pi)
    (hyp : ∀ i h, 0 < h → ∀ (a : Fin (p + 1)) (z : Fin d → ZMod (Ls i)),
      0 < sq (kBZ (Ls i) z) → sq (kBZ (Ls i) z) ≤ Λ ^ 2 →
        (X i h).K a (kBZ (Ls i) z) ≤ CF * sq (kBZ (Ls i) z) ∧
        (X i h).Sv a (kBZ (Ls i) z) ≤ Cv * sq (kBZ (Ls i) z)) :
    limsup (fun h => limsup (fun i => |(X i h).mag|) atTop) (𝓝[>] (0 : ℝ)) = 0 := by
  have hd0 : 0 < d := by omega
  have hD : 0 < D := by rw [← hX.noise 0 1 one_pos]; exact (hX.admissible 0 1 one_pos).D_pos
  have hMb : (0 : ℝ) < Mbar := by exact_mod_cast (hX.layers 0).trans_le (hM 0)
  set C := max Cv 0 / D ^ 2 + 2 * max CF 0 / D with hC
  have hC0 : 0 ≤ C := by positivity
  set Rh : ℝ → ℝ := fun h => 1 / (2 * Real.pi) ^ d * ∫ k in {k : Fin d → ℝ | sq k ≤ Λ ^ 2}, 1 / (C * sq k + 2 * h / D)
    with hRh
  have hRt : Tendsto Rh (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun h : ℝ => 2 * h / D) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun h : ℝ => 2 * h / D) (𝓝 0) (𝓝 (2 * 0 / D)) := Continuous.tendsto (by fun_prop) 0
        rw [mul_zero, zero_div] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h hh
        have : (0 : ℝ) < h := hh
        exact div_pos (by linarith) hD
    exact ((tendsto_infrared hd hC0 hΛ).comp h1).const_mul_atTop (by positivity)
  have hb : ∀ᶠ h in 𝓝[>] (0 : ℝ), limsup (fun i => |(X i h).mag|) atTop ≤ √(2 * Mbar / Rh h) := by
    filter_upwards [self_mem_nhdsWithin, hRt.eventually_gt_atTop 0] with h hh hRpos
    have hh0 : (0 : ℝ) < h := hh
    have hR := tendsto_riemann_lattice hd0 Ls hX.side hΛ hΛ' (fun k => 1 / (C * sq k + 2 * h / D)) (by
      refine continuous_const.div (by have := continuous_sq (d := d); fun_prop) fun k => ?_
      have := sq_nonneg' k
      positivity)
    have hev := hR.eventually_const_lt (show Rh h / 2 < Rh h by linarith)
    refine limsup_le_of_le ⟨0, ?_⟩ ?_
    · intro a ha
      obtain ⟨i, hi⟩ := (eventually_map.1 ha).exists
      exact (abs_nonneg _).trans hi
    · filter_upwards [hev] with i hi
      have hA := hX.admissible i h hh0
      have h1 := no_go_finite hA (hX.lattice i h hh0) (hX.layers i) (by rw [hX.field i h hh0]; exact hh0)
        (CF := max CF 0) (Cv := max Cv 0) (Λ := Λ) (le_max_right _ _) (le_max_right _ _) (fun a z h0 h1 =>
          ⟨((hyp i h hh0 a z h0 h1).1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le),
            ((hyp i h hh0 a z h0 h1).2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le)⟩)
      rw [hX.noise i h hh0, hX.field i h hh0] at h1
      have h2 : (Ms i : ℝ) ≤ Mbar := by exact_mod_cast hM i
      refine Real.abs_le_sqrt ?_
      rw [le_div_iff₀ hRpos]
      have h3 : (X i h).mag ^ 2 * (Rh h / 2) ≤ Mbar :=
        (mul_le_mul_of_nonneg_left hi.le (sq_nonneg _)).trans (h1.trans h2)
      linarith
  have h0 : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ limsup (fun i => |(X i h).mag|) atTop := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    refine le_limsup_of_frequently_le (Frequently.of_forall fun i => abs_nonneg _) ⟨1, ?_⟩
    exact eventually_map.2 (Eventually.of_forall fun i => Model.abs_mag_le (hX.admissible i h hh))
  have hsq : Tendsto (fun h => √(2 * Mbar / Rh h)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun h => 2 * Mbar / Rh h) (𝓝[>] 0) (𝓝 0) := hRt.const_div_atTop _
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h2
    exact h2
  exact (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq h0 hb).limsup_eq

/-- **Theorem 3.5, conserved currents.** If every projected velocity is a discrete divergence of bond currents over a
finite set of bond vectors `r b`, which may also change the layer by a permutation `τ b`, and the spectrum
of each bond current is at most `Cb`, then `S_{v,α}(k) ≤ (#bonds) (∑_b |r_b|²) C_b |k|²`. -/
theorem bond_current {d L M : ℕ} [NeZero L] {W : Type} [MeasurableSpace W] {X : Model p d (Site d L M) W}
    (hX : X.Admissible) (hL : X.IsLattice) {B : Type} [Fintype B] (r : B → Fin d → ℤ) (τ : B → Equiv.Perm (Fin M))
    (a : Fin (p + 1))
    (Jb : B → Site d L M → Conf p (Site d L M) × W → ℝ) (hJ : ∀ b j, MemLp (Jb b j) 2 X.law)
    (hdiv : ∀ j, ∀ᵐ q ∂X.law, X.vel a j q = ∑ b, (Jb b j q - Jb b (fun c => j.1 c - (r b c : ZMod L), τ b j.2) q))
    {Cb : ℝ} (hCb : ∀ b k, IsMode X.Len k → X.ex (fun q => ‖X.four (Jb b) k q‖ ^ 2) ≤ Cb) (k : Fin d → ℝ)
    (hk : IsMode X.Len k) :
    X.Sv a k ≤ Fintype.card B * (∑ b, ∑ c, (r b c : ℝ) ^ 2) * Cb * sq k := by
  obtain ⟨z, hz⟩ := hk
  have hLen := hL.1
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hkz : k = mode (L : ℝ) z := by ext c; rw [hz c, hLen]; rfl
  -- a Fourier sum of a shifted current
  have hshift : ∀ b q, X.four (fun j q => Jb b (fun c => j.1 c - (r b c : ZMod L), τ b j.2) q) k q =
      Complex.exp (Complex.I * (∑ c, k c * (r b c : ℝ) : ℝ)) * X.four (Jb b) k q := by
    intro b q
    let e : Site d L M ≃ Site d L M := (Equiv.subRight fun c => (r b c : ZMod L)).prodCongr (τ b)
    rw [Model.four, Model.four, mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    conv_rhs => rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ∀ x : Fin d → ZMod L, Complex.exp (Complex.I * (∑ c, k c * ((x c).val : ℝ) : ℝ)) =
        chr (fun c => (z c : ZMod L)) x := fun x => by rw [hkz]; exact exp_mode z x
    have h2 : Complex.exp (Complex.I * (∑ c, k c * (r b c : ℝ) : ℝ)) =
        chr (fun c => (z c : ZMod L)) fun c => (r b c : ZMod L) := by rw [hkz]; exact exp_mode_int z (r b)
    simp only [hL.2]
    rw [h1, h1, h2, ← mul_assoc, chr_mul]
    congr 2
    ext c
    change j.1 c = (r b c : ZMod L) + (j.1 c - (r b c : ZMod L))
    ring
  have hV : (fun q => X.V a k q) =ᵐ[X.law] fun q =>
      ∑ b, (1 - Complex.exp (Complex.I * (∑ c, k c * (r b c : ℝ) : ℝ))) * X.four (Jb b) k q := by
    filter_upwards [ae_all_iff.2 hdiv] with q hq
    have h1 : X.V a k q = ∑ b, (X.four (Jb b) k q -
        X.four (fun j q => Jb b (fun c => j.1 c - (r b c : ZMod L), τ b j.2) q) k q) := by
      have h2 : ∀ b, X.four (Jb b) k q -
          X.four (fun j q => Jb b (fun c => j.1 c - (r b c : ZMod L), τ b j.2) q) k q = ((√X.N)⁻¹ : ℝ) *
            ∑ j, Complex.exp (Complex.I * (∑ c, k c * X.pos q.2 j c : ℝ)) *
              ((Jb b j q - Jb b (fun c => j.1 c - (r b c : ZMod L), τ b j.2) q : ℝ) : ℂ) := by
        intro b
        rw [Model.four, Model.four, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by push_cast; ring
      simp only [h2]
      rw [← Finset.mul_sum, Finset.sum_comm, Model.V, Model.four]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hq j, ← Finset.mul_sum, ← Complex.ofReal_sum]
    rw [h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hshift]; ring
  have hint : ∀ b, Integrable (fun q => ‖X.four (Jb b) k q‖ ^ 2) X.law :=
    fun b => (Model.memLp_four hX (hJ b) k).norm.integrable_sq
  have hpt : ∀ᵐ q ∂X.law, ‖X.V a k q‖ ^ 2 ≤
      ∑ b, Fintype.card B * (sq k * (∑ c, (r b c : ℝ) ^ 2)) * ‖X.four (Jb b) k q‖ ^ 2 := by
    filter_upwards [hV] with q hq
    rw [hq]
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset B))
      (f := fun b => ‖(1 - Complex.exp (Complex.I * (∑ c, k c * (r b c : ℝ) : ℝ))) * X.four (Jb b) k q‖)
    rw [Finset.card_univ] at h1
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (h1.trans ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [norm_mul, mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (Nat.cast_nonneg _)
    have h2 : ‖1 - Complex.exp (Complex.I * (∑ c, k c * (r b c : ℝ) : ℝ))‖ ≤ |∑ c, k c * (r b c : ℝ)| := by
      rw [norm_sub_rev, mul_comm]
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := ∑ c, k c * (r b c : ℝ))
      rwa [mul_comm] at this
    calc _ ≤ |∑ c, k c * (r b c : ℝ)| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = (∑ c, k c * (r b c : ℝ)) ^ 2 := sq_abs _
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hi : ∀ b, Integrable (fun q => Fintype.card B * (sq k * (∑ c, (r b c : ℝ) ^ 2)) * ‖X.four (Jb b) k q‖ ^ 2) X.law :=
    fun b => (hint b).const_mul _
  have hk0 : 0 ≤ sq k := sq_nonneg' k
  calc X.Sv a k ≤ ∫ q, ∑ b, Fintype.card B * (sq k * (∑ c, (r b c : ℝ) ^ 2)) * ‖X.four (Jb b) k q‖ ^ 2 ∂X.law := by
        refine integral_mono_ae (Model.memLp_four hX (Model.memLp_vel hX a) k).norm.integrable_sq
          (integrable_finsetSum _ fun b _ => hi b) hpt
    _ = ∑ b, Fintype.card B * (sq k * (∑ c, (r b c : ℝ) ^ 2)) * X.ex fun q => ‖X.four (Jb b) k q‖ ^ 2 := by
        rw [integral_finsetSum _ fun b _ => hi b]
        exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _
    _ ≤ ∑ b, Fintype.card B * (sq k * (∑ c, (r b c : ℝ) ^ 2)) * Cb := by
        refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hCb b k ⟨z, hz⟩) ?_
        have : 0 ≤ ∑ c, (r b c : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        positivity
    _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => by ring

end Lattice

end NoneqMW
