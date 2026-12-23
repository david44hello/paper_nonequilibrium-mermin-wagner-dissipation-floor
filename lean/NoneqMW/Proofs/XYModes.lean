-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Defs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Two coupled XY layers: linearization, dispersion and infrared behaviour

The drift is a finite sum of sines of differences of angles, so its derivative at the aligned state replaces every
sine by its argument. In Fourier space a shift by a lattice vector `ê_c` multiplies by `e^{-i k_c}`.
-/

@[expose] public section

open MeasureTheory Filter Topology Matrix

noncomputable section

namespace NoneqMW

/-! ## The linearized drift -/

section Linear

variable {d L : ℕ}

/-- The drift with every sine replaced by its argument. -/
def nrxyLin (J γ α : ℝ) (u : (Fin d → ZMod L) × Fin 2 → ℝ) (j : (Fin d → ZMod L) × Fin 2) : ℝ :=
  -J * ∑ c, ((u j - u (j.1 + Pi.single c 1, j.2)) + (u j - u (j.1 - Pi.single c 1, j.2)))
    - (γ + if j.2 = 0 then α else -α) * (u j - u (j.1, 1 - j.2))

theorem hasDerivAt_sin_line (a b : ℝ) : HasDerivAt (fun t : ℝ => Real.sin (t * a - t * b)) (a - b) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t * a - t * b) (a - b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).fun_sub ((hasDerivAt_id (0 : ℝ)).mul_const b)
  simpa using h1.sin

variable [NeZero L]

theorem differentiable_nrxyDrift (J γ α : ℝ) : Differentiable ℝ (nrxyDrift (d := d) (L := L) J γ α) := by
  rw [differentiable_pi]
  intro j
  unfold nrxyDrift
  fun_prop

theorem fderiv_nrxyDrift (J γ α : ℝ) (u : (Fin d → ZMod L) × Fin 2 → ℝ) :
    fderiv ℝ (nrxyDrift (d := d) (L := L) J γ α) 0 u = nrxyLin J γ α u := by
  have h1 : HasLineDerivAt ℝ (nrxyDrift (d := d) (L := L) J γ α)
      (fderiv ℝ (nrxyDrift (d := d) (L := L) J γ α) 0 u) 0 u :=
    (differentiable_nrxyDrift J γ α 0).hasFDerivAt.hasLineDerivAt u
  have h2 : HasLineDerivAt ℝ (nrxyDrift (d := d) (L := L) J γ α) (nrxyLin J γ α u) 0 u := by
    unfold HasLineDerivAt
    rw [hasDerivAt_pi]
    intro j
    unfold nrxyDrift nrxyLin
    simp only [zero_add, Pi.smul_apply, smul_eq_mul]
    refine HasDerivAt.sub (HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun c _ => ?_)) (HasDerivAt.const_mul _ ?_)
    · exact (hasDerivAt_sin_line _ _).add (hasDerivAt_sin_line _ _)
    · exact hasDerivAt_sin_line _ _
  exact h1.unique h2

/-! ## Fourier modes -/

/-- The plane wave with wavevector `2 π z / L`, as a character of the torus. -/
def wave (z : Fin d → ℤ) (x : Fin d → ZMod L) : ℂ := ∏ c, ZMod.stdAddChar ((z c : ZMod L) * x c)

theorem wave_eq (z : Fin d → ℤ) (x : Fin d → ZMod L) :
    Complex.exp (Complex.I * (∑ c, 2 * Real.pi * z c / L * ((x c).val : ℝ) : ℝ)) = wave z x := by
  unfold wave
  push_cast
  rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun c _ => ?_
  have h : ((z c : ZMod L) * x c) = ((z c * ((x c).val : ℤ) : ℤ) : ZMod L) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

theorem wave_add (z : Fin d → ℤ) (x y : Fin d → ZMod L) : wave z (x + y) = wave z x * wave z y := by
  unfold wave
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [Pi.add_apply, mul_add, AddChar.map_add_eq_mul]

theorem wave_single (z : Fin d → ℤ) (c : Fin d) :
    wave (L := L) z (Pi.single c 1) = Complex.exp (Complex.I * (2 * Real.pi * z c / L : ℝ)) := by
  unfold wave
  rw [Finset.prod_eq_single c]
  · rw [Pi.single_eq_same, mul_one, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, mul_zero, AddChar.map_zero_eq_one]
  · simp

theorem wave_neg_single (z : Fin d → ℤ) (c : Fin d) :
    wave (L := L) z (-Pi.single c 1) = Complex.exp (-(Complex.I * (2 * Real.pi * z c / L : ℝ))) := by
  have h0 : wave (L := L) z 0 = 1 := by simp [wave]
  have h := wave_add (L := L) z (-Pi.single c 1) (Pi.single c 1)
  rw [neg_add_cancel, h0, wave_single] at h
  rw [Complex.exp_neg]
  exact eq_inv_of_mul_eq_one_left h.symm

/-- The Fourier sum of one layer. -/
def lay (z : Fin d → ℤ) (u : (Fin d → ZMod L) × Fin 2 → ℝ) (l : Fin 2) : ℂ :=
  ∑ x : Fin d → ZMod L, wave z x * (u (x, l) : ℂ)

theorem lay_shift (z : Fin d → ℤ) (u : (Fin d → ZMod L) × Fin 2 → ℝ) (l : Fin 2) (y : Fin d → ZMod L) :
    ∑ x : Fin d → ZMod L, wave z x * (u (x + y, l) : ℂ) = wave z (-y) * lay z u l := by
  unfold lay
  rw [← Equiv.sum_comp (Equiv.addRight (-y)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.coe_addRight, neg_add_cancel_right, wave_add]
  ring

theorem layerMode_eq (z : Fin d → ℤ) (u : (Fin d → ZMod L) × Fin 2 → ℝ) (i : Fin 2) :
    layerMode u (fun c => 2 * Real.pi * z c / L) i =
      ((√((L : ℝ) ^ d))⁻¹ : ℝ) * ((lay z u 0 + if i = 0 then lay z u 1 else -lay z u 1) / (√2 : ℝ)) := by
  unfold layerMode lay
  simp only [wave_eq]
  congr 1
  split_ifs
  · rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast
    ring
  · rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast
    ring

theorem lamXY_eq_sum_wave (J : ℝ) (z : Fin d → ℤ) :
    ((lamXY J (fun c => 2 * Real.pi * z c / L) : ℝ) : ℂ) =
      J * ∑ c, (2 - wave (L := L) z (-Pi.single c 1) - wave (L := L) z (Pi.single c 1)) := by
  unfold lamXY
  push_cast
  rw [mul_comm 2 (J : ℂ), mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [wave_single, wave_neg_single, mul_sub, Complex.two_cos]
  push_cast
  rw [show -(2 * (Real.pi : ℂ) * z c / L) * Complex.I = -(Complex.I * (2 * Real.pi * z c / L)) by ring,
    show 2 * (Real.pi : ℂ) * z c / L * Complex.I = Complex.I * (2 * Real.pi * z c / L) by ring]
  ring

/-- The linearized drift of one layer in Fourier space. -/
theorem lay_nrxyLin (J γ α : ℝ) (z : Fin d → ℤ) (u : (Fin d → ZMod L) × Fin 2 → ℝ) (l : Fin 2) :
    lay z (nrxyLin J γ α u) l = -(lamXY J (fun c => 2 * Real.pi * z c / L) : ℝ) * lay z u l -
      ((γ + if l = 0 then α else -α : ℝ) : ℂ) * (lay z u l - lay z u (1 - l)) := by
  have hterm : ∀ x : Fin d → ZMod L, wave z x * (nrxyLin J γ α u (x, l) : ℂ) =
      -(J : ℂ) * ∑ c, (2 * (wave z x * (u (x, l) : ℂ)) - wave z x * (u (x + Pi.single c 1, l) : ℂ) -
        wave z x * (u (x + -Pi.single c 1, l) : ℂ)) -
      ((γ + if l = 0 then α else -α : ℝ) : ℂ) *
        (wave z x * (u (x, l) : ℂ) - wave z x * (u (x, 1 - l) : ℂ)) := by
    intro x
    have hs : ∑ c, (2 * (wave z x * (u (x, l) : ℂ)) - wave z x * (u (x + Pi.single c 1, l) : ℂ) -
        wave z x * (u (x + -Pi.single c 1, l) : ℂ)) = wave z x * ∑ c, (((u (x, l) - u (x + Pi.single c 1, l)) +
          (u (x, l) - u (x + -Pi.single c 1, l)) : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      push_cast
      ring
    rw [hs]
    unfold nrxyLin
    simp only [sub_eq_add_neg x]
    push_cast
    ring
  have hsum : ∑ x : Fin d → ZMod L, ∑ c, (2 * (wave z x * (u (x, l) : ℂ)) -
      wave z x * (u (x + Pi.single c 1, l) : ℂ) - wave z x * (u (x + -Pi.single c 1, l) : ℂ)) =
      (∑ c, (2 - wave (L := L) z (-Pi.single c 1) - wave (L := L) z (Pi.single c 1))) * lay z u l := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, lay_shift, lay_shift, neg_neg, ← Finset.mul_sum]
    unfold lay
    ring
  have hdiff : ∑ x : Fin d → ZMod L, (wave z x * (u (x, l) : ℂ) - wave z x * (u (x, 1 - l) : ℂ)) =
      lay z u l - lay z u (1 - l) := Finset.sum_sub_distrib _ _
  have hlay : lay z (nrxyLin J γ α u) l = ∑ x : Fin d → ZMod L, wave z x * (nrxyLin J γ α u (x, l) : ℂ) := rfl
  rw [hlay, Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hsum, hdiff, lamXY_eq_sum_wave]
  ring

theorem layerMode_nrxyLin (J γ α : ℝ) (u : (Fin d → ZMod L) × Fin 2 → ℝ) (z : Fin d → ℤ) (i : Fin 2) :
    layerMode (nrxyLin J γ α u) (fun c => 2 * Real.pi * z c / L) i =
      -∑ j, ((nrxyB (lamXY J fun c => 2 * Real.pi * z c / L) γ α i j : ℝ) : ℂ) *
        layerMode u (fun c => 2 * Real.pi * z c / L) j := by
  simp only [layerMode_eq, lay_nrxyLin, Fin.sum_univ_two, nrxyB]
  fin_cases i
  · simp
    ring
  · simp
    ring

end Linear

/-! ## The dispersion -/

theorem lamXY_pos' {d : ℕ} {J : ℝ} (hJ : 0 < J) {k : Fin d → ℝ} (hk : k ≠ 0)
    (hB : ∀ c, k c ∈ Set.Ioc (-Real.pi) Real.pi) : 0 < lamXY J k := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hk
  unfold lamXY
  refine mul_pos (by positivity) (Finset.sum_pos' (fun c _ => by linarith [Real.cos_le_one (k c)])
    ⟨c, Finset.mem_univ c, ?_⟩)
  have h1 : Real.cos (k c) ≠ 1 := by
    intro h
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [(hB c).1, Real.pi_pos])
      (by linarith [(hB c).2, Real.pi_pos])).1 h
    exact hc this
  have h2 := lt_of_le_of_ne (Real.cos_le_one (k c)) h1
  linarith

/-- The dispersion is `J |k|²` up to `J |k|⁴`. -/
theorem lamXY_sub_le {d : ℕ} {J : ℝ} (hJ : 0 < J) (k : Fin d → ℝ) (hk : ∑ c, k c ^ 2 ≤ 1) :
    |lamXY J k - J * ∑ c, k c ^ 2| ≤ J * (∑ c, k c ^ 2) ^ 2 := by
  have hle : ∀ c, k c ^ 2 ≤ ∑ c, k c ^ 2 := fun c =>
    Finset.single_le_sum (f := fun c => k c ^ 2) (fun c _ => sq_nonneg _) (Finset.mem_univ c)
  have hterm : ∀ c, |2 * (1 - Real.cos (k c)) - k c ^ 2| ≤ k c ^ 2 * ∑ c, k c ^ 2 := by
    intro c
    have h1 : |k c| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      exact (hle c).trans hk
    have h2 := Real.cos_bound h1
    have h4 : |k c| ^ 4 = k c ^ 2 * k c ^ 2 := by
      rw [show |k c| ^ 4 = (|k c| ^ 2) ^ 2 by ring, sq_abs]
      ring
    have h5 : 2 * (1 - Real.cos (k c)) - k c ^ 2 = -2 * (Real.cos (k c) - (1 - k c ^ 2 / 2)) := by ring
    rw [h5, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    rw [h4] at h2
    have h6 : k c ^ 2 * k c ^ 2 ≤ k c ^ 2 * ∑ c, k c ^ 2 := mul_le_mul_of_nonneg_left (hle c) (sq_nonneg _)
    have h7 : 0 ≤ k c ^ 2 * k c ^ 2 := by positivity
    linarith
  have he : lamXY J k - J * ∑ c, k c ^ 2 = J * ∑ c, (2 * (1 - Real.cos (k c)) - k c ^ 2) := by
    have h2 : ∑ c, 2 * (1 - Real.cos (k c)) = 2 * ∑ c, (1 - Real.cos (k c)) := (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_sub_distrib, h2]
    unfold lamXY
    ring
  rw [he, abs_mul, abs_of_pos hJ]
  refine mul_le_mul_of_nonneg_left ?_ hJ.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ => hterm c).trans ?_)
  rw [← Finset.sum_mul, pow_two]

theorem tendsto_sq_zero (d : ℕ) : Tendsto (fun k : Fin d → ℝ => ∑ c, k c ^ 2) (𝓝 0) (𝓝 0) :=
  Continuous.tendsto' (by fun_prop) _ _ (by simp)

theorem lamXY_isEquivalent {d : ℕ} {J : ℝ} (hJ : 0 < J) :
    Asymptotics.IsEquivalent (𝓝 (0 : Fin d → ℝ)) (lamXY J) (fun k => J * ∑ c, k c ^ 2) := by
  unfold Asymptotics.IsEquivalent
  refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
  have h1 : ∀ᶠ k : Fin d → ℝ in 𝓝 0, ∑ c, k c ^ 2 < 1 := (tendsto_sq_zero d).eventually_lt_const one_pos
  have h2 : ∀ᶠ k : Fin d → ℝ in 𝓝 0, ∑ c, k c ^ 2 < ε := (tendsto_sq_zero d).eventually_lt_const hε
  filter_upwards [h1, h2] with k hk1 hk2
  have h0 : 0 ≤ ∑ c, k c ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  refine (lamXY_sub_le hJ k hk1.le).trans ?_
  rw [abs_of_nonneg (by positivity)]
  calc J * (∑ c, k c ^ 2) ^ 2 = (∑ c, k c ^ 2) * (J * ∑ c, k c ^ 2) := by ring
    _ ≤ ε * (J * ∑ c, k c ^ 2) := mul_le_mul_of_nonneg_right hk2.le (by positivity)

theorem lamXY_tendsto_zero {d : ℕ} (J : ℝ) : Tendsto (lamXY (d := d) J) (𝓝 0) (𝓝 0) := by
  unfold lamXY
  exact Continuous.tendsto' (by fun_prop) _ _ (by simp)

theorem nrxy_infrared' {d : ℕ} {J γ α D : ℝ} (hJ : 0 < J) (hγ : 0 < γ) :
    Asymptotics.IsEquivalent (𝓝[≠] (0 : Fin d → ℝ))
      (fun k => D / lamXY J k * (1 + 2 * α ^ 2 / ((lamXY J k + γ) * (lamXY J k + 2 * γ))))
      (fun k => D * (1 + α ^ 2 / γ ^ 2) / (J * ∑ c, k c ^ 2)) := by
  have h1 : Asymptotics.IsEquivalent (𝓝[≠] (0 : Fin d → ℝ)) (fun k => D / lamXY J k)
      (fun k => D / (J * ∑ c, k c ^ 2)) :=
    (Asymptotics.IsEquivalent.refl (u := fun _ : Fin d → ℝ => D)).div
      ((lamXY_isEquivalent hJ).mono nhdsWithin_le_nhds)
  have hpos : 0 < 1 + α ^ 2 / γ ^ 2 := by positivity
  have hl : Tendsto (lamXY (d := d) J) (𝓝[≠] 0) (𝓝 0) := (lamXY_tendsto_zero J).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun k : Fin d → ℝ => 1 + 2 * α ^ 2 / ((lamXY J k + γ) * (lamXY J k + 2 * γ))) (𝓝[≠] 0)
      (𝓝 (1 + α ^ 2 / γ ^ 2)) := by
    have h3 := (tendsto_const_nhds (x := 2 * α ^ 2)).div ((hl.add_const γ).mul (hl.add_const (2 * γ)))
      (by simp [hγ.ne'])
    have h4 := h3.const_add 1
    convert h4 using 2
    field_simp
    ring
  have h3 := h1.mul ((Asymptotics.isEquivalent_const_iff_tendsto hpos.ne').2 h2)
  refine h3.congr_right (Eventually.of_forall fun k => ?_)
  simp only [Pi.mul_apply, Function.const_apply]
  ring

end NoneqMW
