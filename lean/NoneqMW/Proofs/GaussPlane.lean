-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The Gaussian density in the plane

Moments of `gaussDens Q` up to order two, its derivatives, and the stationary Fokker-Planck equation of a linear
system as an equation for `Q`.

A positive definite `Q` is `A Aᵀ` with `A` lower triangular. The substitution `x = A y` turns `gaussDens Q` into the
product of two standard one-dimensional Gaussian densities, so all moments reduce to one-dimensional ones.
-/

@[expose] public section

open MeasureTheory Matrix ProbabilityTheory

noncomputable section

namespace NoneqMW

/-! ## Positive definite matrices of size two -/

theorem posDef_two_iff (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    Q.PosDef ↔ Q 1 0 = Q 0 1 ∧ 0 < Q 0 0 ∧ 0 < Q 0 0 * Q 1 1 - Q 0 1 ^ 2 := by
  constructor
  · intro hQ
    have hs : Q 1 0 = Q 0 1 := by simpa using hQ.isHermitian.apply 0 1
    have hd := hQ.det_pos
    rw [Matrix.det_fin_two, hs] at hd
    exact ⟨hs, hQ.diag_pos, by nlinarith⟩
  · rintro ⟨hs, hx, hd⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hs]
    · intro y hy
      have hq : star y ⬝ᵥ Q *ᵥ y = Q 0 0 * y 0 ^ 2 + 2 * Q 0 1 * y 0 * y 1 + Q 1 1 * y 1 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hs]
        ring
      rw [hq]
      have hmul : Q 0 0 * (Q 0 0 * y 0 ^ 2 + 2 * Q 0 1 * y 0 * y 1 + Q 1 1 * y 1 ^ 2) =
          (Q 0 0 * y 0 + Q 0 1 * y 1) ^ 2 + (Q 0 0 * Q 1 1 - Q 0 1 ^ 2) * y 1 ^ 2 := by ring
      have hpos : 0 < (Q 0 0 * y 0 + Q 0 1 * y 1) ^ 2 + (Q 0 0 * Q 1 1 - Q 0 1 ^ 2) * y 1 ^ 2 := by
        by_cases h1 : y 1 = 0
        · have h0 : y 0 ≠ 0 := by
            intro h0
            apply hy
            ext i
            fin_cases i <;> simp [h0, h1]
          rw [h1]
          have : 0 < (Q 0 0 * y 0) ^ 2 := by positivity
          simpa using this
        · have : 0 < (Q 0 0 * Q 1 1 - Q 0 1 ^ 2) * y 1 ^ 2 := by positivity
          have := sq_nonneg (Q 0 0 * y 0 + Q 0 1 * y 1)
          linarith
      rw [← hmul] at hpos
      exact (mul_pos_iff_of_pos_left hx).1 hpos

theorem exists_factor {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.det ≠ 0 ∧ Q = A * Aᵀ := by
  obtain ⟨hs, hx, hd⟩ := (posDef_two_iff Q).1 hQ
  have hdx : 0 < (Q 0 0 * Q 1 1 - Q 0 1 ^ 2) / Q 0 0 := div_pos hd hx
  refine ⟨!![√(Q 0 0), 0; Q 0 1 / √(Q 0 0), √((Q 0 0 * Q 1 1 - Q 0 1 ^ 2) / Q 0 0)], ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    have h1 := Real.sqrt_pos.2 hx
    have h2 := Real.sqrt_pos.2 hdx
    have := mul_pos h1 h2
    simpa using this.ne'
  · have h1 := (Real.sqrt_pos.2 hx).ne'
    have h2 := Real.mul_self_sqrt hx.le
    have h3 := Real.mul_self_sqrt hdx.le
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
    · simp [h2]
    · simp [mul_div_cancel₀, h1]
    · simp [h1, hs]
    · simp only [Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, h3]
      rw [div_mul_div_comm, h2]
      field_simp
      ring

/-! ## The standard Gaussian density -/

/-- The standard Gaussian density on the line. -/
def stdg (t : ℝ) : ℝ := gaussianPDFReal 0 1 t

theorem stdg_eq (t : ℝ) : stdg t = (√(2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
  simp [stdg, gaussianPDFReal]

theorem integrable_pow_stdg (n : ℕ) : Integrable fun t => t ^ n * stdg t := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := n)
    (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith)).const_mul (√(2 * Real.pi))⁻¹
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [stdg_eq, Real.rpow_natCast]
  rw [show -(1 / 2) * t ^ 2 = -t ^ 2 / 2 by ring]
  ring

theorem integral_stdg : ∫ t, stdg t = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero

theorem integral_id_stdg : ∫ t, t * stdg t = 0 := by
  have h := integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) (f := fun t : ℝ => t) one_ne_zero
  rw [integral_id_gaussianReal] at h
  rw [h]
  simp [stdg, mul_comm]

theorem integral_sq_stdg : ∫ t, t ^ 2 * stdg t = 1 := by
  have h := integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) (f := fun t : ℝ => t ^ 2) one_ne_zero
  have hv : Var[fun x : ℝ => x; gaussianReal 0 1] = ((1 : NNReal) : ℝ) := variance_fun_id_gaussianReal
  rw [variance_of_integral_eq_zero (by fun_prop) (by simp)] at hv
  rw [h] at hv
  simpa [stdg, mul_comm] using hv

/-- Moments of the standard Gaussian density in the plane. -/
theorem integrable_mono (a b : ℕ) :
    Integrable fun y : Fin 2 → ℝ => (y 0 ^ a * stdg (y 0)) * (y 1 ^ b * stdg (y 1)) := by
  have h := Integrable.fintype_prod_dep (𝕜 := ℝ) (ι := Fin 2) (E := fun _ => ℝ) (μ := fun _ => volume)
    (f := ![fun t => t ^ a * stdg t, fun t => t ^ b * stdg t])
    (by intro i; fin_cases i
        · exact integrable_pow_stdg a
        · exact integrable_pow_stdg b)
  rw [← volume_pi] at h
  simpa [Fin.prod_univ_two] using h

theorem integral_mono (a b : ℕ) :
    ∫ y : Fin 2 → ℝ, (y 0 ^ a * stdg (y 0)) * (y 1 ^ b * stdg (y 1)) =
      (∫ t, t ^ a * stdg t) * ∫ t, t ^ b * stdg t := by
  have h := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (ι := Fin 2) (E := fun _ => ℝ)
    ![fun t => t ^ a * stdg t, fun t => t ^ b * stdg t]
  simpa [Fin.prod_univ_two] using h

theorem integral_add_three {f g h : (Fin 2 → ℝ) → ℝ} (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) :
    ∫ x, (f x + g x + h x) = (∫ x, f x) + (∫ x, g x) + ∫ x, h x := by
  rw [integral_add (f := fun x => f x + g x) (hf.add hg) hh, integral_add hf hg]

/-! ## Linear substitution -/

theorem gaussDens_comp (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0) (y : Fin 2 → ℝ) :
    |A.det| * gaussDens (A * Aᵀ) (A *ᵥ y) = stdg (y 0) * stdg (y 1) := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hut : IsUnit Aᵀ.det := by rwa [Matrix.det_transpose]
  have hq : A *ᵥ y ⬝ᵥ (A * Aᵀ)⁻¹ *ᵥ (A *ᵥ y) = y 0 ^ 2 + y 1 ^ 2 := by
    rw [Matrix.mul_inv_rev, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one,
      Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, Matrix.mul_nonsing_inv _ hut, Matrix.vecMul_one]
    simp [dotProduct, Fin.sum_univ_two, pow_two]
  have hdet : √(A * Aᵀ).det = |A.det| := by
    rw [Matrix.det_mul, Matrix.det_transpose, Real.sqrt_mul_self_eq_abs]
  have habs : |A.det| ≠ 0 := abs_ne_zero.2 hA
  have hpi : √(2 * Real.pi) * √(2 * Real.pi) = 2 * Real.pi := Real.mul_self_sqrt (by positivity)
  rw [gaussDens, hq, hdet, stdg_eq, stdg_eq]
  rw [show (√(2 * Real.pi))⁻¹ * Real.exp (-y 0 ^ 2 / 2) * ((√(2 * Real.pi))⁻¹ * Real.exp (-y 1 ^ 2 / 2)) =
    (√(2 * Real.pi) * √(2 * Real.pi))⁻¹ * (Real.exp (-y 0 ^ 2 / 2) * Real.exp (-y 1 ^ 2 / 2)) by
      rw [mul_inv]; ring, hpi, ← Real.exp_add]
  rw [show -(y 0 ^ 2 + y 1 ^ 2) / 2 = -y 0 ^ 2 / 2 + -y 1 ^ 2 / 2 by ring]
  field_simp

theorem subst_aux (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0) (f : (Fin 2 → ℝ) → ℝ) :
    (Integrable (fun x => f x * gaussDens (A * Aᵀ) x) ↔
      Integrable fun y : Fin 2 → ℝ => f (A *ᵥ y) * (stdg (y 0) * stdg (y 1))) ∧
    ∫ x, f x * gaussDens (A * Aᵀ) x = ∫ y : Fin 2 → ℝ, f (A *ᵥ y) * (stdg (y 0) * stdg (y 1)) := by
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 hA)
  have hinj : Function.Injective A.mulVec := Matrix.mulVec_injective_iff_isUnit.2 hu
  have hsurj : Function.Surjective A.mulVec := Matrix.mulVec_surjective_iff_isUnit.2 hu
  let Lm : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := (Matrix.toLin' A).toContinuousLinearMap
  have hLm : ∀ y, Lm y = A *ᵥ y := fun y => by simp [Lm]
  have hdet : Lm.det = A.det := by
    simp [Lm, ContinuousLinearMap.det]
  have hder : ∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)), HasFDerivWithinAt A.mulVec Lm Set.univ x := by
    intro x _
    have := (Lm.hasFDerivAt (x := x)).hasFDerivWithinAt (s := Set.univ)
    exact this
  have himg : A.mulVec '' Set.univ = Set.univ := by rw [Set.image_univ, hsurj.range_eq]
  have hfun : ∀ y : Fin 2 → ℝ, |Lm.det| • (f (A *ᵥ y) * gaussDens (A * Aᵀ) (A *ᵥ y)) =
      f (A *ᵥ y) * (stdg (y 0) * stdg (y 1)) := by
    intro y
    rw [← gaussDens_comp A hA y, hdet, smul_eq_mul]
    ring
  have h1 := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume MeasurableSet.univ hder hinj.injOn
    (fun x => f x * gaussDens (A * Aᵀ) x)
  have h2 := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ hder hinj.injOn
    (fun x => f x * gaussDens (A * Aᵀ) x)
  rw [himg] at h1 h2
  simp only [hfun, integrableOn_univ, Measure.restrict_univ] at h1 h2
  exact ⟨h1, h2⟩

/-! ## Moments of the Gaussian density -/

theorem gauss_moment_zero {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef) :
    Integrable (gaussDens Q) ∧ ∫ x, gaussDens Q x = 1 := by
  obtain ⟨A, hA, rfl⟩ := exists_factor hQ
  obtain ⟨h1, h2⟩ := subst_aux A hA fun _ => 1
  have i00 := integrable_mono 0 0
  have m00 := integral_mono 0 0
  simp only [pow_zero, one_mul, integral_stdg] at i00 m00 h1 h2
  exact ⟨h1.2 i00, h2.trans m00⟩

theorem gauss_moment_one {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef) (i : Fin 2) :
    Integrable (fun x => x i * gaussDens Q x) ∧ ∫ x, x i * gaussDens Q x = 0 := by
  obtain ⟨A, hA, rfl⟩ := exists_factor hQ
  obtain ⟨h1, h2⟩ := subst_aux A hA fun x => x i
  have i10 := (integrable_mono 1 0).const_mul (A i 0)
  have i01 := (integrable_mono 0 1).const_mul (A i 1)
  have m10 := integral_mono 1 0
  have m01 := integral_mono 0 1
  have he : (fun y : Fin 2 → ℝ => (A *ᵥ y) i * (stdg (y 0) * stdg (y 1))) = fun y =>
      A i 0 * ((y 0 ^ 1 * stdg (y 0)) * (y 1 ^ 0 * stdg (y 1))) +
        A i 1 * ((y 0 ^ 0 * stdg (y 0)) * (y 1 ^ 1 * stdg (y 1))) := by
    funext y
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [he] at h1 h2
  refine ⟨h1.2 (i10.add i01), h2.trans ?_⟩
  rw [integral_add i10 i01, integral_const_mul, integral_const_mul, m10, m01]
  simp [integral_id_stdg]

theorem gauss_moment_two {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef) (i j : Fin 2) :
    Integrable (fun x => x i * x j * gaussDens Q x) ∧ ∫ x, x i * x j * gaussDens Q x = Q i j := by
  obtain ⟨A, hA, rfl⟩ := exists_factor hQ
  obtain ⟨h1, h2⟩ := subst_aux A hA fun x => x i * x j
  have i20 := (integrable_mono 2 0).const_mul (A i 0 * A j 0)
  have i11 := (integrable_mono 1 1).const_mul (A i 0 * A j 1 + A i 1 * A j 0)
  have i02 := (integrable_mono 0 2).const_mul (A i 1 * A j 1)
  have m20 := integral_mono 2 0
  have m11 := integral_mono 1 1
  have m02 := integral_mono 0 2
  have he : (fun y : Fin 2 → ℝ => (A *ᵥ y) i * (A *ᵥ y) j * (stdg (y 0) * stdg (y 1))) = fun y =>
      A i 0 * A j 0 * ((y 0 ^ 2 * stdg (y 0)) * (y 1 ^ 0 * stdg (y 1))) +
        (A i 0 * A j 1 + A i 1 * A j 0) * ((y 0 ^ 1 * stdg (y 0)) * (y 1 ^ 1 * stdg (y 1))) +
        A i 1 * A j 1 * ((y 0 ^ 0 * stdg (y 0)) * (y 1 ^ 2 * stdg (y 1))) := by
    funext y
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [he] at h1 h2
  refine ⟨h1.2 ((i20.add i11).add i02), h2.trans ?_⟩
  rw [integral_add_three i20 i11 i02, integral_const_mul, integral_const_mul,
    integral_const_mul, m20, m11, m02]
  simp [integral_id_stdg, integral_stdg, integral_sq_stdg, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## Derivatives of the Gaussian density -/

theorem gaussDens_pos {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef) (x : Fin 2 → ℝ) : 0 < gaussDens Q x := by
  have := Real.sqrt_pos.2 hQ.det_pos
  unfold gaussDens
  positivity

/-- The entries of the inverse of a positive definite matrix of size two. -/
theorem inv_two {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef) :
    Q⁻¹ = !![Q 1 1 / (Q 0 0 * Q 1 1 - Q 0 1 ^ 2), -Q 0 1 / (Q 0 0 * Q 1 1 - Q 0 1 ^ 2);
      -Q 0 1 / (Q 0 0 * Q 1 1 - Q 0 1 ^ 2), Q 0 0 / (Q 0 0 * Q 1 1 - Q 0 1 ^ 2)] := by
  obtain ⟨hs, hx, hd⟩ := (posDef_two_iff Q).1 hQ
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two, Ring.inverse_eq_inv', hs]
  rw [show Q 0 0 * Q 1 1 - Q 0 1 * Q 0 1 = Q 0 0 * Q 1 1 - Q 0 1 ^ 2 by ring]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [div_eq_inv_mul]

theorem hasFDerivAt_gaussDens {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef) (x : Fin 2 → ℝ) :
    HasFDerivAt (gaussDens Q)
      ((-gaussDens Q x * (Q⁻¹ 0 0 * x 0 + Q⁻¹ 0 1 * x 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) 0 +
        (-gaussDens Q x * (Q⁻¹ 1 0 * x 0 + Q⁻¹ 1 1 * x 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (1 : Fin 2)) x := by
  have hsym : Q⁻¹ 1 0 = Q⁻¹ 0 1 := by simp [inv_two hQ]
  have e0 : HasFDerivAt (fun y : Fin 2 → ℝ => y 0) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) 0) x :=
    hasFDerivAt_apply 0 x
  have e1 : HasFDerivAt (fun y : Fin 2 → ℝ => y 1) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) 1) x :=
    hasFDerivAt_apply 1 x
  have hf : gaussDens Q = fun y => (2 * Real.pi * √Q.det)⁻¹ *
      Real.exp (-(1 / 2) * (Q⁻¹ 0 0 * (y 0 * y 0) + 2 * Q⁻¹ 0 1 * (y 0 * y 1) + Q⁻¹ 1 1 * (y 1 * y 1))) := by
    funext y
    unfold gaussDens
    congr 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsym]
    ring
  have h := (((((e0.mul e0).const_mul (Q⁻¹ 0 0)).add ((e0.mul e1).const_mul (2 * Q⁻¹ 0 1))).add
    ((e1.mul e1).const_mul (Q⁻¹ 1 1))).const_mul (-(1 / 2))).exp.const_mul (2 * Real.pi * √Q.det)⁻¹
  rw [hf]
  refine h.congr_fderiv ?_
  ext v
  simp [hsym]
  ring

/-- The coefficient matrix of the linear current velocity. -/
def velMat (B : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 2 → ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) : ℝ :=
  -B i j + T i * Q⁻¹ i j

theorem linCurrent_gauss (B : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 2 → ℝ) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.PosDef) (i : Fin 2) :
    linCurrent B T (gaussDens Q) i = fun x =>
      (velMat B T Q i 0 * x 0 + velMat B T Q i 1 * x 1) * gaussDens Q x := by
  funext x
  unfold linCurrent pd velMat
  rw [(hasFDerivAt_gaussDens hQ x).fderiv]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem pd_linCurrent_gauss (B : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 2 → ℝ) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.PosDef) (i : Fin 2) (x : Fin 2 → ℝ) :
    pd i (linCurrent B T (gaussDens Q) i) x =
      (velMat B T Q i i - (velMat B T Q i 0 * x 0 + velMat B T Q i 1 * x 1) * (Q⁻¹ i 0 * x 0 + Q⁻¹ i 1 * x 1)) *
        gaussDens Q x := by
  have e0 : HasFDerivAt (fun y : Fin 2 → ℝ => y 0) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) 0) x :=
    hasFDerivAt_apply 0 x
  have e1 : HasFDerivAt (fun y : Fin 2 → ℝ => y 1) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) 1) x :=
    hasFDerivAt_apply 1 x
  have h := ((e0.const_mul (velMat B T Q i 0)).add (e1.const_mul (velMat B T Q i 1))).mul
    (hasFDerivAt_gaussDens hQ x)
  rw [linCurrent_gauss B T hQ i]
  unfold pd
  have h' : HasFDerivAt (fun x : Fin 2 → ℝ =>
      (velMat B T Q i 0 * x 0 + velMat B T Q i 1 * x 1) * gaussDens Q x) _ x := h
  rw [h'.fderiv]
  fin_cases i <;> simp <;> ring

theorem linStationary_iff_poly (B : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 2 → ℝ) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.PosDef) : LinStationary B T (gaussDens Q) ↔ ∀ x0 x1 : ℝ,
      velMat B T Q 0 0 + velMat B T Q 1 1 -
        (velMat B T Q 0 0 * x0 + velMat B T Q 0 1 * x1) * (Q⁻¹ 0 0 * x0 + Q⁻¹ 0 1 * x1) -
        (velMat B T Q 1 0 * x0 + velMat B T Q 1 1 * x1) * (Q⁻¹ 1 0 * x0 + Q⁻¹ 1 1 * x1) = 0 := by
  unfold LinStationary
  simp only [Fin.sum_univ_two, pd_linCurrent_gauss B T hQ, ← add_mul]
  constructor
  · intro h x0 x1
    have := (mul_eq_zero.1 (h ![x0, x1])).resolve_right (gaussDens_pos hQ _).ne'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    linarith
  · intro h x
    have := h (x 0) (x 1)
    rw [mul_eq_zero]
    left
    linarith

/-- The entries of the Lyapunov equation. -/
theorem lyapunov_iff_entries (B : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 2 → ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hs : Q 1 0 = Q 0 1) : B * Q + Q * Bᵀ = (2 : ℝ) • Matrix.diagonal T ↔
      B 0 0 * Q 0 0 + B 0 1 * Q 0 1 = T 0 ∧
      B 0 0 * Q 0 1 + B 0 1 * Q 1 1 + B 1 0 * Q 0 0 + B 1 1 * Q 0 1 = 0 ∧
      B 1 0 * Q 0 1 + B 1 1 * Q 1 1 = T 1 := by
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq, hs, ne_eq, one_ne_zero, zero_ne_one,
    not_false_eq_true, Matrix.diagonal_apply_ne, mul_zero]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem linStationary_iff_lyapunov' (B : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 2 → ℝ)
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Q.PosDef) :
    LinStationary B T (gaussDens Q) ↔ B * Q + Q * Bᵀ = (2 : ℝ) • Matrix.diagonal T := by
  obtain ⟨hs, hx, hd⟩ := (posDef_two_iff Q).1 hQ
  rw [linStationary_iff_poly B T hQ, lyapunov_iff_entries B T Q hs]
  have p00 : Q⁻¹ 0 0 = Q 1 1 / (Q 0 0 * Q 1 1 - Q 0 1 ^ 2) := by simp [inv_two hQ]
  have p01 : Q⁻¹ 0 1 = -Q 0 1 / (Q 0 0 * Q 1 1 - Q 0 1 ^ 2) := by simp [inv_two hQ]
  have p10 : Q⁻¹ 1 0 = -Q 0 1 / (Q 0 0 * Q 1 1 - Q 0 1 ^ 2) := by simp [inv_two hQ]
  have p11 : Q⁻¹ 1 1 = Q 0 0 / (Q 0 0 * Q 1 1 - Q 0 1 ^ 2) := by simp [inv_two hQ]
  have hd' := hd.ne'
  -- the entries of `M Q`, where `M` is the coefficient matrix of the current velocity
  have g00 : velMat B T Q 0 0 * Q 0 0 + velMat B T Q 0 1 * Q 0 1 =
      T 0 - (B 0 0 * Q 0 0 + B 0 1 * Q 0 1) := by
    simp only [velMat, p00, p01, div_eq_mul_inv]
    linear_combination T 0 * mul_inv_cancel₀ hd'
  have g01 : velMat B T Q 0 0 * Q 0 1 + velMat B T Q 0 1 * Q 1 1 = -(B 0 0 * Q 0 1 + B 0 1 * Q 1 1) := by
    simp only [velMat, p00, p01]
    field_simp
    ring
  have g10 : velMat B T Q 1 0 * Q 0 0 + velMat B T Q 1 1 * Q 0 1 = -(B 1 0 * Q 0 0 + B 1 1 * Q 0 1) := by
    simp only [velMat, p10, p11]
    field_simp
    ring
  have g11 : velMat B T Q 1 0 * Q 0 1 + velMat B T Q 1 1 * Q 1 1 =
      T 1 - (B 1 0 * Q 0 1 + B 1 1 * Q 1 1) := by
    simp only [velMat, p10, p11, div_eq_mul_inv]
    linear_combination T 1 * mul_inv_cancel₀ hd'
  rw [p00, p01, p10, p11]
  generalize velMat B T Q 0 0 = m00 at *
  generalize velMat B T Q 0 1 = m01 at *
  generalize velMat B T Q 1 0 = m10 at *
  generalize velMat B T Q 1 1 = m11 at *
  generalize Q 0 0 = xx at *
  generalize Q 0 1 = rr at *
  generalize Q 1 1 = nn at *
  constructor
  · intro h
    have h0 := h 0 0
    have h1 := h 1 0
    have h2 := h 0 1
    have h3 := h 1 1
    simp only [mul_zero, mul_one, add_zero, zero_add, sub_zero] at h0 h1 h2 h3
    have E1 : m00 * nn - m10 * rr = 0 := by
      have : (m00 * nn - m10 * rr) / (xx * nn - rr ^ 2) = 0 := by linear_combination h0 - h1
      simpa [hd'] using this
    have E2 : m11 * xx - m01 * rr = 0 := by
      have : (m11 * xx - m01 * rr) / (xx * nn - rr ^ 2) = 0 := by linear_combination h0 - h2
      simpa [hd'] using this
    have E3 : -m00 * rr + m01 * nn + m10 * xx - m11 * rr = 0 := by
      have : (-m00 * rr + m01 * nn + m10 * xx - m11 * rr) / (xx * nn - rr ^ 2) = 0 := by
        linear_combination h1 + h2 - h0 - h3
      simpa [hd'] using this
    refine ⟨?_, ?_, ?_⟩
    · have : (xx * nn - rr ^ 2) * (m00 * xx + m01 * rr) = 0 := by
        linear_combination xx ^ 2 * E1 + xx * rr * E3 + rr ^ 2 * E2
      have := (mul_eq_zero.1 this).resolve_left hd'
      linarith
    · have : (xx * nn - rr ^ 2) * (m00 * rr + m01 * nn + (m10 * xx + m11 * rr)) = 0 := by
        linear_combination 2 * xx * rr * E1 + (xx * nn + rr ^ 2) * E3 + 2 * rr * nn * E2
      have := (mul_eq_zero.1 this).resolve_left hd'
      linarith
    · have : (xx * nn - rr ^ 2) * (m10 * rr + m11 * nn) = 0 := by
        linear_combination rr ^ 2 * E1 + rr * nn * E3 + nn ^ 2 * E2
      have := (mul_eq_zero.1 this).resolve_left hd'
      linarith
  · rintro ⟨h1, h2, h3⟩ x0 x1
    have G1 : m00 * xx + m01 * rr = 0 := by linarith
    have G2 : m00 * rr + m01 * nn + (m10 * xx + m11 * rr) = 0 := by linarith
    have G3 : m10 * rr + m11 * nn = 0 := by linarith
    have E0 : m00 + m11 = 0 := by
      have : (xx * nn - rr ^ 2) * (m00 + m11) = 0 := by linear_combination nn * G1 - rr * G2 + xx * G3
      exact (mul_eq_zero.1 this).resolve_left hd'
    have E1 : m00 * nn - m10 * rr = 0 := by
      have : (xx * nn - rr ^ 2) * (m00 * nn - m10 * rr) = 0 := by
        linear_combination nn ^ 2 * G1 - rr * nn * G2 + rr ^ 2 * G3
      exact (mul_eq_zero.1 this).resolve_left hd'
    have E2 : m11 * xx - m01 * rr = 0 := by
      have : (xx * nn - rr ^ 2) * (m11 * xx - m01 * rr) = 0 := by
        linear_combination rr ^ 2 * G1 - xx * rr * G2 + xx ^ 2 * G3
      exact (mul_eq_zero.1 this).resolve_left hd'
    have E3 : -m00 * rr + m01 * nn + m10 * xx - m11 * rr = 0 := by
      have : (xx * nn - rr ^ 2) * (-m00 * rr + m01 * nn + m10 * xx - m11 * rr) = 0 := by
        linear_combination -2 * rr * nn * G1 + (xx * nn + rr ^ 2) * G2 - 2 * xx * rr * G3
      exact (mul_eq_zero.1 this).resolve_left hd'
    linear_combination E0 - (xx * nn - rr ^ 2)⁻¹ * (x0 ^ 2 * E1 + x0 * x1 * E3 + x1 ^ 2 * E2)

/-- The current variance as a quadratic form in the first row of the velocity matrix. -/
theorem Sv2_eq (B : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 2 → ℝ) {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef) :
    Sv2 B T Q = velMat B T Q 0 0 ^ 2 * Q 0 0 + 2 * velMat B T Q 0 0 * velMat B T Q 0 1 * Q 0 1 +
      velMat B T Q 0 1 ^ 2 * Q 1 1 := by
  obtain ⟨i00, m00⟩ := gauss_moment_two hQ 0 0
  obtain ⟨i01, m01⟩ := gauss_moment_two hQ 0 1
  obtain ⟨i11, m11⟩ := gauss_moment_two hQ 1 1
  have he : (fun x => (linCurrent B T (gaussDens Q) 0 x / gaussDens Q x) ^ 2 * gaussDens Q x) = fun x =>
      velMat B T Q 0 0 ^ 2 * (x 0 * x 0 * gaussDens Q x) +
        2 * velMat B T Q 0 0 * velMat B T Q 0 1 * (x 0 * x 1 * gaussDens Q x) +
        velMat B T Q 0 1 ^ 2 * (x 1 * x 1 * gaussDens Q x) := by
    funext x
    rw [linCurrent_gauss B T hQ 0]
    simp only
    rw [mul_div_cancel_right₀ _ (gaussDens_pos hQ x).ne']
    ring
  have j00 := i00.const_mul (velMat B T Q 0 0 ^ 2)
  have j01 := i01.const_mul (2 * velMat B T Q 0 0 * velMat B T Q 0 1)
  have j11 := i11.const_mul (velMat B T Q 0 1 ^ 2)
  rw [Sv2, he, integral_add_three j00 j01 j11, integral_const_mul, integral_const_mul,
    integral_const_mul, m00, m01, m11]

end NoneqMW
