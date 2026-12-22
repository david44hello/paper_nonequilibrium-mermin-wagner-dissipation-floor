-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Proofs.GaussPlane

/-!
# The two-mode system: algebra of the Lyapunov equation, the minimum and the construction
-/

@[expose] public section

open MeasureTheory Filter Topology Matrix

noncomputable section

namespace NoneqMW

/-! ## The quadratic bound -/

theorem svBound_eq {a D χ : ℝ} (hD : 0 < D) (h0 : 0 < χ) : SvBound a D χ = (D - a * χ) ^ 2 / χ := by
  have hq := Real.sqrt_pos.2 h0
  have hs := Real.sq_sqrt h0.le
  unfold SvBound
  have h1 : 1 / √χ - a / D * √χ = (D - a * χ) / (D * √χ) := by
    field_simp
    rw [hs]
    ring
  rw [h1, div_pow, mul_pow, hs]
  field_simp

theorem quad_requires' {a D χ S : ℝ} (ha : 0 < a) (hD : 0 < D) (h0 : 0 < χ) (h1 : χ < D / a) (hS : 0 ≤ S) :
    (∃ I : ℝ, 1 ≤ χ * I ∧ I ≤ (√S / (2 * D) + √(S / (4 * D ^ 2) + a / D)) ^ 2) ↔ SvBound a D χ ≤ S := by
  have hq := Real.sqrt_pos.2 h0
  have hqs := Real.sq_sqrt h0.le
  have hA : 0 < a / D := div_pos ha hD
  have hR0 : 0 < S / (4 * D ^ 2) + a / D := by positivity
  have hR := Real.sqrt_pos.2 hR0
  have hRs := Real.sq_sqrt hR0.le
  have hSs := Real.sq_sqrt hS
  have hs0 : 0 ≤ √S / (2 * D) := by positivity
  have hss : (√S / (2 * D)) ^ 2 = S / (4 * D ^ 2) := by
    rw [div_pow, hSs]
    ring
  have hSD : √S = D * (2 * (√S / (2 * D))) := by field_simp
  have h1' : a / D * χ < 1 := by
    rw [lt_div_iff₀ ha] at h1
    rw [div_mul_eq_mul_div, div_lt_one hD]
    linarith
  -- `t = s + R` is the positive root of `t² = 2 s t + a/D`
  set s := √S / (2 * D) with hsdef
  set R := √(S / (4 * D ^ 2) + a / D) with hRdef
  set q := √χ with hqdef
  set A := a / D with hAdef
  have ht : 0 < s + R := by positivity
  have hroot : (s + R) ^ 2 = 2 * s * (s + R) + A := by nlinarith
  have hbound : SvBound a D χ ≤ S ↔ 1 / q - A * q ≤ 2 * s := by
    have hu : 0 < 1 / q - A * q := by
      rw [sub_pos, lt_div_iff₀ hq]
      nlinarith
    have he : SvBound a D χ = (D * (1 / q - A * q)) ^ 2 := by
      unfold SvBound
      ring
    rw [he, ← Real.le_sqrt' (mul_pos hD hu), hSD]
    exact mul_le_mul_iff_right₀ hD
  have hq1 : 1 / q * q = 1 := by field_simp
  rw [hbound]
  constructor
  · rintro ⟨I, hI1, hI2⟩
    have h2 : 1 ≤ (q * (s + R)) ^ 2 := by
      rw [mul_pow, hqs]
      exact hI1.trans (mul_le_mul_of_nonneg_left hI2 h0.le)
    have h3 : 1 ≤ q * (s + R) := by
      by_contra h
      push Not at h
      have : (q * (s + R)) ^ 2 < 1 := by
        have : 0 < q * (s + R) := by positivity
        nlinarith
      linarith
    have h4 : 1 / q ≤ s + R := by
      rw [div_le_iff₀ hq]
      linarith
    have h5 : A ≤ A * q * (s + R) := by nlinarith
    have h6 : (1 / q - A * q) * (s + R) ≤ 2 * s * (s + R) := by nlinarith
    exact le_of_mul_le_mul_right h6 ht
  · intro h
    refine ⟨(s + R) ^ 2, ?_, le_refl _⟩
    have h3 : 1 ≤ q * (s + R) := by
      by_contra hc
      push Not at hc
      have h4 : s + R < 1 / q := by
        rw [lt_div_iff₀ hq]
        linarith
      have h5 : A * q * (s + R) < A := by nlinarith
      have h6 : (1 / q - A * q) * (s + R) ≤ 2 * s * (s + R) := mul_le_mul_of_nonneg_right h ht.le
      nlinarith
    have : 1 ≤ (q * (s + R)) ^ 2 := by nlinarith
    rwa [mul_pow, hqs] at this

theorem factor_four' {a D χ : ℝ} (ha : 0 < a) (hD : 0 < D) (h0 : 0 < χ) (h1 : χ < D / a) :
    SvBound a D χ / (4 * D * (D / χ - a)) = (1 - a * χ / D) / 4 ∧
      4 * D * (D / χ - a) / SvBound a D χ = 4 / (1 - a * χ / D) := by
  have h2 : 0 < D - a * χ := by
    rw [lt_div_iff₀ ha] at h1
    linarith
  have h2' := h2.ne'
  have e1 : D / χ - a = (D - a * χ) / χ := by field_simp
  have e2 : 1 - a * χ / D = (D - a * χ) / D := by field_simp
  rw [svBound_eq hD h0, e1, e2]
  constructor <;> field_simp

/-! ## The two-mode system -/

/-- The Lyapunov equation of the two-mode system, entry by entry. -/
theorem isGaussStationary_twoMode_iff (a g e b D Dψ : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    IsGaussStationary (twoModeB a g e b) ![D, Dψ] Q ↔ Q.PosDef ∧
      a * Q 0 0 - g * Q 0 1 = D ∧ a * Q 0 1 - g * Q 1 1 + e * Q 0 0 + b * Q 0 1 = 0 ∧
      e * Q 0 1 + b * Q 1 1 = Dψ := by
  unfold IsGaussStationary
  refine and_congr_right fun hQ => ?_
  rw [linStationary_iff_lyapunov' _ _ Q hQ, lyapunov_iff_entries _ _ Q ((posDef_two_iff Q).1 hQ).1]
  simp [twoModeB, sub_eq_add_neg]

/-- The current variance in terms of the antisymmetric part `w = g n - a r` of `B Q`. -/
theorem Sv2_twoMode (a g e b D Dψ : ℝ) {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef)
    (h : a * Q 0 0 - g * Q 0 1 = D) :
    Sv2 (twoModeB a g e b) ![D, Dψ] Q =
      (g * Q 1 1 - a * Q 0 1) ^ 2 * Q 0 0 / (Q 0 0 * Q 1 1 - Q 0 1 ^ 2) := by
  obtain ⟨hs, hx, hd⟩ := (posDef_two_iff Q).1 hQ
  have hd' := hd.ne'
  have h00 : velMat (twoModeB a g e b) ![D, Dψ] Q 0 0 =
      -Q 0 1 * (g * Q 1 1 - a * Q 0 1) / (Q 0 0 * Q 1 1 - Q 0 1 ^ 2) := by
    rw [velMat, inv_two hQ]
    simp only [twoModeB, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    rw [← h]
    field_simp
    ring
  have h01 : velMat (twoModeB a g e b) ![D, Dψ] Q 0 1 =
      Q 0 0 * (g * Q 1 1 - a * Q 0 1) / (Q 0 0 * Q 1 1 - Q 0 1 ^ 2) := by
    rw [velMat, inv_two hQ]
    simp only [twoModeB, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [← h]
    field_simp
    ring
  rw [Sv2_eq _ _ hQ, h00, h01]
  clear h00 h01
  generalize hΔ : Q 0 0 * Q 1 1 - Q 0 1 ^ 2 = Δ at *
  field_simp
  rw [← hΔ]
  ring

/-- The lower bound `4 D c ≤ S_v`. -/
theorem twoMode_lower {a D χ g e b Dψ c : ℝ} (hc : 0 < c) (h0 : 0 < χ) (hD : D = (a + c) * χ)
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : IsGaussStationary (twoModeB a g e b) ![D, Dψ] Q) (hx : Q 0 0 = χ) :
    4 * D * c ≤ Sv2 (twoModeB a g e b) ![D, Dψ] Q := by
  obtain ⟨hp, h1, -, -⟩ := (isGaussStationary_twoMode_iff a g e b D Dψ Q).1 hQ
  obtain ⟨-, -, hd⟩ := (posDef_two_iff Q).1 hp
  rw [Sv2_twoMode a g e b D Dψ hp h1, le_div_iff₀ hd]
  rw [hx] at h1 hd ⊢
  generalize Q 0 1 = r at *
  generalize Q 1 1 = n at *
  have hr : g * r = -c * χ := by linarith
  have hg : g ≠ 0 := by
    rintro rfl
    have := mul_pos hc h0
    linarith
  have hr' : r = -c * χ / g := by
    field_simp
    linarith
  have key : χ * g ^ 2 * ((g * n - a * r) ^ 2 * χ - 4 * D * c * (χ * n - r ^ 2)) =
      (g ^ 2 * (χ * n - r ^ 2) - c * D * χ) ^ 2 := by
    rw [hr', hD]
    field_simp
    ring
  have hpos : 0 < χ * g ^ 2 := by positivity
  have h3 : 0 ≤ χ * g ^ 2 * ((g * n - a * r) ^ 2 * χ - 4 * D * c * (χ * n - r ^ 2)) := by
    rw [key]
    positivity
  have := nonneg_of_mul_nonneg_right h3 hpos
  linarith

/-- The covariance matrix of the construction. -/
def optQ (D χ g c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![χ, -c * χ / g; -c * χ / g, (c ^ 2 * χ + D * c) / g ^ 2]

theorem twoMode_construction' {a D χ b g c e Dψ : ℝ} (ha : 0 < a) (hD : 0 < D) (h0 : 0 < χ)
    (hc : 0 < c) (hDc : D = (a + c) * χ) (hb : 2 * c < b) (hg : 0 < g)
    (he : e = c / (g * χ) * (2 * D + b * χ)) (hψ : Dψ = c * D * (b - 2 * c) / g ^ 2) :
    0 < c ∧ 0 < e ∧ 0 < Dψ ∧ 0 < (twoModeB a g e b).trace ∧ 0 < (twoModeB a g e b).det ∧
      ∃ Q, IsGaussStationary (twoModeB a g e b) ![D, Dψ] Q ∧
        (∀ Q', IsGaussStationary (twoModeB a g e b) ![D, Dψ] Q' → Q' = Q) ∧
        Q 0 0 = χ ∧ Sv2 (twoModeB a g e b) ![D, Dψ] Q = 4 * D * c := by
  have hb0 : 0 < b := by linarith
  have hbc : 0 < b - 2 * c := by linarith
  have he0 : 0 < e := by
    rw [he]
    positivity
  have hψ0 : 0 < Dψ := by
    rw [hψ]
    positivity
  have q00 : optQ D χ g c 0 0 = χ := by simp [optQ]
  have q01 : optQ D χ g c 0 1 = -c * χ / g := by simp [optQ]
  have q10 : optQ D χ g c 1 0 = -c * χ / g := by simp [optQ]
  have q11 : optQ D χ g c 1 1 = (c ^ 2 * χ + D * c) / g ^ 2 := by simp [optQ]
  have hdet : optQ D χ g c 0 0 * optQ D χ g c 1 1 - optQ D χ g c 0 1 ^ 2 = D * c * χ / g ^ 2 := by
    rw [q00, q01, q11]
    field_simp
    ring
  have hP : (optQ D χ g c).PosDef := by
    rw [posDef_two_iff, hdet, q00, q01, q10]
    exact ⟨rfl, h0, by positivity⟩
  have hS : IsGaussStationary (twoModeB a g e b) ![D, Dψ] (optQ D χ g c) := by
    rw [isGaussStationary_twoMode_iff]
    refine ⟨hP, ?_, ?_, ?_⟩
    · rw [q00, q01, hDc]
      field_simp
      ring
    · rw [q00, q01, q11, he, hDc]
      field_simp
      ring
    · rw [q01, q11, he, hψ, hDc]
      field_simp
      ring
  refine ⟨hc, he0, hψ0, ?_, ?_, optQ D χ g c, hS, ?_, q00, ?_⟩
  · simp only [twoModeB, Matrix.trace_fin_two_of]
    positivity
  · simp only [twoModeB, Matrix.det_fin_two_of]
    have : 0 < a * b + g * e := by positivity
    linarith
  · intro Q' hQ'
    obtain ⟨hp', k1, k2, k3⟩ := (isGaussStationary_twoMode_iff a g e b D Dψ Q').1 hQ'
    obtain ⟨-, l1, l2, l3⟩ := (isGaussStationary_twoMode_iff a g e b D Dψ _).1 hS
    have hs' := ((posDef_two_iff Q').1 hp').1
    have hr : Q' 0 1 = optQ D χ g c 0 1 := by
      have hpos : 0 < a * b * (a + b) + b * e * g + a * e * g := by positivity
      have : (a * b * (a + b) + b * e * g + a * e * g) * (Q' 0 1 - optQ D χ g c 0 1) = 0 := by
        linear_combination (a * b) * (k2 - l2) - b * e * (k1 - l1) + a * g * (k3 - l3)
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hpos.ne')
    have hx : Q' 0 0 = optQ D χ g c 0 0 := by
      have : a * (Q' 0 0 - optQ D χ g c 0 0) = 0 := by
        rw [hr] at k1
        linear_combination k1 - l1
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ha.ne')
    have hn : Q' 1 1 = optQ D χ g c 1 1 := by
      have : b * (Q' 1 1 - optQ D χ g c 1 1) = 0 := by
        rw [hr] at k3
        linear_combination k3 - l3
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hb0.ne')
    ext i j
    fin_cases i <;> fin_cases j
    · exact hx
    · exact hr
    · exact hs'.trans (hr.trans (q01.trans q10.symm))
    · exact hn
  · rw [Sv2_twoMode a g e b D Dψ hP ((isGaussStationary_twoMode_iff a g e b D Dψ _).1 hS).2.1, hdet, q00, q01, q11,
      hDc]
    field_simp
    ring

/-! ## The pair of modes of the two-layer lattice -/

/-- The covariance matrix of the pair of modes. -/
def nrxyQ (l γ α D : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![D / l * (1 + 2 * α ^ 2 / ((l + γ) * (l + 2 * γ))), -α * D / ((l + γ) * (l + 2 * γ));
    -α * D / ((l + γ) * (l + 2 * γ)), D / (l + 2 * γ)]

theorem nrxy_covariance' {l γ α D : ℝ} (hl : 0 < l) (hγ : 0 < γ) (hD : 0 < D) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.PosDef ∧
      (∀ Q' : Matrix (Fin 2) (Fin 2) ℝ,
        nrxyB l γ α * Q' + Q' * (nrxyB l γ α)ᵀ = (2 * D) • (1 : Matrix _ _ ℝ) ↔ Q' = Q) ∧
      Q 0 0 = D / l * (1 + 2 * α ^ 2 / ((l + γ) * (l + 2 * γ))) := by
  have h1 : 0 < l + γ := by positivity
  have h2 : 0 < l + 2 * γ := by positivity
  have q00 : nrxyQ l γ α D 0 0 = D / l * (1 + 2 * α ^ 2 / ((l + γ) * (l + 2 * γ))) := by simp [nrxyQ]
  have q01 : nrxyQ l γ α D 0 1 = -α * D / ((l + γ) * (l + 2 * γ)) := by simp [nrxyQ]
  have q10 : nrxyQ l γ α D 1 0 = -α * D / ((l + γ) * (l + 2 * γ)) := by simp [nrxyQ]
  have q11 : nrxyQ l γ α D 1 1 = D / (l + 2 * γ) := by simp [nrxyQ]
  refine ⟨nrxyQ l γ α D, ?_, ?_, q00⟩
  · rw [posDef_two_iff, q00, q01, q10, q11]
    refine ⟨rfl, by positivity, ?_⟩
    have : D / l * (1 + 2 * α ^ 2 / ((l + γ) * (l + 2 * γ))) * (D / (l + 2 * γ)) -
        (-α * D / ((l + γ) * (l + 2 * γ))) ^ 2 =
        D ^ 2 * ((l + γ) ^ 2 * (l + 2 * γ) + α ^ 2 * (l + 2 * γ)) / (l * (l + γ) ^ 2 * (l + 2 * γ) ^ 2) := by
      field_simp
      ring
    rw [this]
    positivity
  · intro Q'
    have hentries : nrxyB l γ α * Q' + Q' * (nrxyB l γ α)ᵀ = (2 * D) • (1 : Matrix _ _ ℝ) ↔
        (l * Q' 0 0 + 2 * α * Q' 1 0 + (Q' 0 0 * l + Q' 0 1 * (2 * α)) = 2 * D ∧
          l * Q' 0 1 + 2 * α * Q' 1 1 + Q' 0 1 * (l + 2 * γ) = 0) ∧
        ((l + 2 * γ) * Q' 1 0 + (Q' 1 0 * l + Q' 1 1 * (2 * α)) = 0 ∧
          (l + 2 * γ) * Q' 1 1 + Q' 1 1 * (l + 2 * γ) = 2 * D) := by
      have b00 : nrxyB l γ α 0 0 = l := rfl
      have b01 : nrxyB l γ α 0 1 = 2 * α := rfl
      have b10 : nrxyB l γ α 1 0 = 0 := rfl
      have b11 : nrxyB l γ α 1 1 = l + 2 * γ := rfl
      rw [← Matrix.ext_iff]
      simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, b00, b01, b10, b11]
    rw [hentries]
    constructor
    · rintro ⟨⟨k1, k2⟩, k3, k4⟩
      have hn : Q' 1 1 = D / (l + 2 * γ) := by
        rw [eq_div_iff h2.ne']
        linarith
      have hr : Q' 0 1 = -α * D / ((l + γ) * (l + 2 * γ)) := by
        rw [hn] at k2
        field_simp at k2 ⊢
        linarith
      have hr' : Q' 1 0 = -α * D / ((l + γ) * (l + 2 * γ)) := by
        rw [hn] at k3
        field_simp at k3 ⊢
        linarith
      have hx : Q' 0 0 = D / l * (1 + 2 * α ^ 2 / ((l + γ) * (l + 2 * γ))) := by
        rw [hr, hr'] at k1
        field_simp at k1 ⊢
        linarith
      ext i j
      fin_cases i <;> fin_cases j
      · exact hx.trans q00.symm
      · exact hr.trans q01.symm
      · exact hr'.trans q10.symm
      · exact hn.trans q11.symm
    · rintro rfl
      rw [q00, q01, q10, q11]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp <;> ring

end NoneqMW
