-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Proofs.TwoModeAlg
public import NoneqMW.Proofs.XYModes

/-!
# The two-mode Gaussian model and the two-layer nonreciprocal XY lattice: statements
-/

@[expose] public section

open MeasureTheory Filter Topology Matrix

noncomputable section

namespace NoneqMW

/-- What the quadratic bound asks for if `0 < χ < D/a`: with stiffness `a`, no field and `m = 1`, the two inequalities
`1 ≤ χ I` and `I ≤ (√S/(2D) + √(S/(4D²) + a/D))²` can hold together exactly when `S ≥ S_v^bound(χ)`. -/
theorem quad_requires {a D χ S : ℝ} (ha : 0 < a) (hD : 0 < D) (h0 : 0 < χ) (h1 : χ < D / a) (hS : 0 ≤ S) :
    (∃ I : ℝ, 1 ≤ χ * I ∧ I ≤ (√S / (2 * D) + √(S / (4 * D ^ 2) + a / D)) ^ 2) ↔ SvBound a D χ ≤ S := by
  exact quad_requires' ha hD h0 h1 hS

/-- A nondegenerate centred Gaussian density is stationary exactly when its covariance solves the Lyapunov equation. -/
theorem linStationary_iff_lyapunov (B : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 2 → ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : Q.PosDef) : LinStationary B T (gaussDens Q) ↔ B * Q + Q * Bᵀ = (2 : ℝ) • Matrix.diagonal T := by
  exact linStationary_iff_lyapunov' B T Q hQ

/-- The Gaussian density is the density of a probability law with mean zero and covariance `Q`. -/
theorem gaussDens_law (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Q.PosDef) :
    Integrable (gaussDens Q) ∧ ∫ x, gaussDens Q x = 1 ∧ (∀ i, ∫ x, x i * gaussDens Q x = 0) ∧
      ∀ i j, ∫ x, x i * x j * gaussDens Q x = Q i j := by
  exact ⟨(gauss_moment_zero hQ).1, (gauss_moment_zero hQ).2, fun i => (gauss_moment_one hQ i).2,
    fun i j => (gauss_moment_two hQ i j).2⟩

/-- **Theorem 3.7(1), minimum.** Let `0 < χ < D/a`. Among all two-mode linear systems with stiffness `a`, noise `D`
and a nondegenerate centred Gaussian stationary state with variance `χ` of the first mode, the least current variance
is `4 D c` with `c = D/χ - a`. -/
theorem twoMode_isLeast {a D χ : ℝ} (ha : 0 < a) (hD : 0 < D) (h0 : 0 < χ) (h1 : χ < D / a) :
    IsLeast {S : ℝ | ∃ (g e b Dψ : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ), 0 ≤ Dψ ∧
      IsGaussStationary (twoModeB a g e b) ![D, Dψ] Q ∧ Q 0 0 = χ ∧ S = Sv2 (twoModeB a g e b) ![D, Dψ] Q}
      (4 * D * (D / χ - a)) := by
  have hcpos : 0 < D / χ - a := by
    rw [sub_pos, lt_div_iff₀ h0]
    rw [lt_div_iff₀ ha] at h1
    linarith
  have hDc : D = (a + (D / χ - a)) * χ := by
    field_simp
    ring
  constructor
  · obtain ⟨-, -, hψ, -, -, Q, hQ, -, hx, hS⟩ := twoMode_construction' (b := 2 * (D / χ - a) + 1) (g := 1) ha hD h0
      hcpos hDc (by linarith) one_pos rfl rfl
    exact ⟨1, _, _, _, Q, hψ.le, hQ, hx, hS.symm⟩
  · rintro S ⟨g, e, b, Dψ, Q, -, hQ, hx, rfl⟩
    exact twoMode_lower hcpos h0 hDc hQ hx

/-- **Theorem 3.7(1), construction.** For every `b > 2c` and `g > 0` the printed `e` and `D_ψ` are positive, the drift
matrix is stable (positive trace and determinant), and the system has exactly one nondegenerate Gaussian stationary
state. In it the first mode has variance `χ` and the current variance is `4 D c`. -/
theorem twoMode_construction {a D χ b g : ℝ} (ha : 0 < a) (hD : 0 < D) (h0 : 0 < χ) (h1 : χ < D / a)
    (hb : 2 * (D / χ - a) < b) (hg : 0 < g) :
    let c := D / χ - a
    let e := c / (g * χ) * (2 * D + b * χ)
    let Dψ := c * D * (b - 2 * c) / g ^ 2
    0 < c ∧ 0 < e ∧ 0 < Dψ ∧ 0 < (twoModeB a g e b).trace ∧ 0 < (twoModeB a g e b).det ∧
      ∃ Q, IsGaussStationary (twoModeB a g e b) ![D, Dψ] Q ∧
        (∀ Q', IsGaussStationary (twoModeB a g e b) ![D, Dψ] Q' → Q' = Q) ∧
        Q 0 0 = χ ∧ Sv2 (twoModeB a g e b) ![D, Dψ] Q = 4 * D * c := by
  have hcpos : 0 < D / χ - a := by
    rw [sub_pos, lt_div_iff₀ h0]
    rw [lt_div_iff₀ ha] at h1
    linarith
  have hDc : D = (a + (D / χ - a)) * χ := by
    field_simp
    ring
  exact twoMode_construction' ha hD h0 hcpos hDc hb hg rfl rfl

/-- **Theorem 3.7(1), ratio.** With `R = a χ / D` the ratio of the bound and the minimum is `(1 - R)/4`, and its
inverse is `4/(1 - R)`. -/
theorem factor_four {a D χ : ℝ} (ha : 0 < a) (hD : 0 < D) (h0 : 0 < χ) (h1 : χ < D / a) :
    SvBound a D χ / (4 * D * (D / χ - a)) = (1 - a * χ / D) / 4 ∧
      4 * D * (D / χ - a) / SvBound a D χ = 4 / (1 - a * χ / D) := by
  exact factor_four' ha hD h0 h1

/-- **Theorem 3.7(1), limit.** The ratio tends to `1/4` as `R = a χ / D → 0⁺`, along any parameters. -/
theorem factor_four_tendsto {β : Type*} {l : Filter β} (a D χ : β → ℝ) (ha : ∀ i, 0 < a i) (hD : ∀ i, 0 < D i)
    (h0 : ∀ i, 0 < χ i) (h1 : ∀ i, χ i < D i / a i) (hR : Tendsto (fun i => a i * χ i / D i) l (𝓝[>] 0)) :
    Tendsto (fun i => SvBound (a i) (D i) (χ i) / (4 * D i * (D i / χ i - a i))) l (𝓝 (1 / 4)) := by
  have h2 : Tendsto (fun i => a i * χ i / D i) l (𝓝 0) := hR.mono_right nhdsWithin_le_nhds
  have h3 : Tendsto (fun i => (1 - a i * χ i / D i) / 4) l (𝓝 ((1 - 0) / 4)) := (h2.const_sub 1).div_const 4
  rw [sub_zero] at h3
  exact h3.congr fun i => ((factor_four (ha i) (hD i) (h0 i) (h1 i)).1).symm

/-- **Theorem 3.7(2), linearization.** In the symmetric and antisymmetric Fourier modes the derivative of the drift at
the aligned state is minus the upper-triangular matrix `A(k)`. -/
theorem nrxy_linearization {d L : ℕ} [NeZero L] (J γ α : ℝ) (u : (Fin d → ZMod L) × Fin 2 → ℝ) (z : Fin d → ℤ)
    (i : Fin 2) :
    let k : Fin d → ℝ := fun c => 2 * Real.pi * z c / L
    DifferentiableAt ℝ (nrxyDrift (d := d) (L := L) J γ α) 0 ∧
    layerMode (fderiv ℝ (nrxyDrift (d := d) (L := L) J γ α) 0 u) k i =
      -∑ j, ((nrxyB (lamXY J k) γ α i j : ℝ) : ℂ) * layerMode u k j := by
  intro k
  exact ⟨differentiable_nrxyDrift J γ α 0, by rw [fderiv_nrxyDrift]; exact layerMode_nrxyLin J γ α u z i⟩

/-- The dispersion is positive at every nonzero wavevector of the Brillouin zone. -/
theorem lamXY_pos {d : ℕ} {J : ℝ} (hJ : 0 < J) {k : Fin d → ℝ} (hk : k ≠ 0) (hB : ∀ c, k c ∈ Set.Ioc (-Real.pi) Real.pi) :
    0 < lamXY J k := by
  exact lamXY_pos' hJ hk hB

/-- **Theorem 3.7(2), covariance.** For `l, γ, D > 0` the Lyapunov equation of the pair of modes has exactly one solution.
It is positive definite, and its first entry is the printed `Σ₊₊`. -/
theorem nrxy_covariance {l γ α D : ℝ} (hl : 0 < l) (hγ : 0 < γ) (hD : 0 < D) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.PosDef ∧
      (∀ Q' : Matrix (Fin 2) (Fin 2) ℝ, nrxyB l γ α * Q' + Q' * (nrxyB l γ α)ᵀ = (2 * D) • (1 : Matrix _ _ ℝ) ↔ Q' = Q) ∧
      Q 0 0 = D / l * (1 + 2 * α ^ 2 / ((l + γ) * (l + 2 * γ))) := by
  exact nrxy_covariance' hl hγ hD

/-- **Theorem 3.7(2), infrared enhancement.** As `k → 0` the printed `Σ₊₊(k)` is asymptotically equivalent to
`D (1 + α²/γ²) / (J |k|²)`. -/
theorem nrxy_infrared {d : ℕ} {J γ α D : ℝ} (hJ : 0 < J) (hγ : 0 < γ) (hD : 0 < D) :
    Asymptotics.IsEquivalent (𝓝[≠] (0 : Fin d → ℝ))
      (fun k => D / lamXY J k * (1 + 2 * α ^ 2 / ((lamXY J k + γ) * (lamXY J k + 2 * γ))))
      (fun k => D * (1 + α ^ 2 / γ ^ 2) / (J * ∑ c, k c ^ 2)) := by
  exact nrxy_infrared' hJ hγ

end NoneqMW
