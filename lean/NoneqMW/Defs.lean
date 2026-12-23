-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The definitions

Everything here is a definition. The theorems are in `NoneqMW/Paper/Statements.lean`.
-/

@[expose] public section

section

/-!
# Spins on spheres, densities, currents and Fourier observables

Everything here is a definition. A state of the system is a pair `(s, w)`: `s` holds the `N` spins and `w` holds
the positions and all auxiliary variables. The number of spin components is `n = p + 2`, so `n ≥ 2` is built in.
Coordinate `0` is the direction `ê₁` of the field, and the transverse channel `α ∈ {2, …, n}` is `a.succ` for
`a : Fin (p + 1)`.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal ComplexConjugate

noncomputable section

namespace NoneqMW

/-! ## Spins -/

/-- The space `ℝⁿ` with `n = p + 2`. -/
abbrev E (p : ℕ) : Type := EuclideanSpace ℝ (Fin (p + 2))

/-- Spin configurations, written in the ambient space. Laws and observables use only values on unit spheres (`OnSph`). -/
abbrev Conf (p : ℕ) (ι : Type) : Type := ι → E p

/-- All spins have length one. -/
def OnSph {p : ℕ} {ι : Type} (s : Conf p ι) : Prop := ∀ j, ‖s j‖ = 1

/-- The surface measure of the unit sphere `𝕊ⁿ⁻¹`, seen as a measure on `ℝⁿ`. For `n = 2` it is `dθ`. -/
def sph (p : ℕ) : Measure (E p) := ((volume : Measure (E p)).toSphere).map Subtype.val

/-- The product of the surface measures, one for every spin. -/
def sphPi (p : ℕ) (ι : Type) [Fintype ι] : Measure (Conf p ι) := Measure.pi fun _ : ι => sph p

/-- The field direction `ê₁`. -/
def e1 (p : ℕ) : E p := EuclideanSpace.single 0 1

/-- The projection `P_s x = x - ⟨s, x⟩ s` onto the tangent space of the sphere at `s`. -/
def proj {p : ℕ} (s x : E p) : E p := x - ⟪s, x⟫ • s

/-- The Killing field `e_α(s) = s₁ ê_α - s_α ê₁` of the rotation in the plane `(1, α)`. -/
def kill {p : ℕ} (a : Fin (p + 1)) (s : E p) : E p :=
  s 0 • EuclideanSpace.single a.succ (1 : ℝ) - s a.succ • EuclideanSpace.single 0 (1 : ℝ)

section Calculus

variable {p : ℕ} {ι : Type} [DecidableEq ι]

/-- The extension of a function on the product of spheres that is constant along rays in every spin. -/
def rad (f : Conf p ι → ℝ) (s : Conf p ι) : ℝ := f fun i => NormedSpace.normalize (s i)

/-- The sphere gradient `∇_{𝕊, j} f` in spin `j`: the gradient of the extension constant along rays. -/
def sGrad (j : ι) (f : Conf p ι → ℝ) (s : Conf p ι) : E p :=
  gradient (fun x => rad f (Function.update s j x)) (s j)

/-- The directional derivative `ℒ_{j,α} f = e_{j,α} · ∇_{𝕊, j} f`. -/
def Lk (j : ι) (a : Fin (p + 1)) (f : Conf p ι → ℝ) (s : Conf p ι) : ℝ :=
  ⟪kill a (s j), sGrad j f s⟫

/-- `f` is continuously differentiable of order `r` on the product of spheres. -/
def SphC [Fintype ι] (r : ℕ) (f : Conf p ι → ℝ) : Prop := ∀ s, OnSph s → ContDiffAt ℝ r (rad f) s

end Calculus

/-! ## The torus -/

/-- The representative of `x` modulo `L` in `(-L/2, L/2]`. -/
def disp (L x : ℝ) : ℝ := x - L * ⌈x / L - 1 / 2⌉

/-- The squared Euclidean length of a wavevector. -/
def sq {d : ℕ} (k : Fin d → ℝ) : ℝ := ∑ c, k c ^ 2

/-- The wavevectors `(2π/L) ℤᵈ` of a periodic box of side `L`. -/
def IsMode {d : ℕ} (L : ℝ) (k : Fin d → ℝ) : Prop := ∃ z : Fin d → ℤ, ∀ c, k c = 2 * Real.pi * z c / L

/-! ## The model -/

/-- The data of a finite system: a reference measure `base` for the positions and auxiliary variables, the side
`Len` of the box, the positions, the drift `F`, a density `dens` with respect to the product of the surface measures
and `base`, the noise strength `D` and the field `h`. No property is assumed here, also not stationarity. -/
structure Model (p d : ℕ) (ι W : Type) [MeasurableSpace W] where
  /-- reference measure for positions and auxiliary variables -/
  base : Measure W
  /-- side of the periodic box -/
  Len : ℝ
  /-- coordinates of the positions -/
  pos : W → ι → Fin d → ℝ
  /-- orientational drift -/
  F : ι → Conf p ι → W → E p
  /-- the density `π` -/
  dens : Conf p ι → W → ℝ
  /-- noise strength -/
  D : ℝ
  /-- aligning field -/
  h : ℝ

namespace Model

variable {p d : ℕ} {ι W : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace W] (X : Model p d ι W)

/-- The reference measure on states. -/
def ref : Measure (Conf p ι × W) := (sphPi p ι).prod X.base

/-- The law with density `π`. -/
def law : Measure (Conf p ι × W) := X.ref.withDensity fun q => ENNReal.ofReal (X.dens q.1 q.2)

/-- The expectation `𝔼_π`. -/
def ex {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : Conf p ι × W → G) : G := ∫ q, f q ∂X.law

/-- The number of spins, as a real number. -/
def N (_ : Model p d ι W) : ℝ := Fintype.card ι

/-- The orientational probability current `J_j = (F_j + h P_{s_j} ê₁) π - D ∇_{𝕊,j} π`. -/
def J (j : ι) (q : Conf p ι × W) : E p :=
  X.dens q.1 q.2 • (X.F j q.1 q.2 + X.h • proj (q.1 j) (e1 p)) - X.D • sGrad j (fun s => X.dens s q.2) q.1

/-- The local mean velocity `v_j = J_j / π`. -/
def v (j : ι) (q : Conf p ι × W) : E p := (X.dens q.1 q.2)⁻¹ • X.J j q

/-- The Killing-projected velocity `e_{j,α} · v_j`. -/
def vel (a : Fin (p + 1)) (j : ι) (q : Conf p ι × W) : ℝ := ⟪kill a (q.1 j), X.v j q⟫

/-- The score `ℒ_{j,α} ln π`. -/
def score (a : Fin (p + 1)) (j : ι) (q : Conf p ι × W) : ℝ :=
  Lk j a (fun s => Real.log (X.dens s q.2)) q.1

/-- The projected drift `e_{i,α} · F_i`. -/
def drift (a : Fin (p + 1)) (i : ι) (q : Conf p ι × W) : ℝ := ⟪kill a (q.1 i), X.F i q.1 q.2⟫

/-- The directional Jacobian `ℒ_{j,α} (e_{i,α} · F_i)`. -/
def dF (a : Fin (p + 1)) (i j : ι) (q : Conf p ι × W) : ℝ := Lk j a (fun s => X.drift a i (s, q.2)) q.1

/-- The Fourier sum `N^{-1/2} ∑_j e^{i k · r_j} g_j`. -/
def four (g : ι → Conf p ι × W → ℝ) (k : Fin d → ℝ) (q : Conf p ι × W) : ℂ :=
  ((√X.N)⁻¹ : ℝ) * ∑ j, Complex.exp (Complex.I * (∑ c, k c * X.pos q.2 j c : ℝ)) * (g j q : ℂ)

/-- `A_{k,α}` -/
def A (a : Fin (p + 1)) (k : Fin d → ℝ) : Conf p ι × W → ℂ := X.four (fun j q => q.1 j a.succ) k

/-- `S_{k,α}` -/
def S (a : Fin (p + 1)) (k : Fin d → ℝ) : Conf p ι × W → ℂ := X.four (X.score a) k

/-- `V_{k,α}` -/
def V (a : Fin (p + 1)) (k : Fin d → ℝ) : Conf p ι × W → ℂ := X.four (X.vel a) k

/-- `F^{(h)}_{k,α}` -/
def Fh (a : Fin (p + 1)) (k : Fin d → ℝ) : Conf p ι × W → ℂ :=
  X.four (fun j q => X.drift a j q - X.h * q.1 j a.succ) k

/-- `χ_α(k) = 𝔼 |A_{k,α}|²` -/
def chi (a : Fin (p + 1)) (k : Fin d → ℝ) : ℝ := X.ex fun q => ‖X.A a k q‖ ^ 2

/-- `I_α(k) = 𝔼 |S_{k,α}|²` -/
def I (a : Fin (p + 1)) (k : Fin d → ℝ) : ℝ := X.ex fun q => ‖X.S a k q‖ ^ 2

/-- `S_{v,α}(k) = 𝔼 |V_{k,α}|²` -/
def Sv (a : Fin (p + 1)) (k : Fin d → ℝ) : ℝ := X.ex fun q => ‖X.V a k q‖ ^ 2

/-- The minimum-image displacement `d_{ij} = disp_L (r_i - r_j)`. -/
def dvec (w : W) (i j : ι) (c : Fin d) : ℝ := disp X.Len (X.pos w i c - X.pos w j c)

/-- The directional force stiffness `K_α(k)`. -/
def K (a : Fin (p + 1)) (k : Fin d → ℝ) : ℝ :=
  1 / X.N * ∑ i, ∑ j, X.ex fun q => (1 - Real.cos (∑ c, k c * X.dvec q.2 i j c)) * X.dF a i j q

/-- The mode stabilization power `P_α(k) = -Re 𝔼 [V_{k,α} S_{-k,α}]`. -/
def P (a : Fin (p + 1)) (k : Fin d → ℝ) : ℝ := -(X.ex fun q => X.V a k q * X.S a (-k) q).re

/-- The magnetization `m_{N,h}`. -/
def mag : ℝ := 1 / X.N * ∑ j, X.ex fun q => q.1 j 0

/-- The orientational entropy production rate per spin `σ_s`. -/
def sigS : ℝ := 1 / (X.N * X.D) * ∑ j, X.ex fun q => ‖X.v j q‖ ^ 2

/-- The uniform projected velocity `v̄_α`. -/
def vbar (a : Fin (p + 1)) (q : Conf p ι × W) : ℝ := 1 / X.N * ∑ j, X.vel a j q

/-- The mean-subtracted orientational dissipation `σ_fluct`. -/
def sigFluct : ℝ := X.sigS - 1 / X.D * ∑ a, X.ex fun q => X.vbar a q ^ 2

/-- The standing assumptions of the paper on the density and the drift. Stationarity is not listed, because the
theorems that need it state it as a separate hypothesis. The fields `score_memLp`, `v_memLp`, `dF_integrable` and
`drift_score_integrable` are the regularity and integrability conditions of the paper. -/
structure Admissible : Prop where
  D_pos : 0 < X.D
  Len_pos : 0 < X.Len
  sigmaFinite : SigmaFinite X.base
  pos_meas : ∀ j c, Measurable fun w => X.pos w j c
  dens_meas : Measurable fun q : Conf p ι × W => X.dens q.1 q.2
  dens_pos : ∀ s w, OnSph s → 0 < X.dens s w
  dens_smooth : ∀ w, SphC 1 fun s => X.dens s w
  total : IsProbabilityMeasure X.law
  F_tangent : ∀ j s w, OnSph s → ⟪s j, X.F j s w⟫ = 0
  F_smooth : ∀ j w c, SphC 1 fun s => X.F j s w c
  /-- global `SO(n)`-equivariance of the drift -/
  F_equivariant : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin (p + 2)) ℝ, ∀ j s w, OnSph s →
    X.F j (fun i => Matrix.toEuclideanLin R (s i)) w = Matrix.toEuclideanLin R (X.F j s w)
  score_memLp : ∀ j, MemLp (fun q : Conf p ι × W => sGrad j (fun s => Real.log (X.dens s q.2)) q.1) 2 X.law
  v_memLp : ∀ j, MemLp (X.v j) 2 X.law
  dF_integrable : ∀ a i j, Integrable (X.dF a i j) X.law
  drift_score_integrable : ∀ a i j, Integrable (fun q => X.drift a i q * X.score a j q) X.law

/-! ## Stiffness constants -/

/-- The largest eigenvalue of a symmetric matrix, as the supremum of its quadratic form over unit vectors. -/
def lamMax {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ⨆ u : {u : Fin d → ℝ // sq u = 1}, ∑ c, ∑ c', u.1 c * B c c' * u.1 c'

/-- The ensemble-averaged stiffness `C_F^avg`. -/
def CFavg : ℝ :=
  1 / 2 * ⨆ a : Fin (p + 1), lamMax (Matrix.of fun c c' =>
    1 / X.N * ∑ i, ∑ j with j ≠ i, X.ex fun q => |X.dF a i j q| * (X.dvec q.2 i j c * X.dvec q.2 i j c'))

/-- The uniform support stiffness `C_F^sharp`, with values in `[0, ∞]`: the supremum over all spin configurations and
the essential supremum over `w`. For an admissible system the law of `w` has the same null sets as `base`. -/
def CFsharp : ℝ≥0∞ :=
  1 / 2 * essSup (fun w => ⨆ s : {s : Conf p ι // OnSph s}, ⨆ i : ι, ⨆ a : Fin (p + 1),
    ENNReal.ofReal (lamMax (Matrix.of fun c c' =>
      ∑ j with j ≠ i, |X.dF a i j (s.1, w)| * (X.dvec w i j c * X.dvec w i j c')))) X.base

end Model

/-! ## Lattices -/

/-- The sites of the periodic lattice `(ℤ/Lℤ)ᵈ` with `M` spins on every site. -/
abbrev Site (d L M : ℕ) : Type := (Fin d → ZMod L) × Fin M

/-- The unique representatives of the wavevectors in the Brillouin zone `(-π, π]ᵈ`. -/
def kBZ {d : ℕ} (L : ℕ) (z : Fin d → ZMod L) : Fin d → ℝ := fun c => 2 * Real.pi * ((z c).valMinAbs : ℝ) / L

/-- The positions are those of the fixed lattice `(ℤ/Lℤ)ᵈ`, the same for all layers and all states. -/
def Model.IsLattice {p d L M : ℕ} {W : Type} [MeasurableSpace W] (X : Model p d (Site d L M) W) : Prop :=
  X.Len = L ∧ ∀ w j c, X.pos w j c = ((j.1 c).val : ℝ)

end NoneqMW

end

end

section

/-!
# Thermodynamic limits, constants and the Gaussian window
-/

open MeasureTheory Filter Topology

noncomputable section

namespace NoneqMW

/-- `limsup_{h → 0⁺} limsup_{N → ∞} f_{N,h}`, with values in the extended real numbers. -/
def sigLim (f : ℕ → ℝ → ℝ) : EReal := limsup (fun h => limsup (fun i => (f i h : EReal)) atTop) (𝓝[>] 0)

/-- The function `2 (√(x² + s²) - x) / s²` of the water-filling inequality. -/
def wf (x s : ℝ) : ℝ := 2 / s ^ 2 * (√(x ^ 2 + s ^ 2) - x)

/-- `x(k) = (C/D) k² ln(eΛ/k)` -/
def xlog (C D Λ k : ℝ) : ℝ := C / D * k ^ 2 * Real.log (Real.exp 1 * Λ / k)

/-- `c₁(U) = ∫₀^U 2 (√(u⁴ + 1) - u²) du` -/
def c1 (U : ℝ) : ℝ := ∫ u in (0 : ℝ)..U, 2 * (√(u ^ 4 + 1) - u ^ 2)

/-- `c₁(∞) = Γ(1/4)² / (3 √π)` -/
def c1inf : ℝ := Real.Gamma (1 / 4) ^ 2 / (3 * √Real.pi)

/-- `I_γ(∞) = Γ(1/(2γ)) Γ(1/2 - 1/(2γ)) / ((γ + 1) √π)` -/
def Igam (γ : ℝ) : ℝ :=
  Real.Gamma (1 / (2 * γ)) * Real.Gamma (1 / 2 - 1 / (2 * γ)) / ((γ + 1) * √Real.pi)

/-- The wavevector `2 π z / L`. -/
def mode {d : ℕ} (L : ℝ) (z : Fin d → ℤ) : Fin d → ℝ := fun c => 2 * Real.pi * z c / L

/-- The Gaussian window `w_Λ(k) = exp(-|k|²/(2Λ²))`. -/
def wG {d : ℕ} (Λ : ℝ) (k : Fin d → ℝ) : ℝ := Real.exp (-sq k / (2 * Λ ^ 2))

/-- The torus kernel `ŵ_Λ(r) = L^{-d} ∑_k w_Λ(k) e^{i k · r}`, before taking the real part. -/
def wHatC {d : ℕ} (L Λ : ℝ) (r : Fin d → ℝ) : ℂ :=
  ((1 / L ^ d : ℝ) : ℂ) * ∑' z : Fin d → ℤ, (wG Λ (mode L z) : ℂ) * Complex.exp (Complex.I * (∑ c, mode L z c * r c : ℝ))

/-- The torus kernel `ŵ_Λ(r)`. It is real for `L, Λ > 0`, which the library proves (`theorem_3_3_4_real`). -/
def wHat {d : ℕ} (L Λ : ℝ) (r : Fin d → ℝ) : ℝ := (wHatC L Λ r).re

end NoneqMW

end

end

section

/-!
# Families of lattice systems, exchange drifts and off-lattice fluids
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace NoneqMW

/-! ## Nearest-neighbour exchange -/

/-- Nearest-neighbour exchange `J ∑_{y ∼ x} P_{s_x} s_y` in every layer, `y = x ± e_c`. For side 2 each `y` counts twice. -/
def exchange {p d L M : ℕ} (J : ℝ) (i : Site d L M) (s : Conf p (Site d L M)) : E p :=
  J • proj (s i) (∑ c, (s (i.1 + Pi.single c 1, i.2) + s (i.1 - Pi.single c 1, i.2)))

/-- The drift is nearest-neighbour exchange plus an arbitrary coupling `G` among the spins of one site. -/
def Model.IsExchange {p d L M : ℕ} {W : Type} [MeasurableSpace W] (X : Model p d (Site d L M) W) (J : ℝ)
    (G : Site d L M → Conf p (Site d L M) → W → E p) : Prop :=
  (∀ i s w, X.F i s w = exchange J i s + G i s w) ∧
    ∀ i s s' w, (∀ b, s (i.1, b) = s' (i.1, b)) → G i s w = G i s' w

/-! ## Sequences of lattice systems -/

/-- A sequence of admissible lattice systems, one for every index and every field `h > 0`: sides `Ls i → ∞`, `Ms i`
spins on every site, and the same noise strength `D` throughout. -/
structure LatticeFamily {p d : ℕ} (D : ℝ) (Ls Ms : ℕ → ℕ) [∀ i, NeZero (Ls i)] (W : ℕ → Type)
    [∀ i, MeasurableSpace (W i)] (X : ∀ i, ℝ → Model p d (Site d (Ls i) (Ms i)) (W i)) : Prop where
  side : Tendsto Ls atTop atTop
  layers : ∀ i, 0 < Ms i
  admissible : ∀ i h, 0 < h → (X i h).Admissible
  lattice : ∀ i h, 0 < h → (X i h).IsLattice
  noise : ∀ i h, 0 < h → (X i h).D = D
  field : ∀ i h, 0 < h → (X i h).h = h

/-- `m = lim_{h → 0⁺} liminf_{N → ∞} m_{N,h}` exists and lies in `(0, 1)`. -/
def HasOrder (mN : ℕ → ℝ → ℝ) (m : ℝ) : Prop :=
  0 < m ∧ m < 1 ∧ Tendsto (fun h => liminf (fun i => mN i h) atTop) (𝓝[>] 0) (𝓝 m)

/-- The stiffness is asymptotically at most `g(k)` on the nonzero wavevectors `|k| ≤ Λ` of the Brillouin zone. A
bound `K ≤ g` with `g ≥ 0` for all systems is a special case. -/
def StiffAt {p d : ℕ} {Ls Ms : ℕ → ℕ} [∀ i, NeZero (Ls i)] {W : ℕ → Type} [∀ i, MeasurableSpace (W i)]
    (X : ∀ i, ℝ → Model p d (Site d (Ls i) (Ms i)) (W i)) (Λ : ℝ) (g : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ i in atTop, ∀ (a : Fin (p + 1)) (z : Fin d → ZMod (Ls i)),
    0 < sq (kBZ (Ls i) z) → sq (kBZ (Ls i) z) ≤ Λ ^ 2 →
      (X i h).K a (kBZ (Ls i) z) ≤ (1 + ε) * g (kBZ (Ls i) z)

/-! ## Off-lattice fluids -/

namespace Model

variable {p d : ℕ} {ι W : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace W] (X : Model p d ι W)

/-- The local packing density `D_i(r) = ∑_j ŵ_Λ(r_i - r_j)`. -/
def packing (Λ : ℝ) (i : ι) (w : W) : ℝ := ∑ j, wHat X.Len Λ (fun c => X.pos w i c - X.pos w j c)

/-- The density-weighted orientational dissipation `σ_{s,w_Λ}`. -/
def sigW (Λ : ℝ) : ℝ := 1 / (X.N * X.D) * ∑ i, X.ex fun q => X.packing Λ i q.2 * ‖X.v i q‖ ^ 2

/-- The transverse local density `M̄_Λ^⊥`. -/
def Mperp (Λ : ℝ) : ℝ := 1 / X.N * ∑ i, X.ex fun q => X.packing Λ i q.2 * (1 - q.1 i 0 ^ 2)

/-- Hard cores, `rhc ≥ 0`: for almost every `w`, distinct particles have minimum-image distance at least `rhc`. -/
def HardCore (rhc : ℝ) : Prop := ∀ᵐ w ∂X.base, ∀ i j, i ≠ j → rhc ^ 2 ≤ sq (X.dvec w i j)

end Model

/-- A sequence of admissible off-lattice systems of `Ns i` particles in boxes with real sides `Lb i → ∞`. -/
structure FluidFamily {p d : ℕ} (D : ℝ) (Ns : ℕ → ℕ) (Lb : ℕ → ℝ) (W : ℕ → Type) [∀ i, MeasurableSpace (W i)]
    (X : ∀ i, ℝ → Model p d (Fin (Ns i)) (W i)) : Prop where
  particles : Tendsto Ns atTop atTop
  side : Tendsto Lb atTop atTop
  len : ∀ i h, 0 < h → (X i h).Len = Lb i
  admissible : ∀ i h, 0 < h → (X i h).Admissible
  noise : ∀ i h, 0 < h → (X i h).D = D
  field : ∀ i h, 0 < h → (X i h).h = h

/-- The stiffness of an off-lattice family is asymptotically at most `C |k|²` on the nonzero wavevectors with
`|k| ≤ Λ`. -/
def FluidStiff {p d : ℕ} {Ns : ℕ → ℕ} {W : ℕ → Type} [∀ i, MeasurableSpace (W i)]
    (X : ∀ i, ℝ → Model p d (Fin (Ns i)) (W i)) (Λ C : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ i in atTop, ∀ (a : Fin (p + 1)) (k : Fin d → ℝ),
    IsMode (X i h).Len k → 0 < sq k → sq k ≤ Λ ^ 2 → (X i h).K a k ≤ (1 + ε) * (C * sq k)

end NoneqMW

end

end

section

/-!
# The square lattice with nearest-neighbour dispersion
-/

open MeasureTheory Filter Topology

noncomputable section

namespace NoneqMW

/-- The dispersion `2 (2 - cos k_x - cos k_y)` of the square lattice. -/
def lamSq (k : Fin 2 → ℝ) : ℝ := 2 * (2 - Real.cos (k 0) - Real.cos (k 1))

/-- The Brillouin zone `(-π, π]²`. -/
def zone : Set (Fin 2 → ℝ) := {k | ∀ c, k c ∈ Set.Ioc (-Real.pi) Real.pi}

/-- The optimized bound on the full zone with nearest-neighbour dispersion: the supremum over `s = x_* > 0` of
`(n-1) D s² ((2π)^{-2} ∫_{BZ} 2 (√(λ²/D² + s²) - λ/D)/s² dk - (1 - m²)/((n-1) m²))`, `λ(k) = 2 C_F (2 - cos k_x - cos k_y)`. -/
def sigZ2 (n1 C D m : ℝ) : ℝ :=
  ⨆ s : {s : ℝ // 0 < s}, n1 * D * s.1 ^ 2 *
    (1 / (2 * Real.pi) ^ 2 * (∫ k in zone, wf (C * lamSq k / D) s.1) - (1 - m ^ 2) / (n1 * m ^ 2))

/-- The bound on the disk of radius `Λ`, with one layer. -/
def sigDisk (n1 C D Λ m : ℝ) : ℝ :=
  n1 * C * Λ ^ 4 / (2 * Real.pi) * (1 / (Real.exp (8 * Real.pi * C * (1 - m ^ 2) / (n1 * D * m ^ 2)) - 1))

/-- `α = 4 π C_F (1 - m²)/((n-1) D m²)` -/
def alphaW (n1 C D m : ℝ) : ℝ := 4 * Real.pi * C * (1 - m ^ 2) / (n1 * D * m ^ 2)

/-- The average over all sign patterns. -/
def signAvg {β : Type} [Fintype β] [DecidableEq β] (f : (β → Bool) → ℝ) : ℝ := (∑ ξ, f ξ) / 2 ^ Fintype.card β

end NoneqMW

end

end

section

/-!
# Positions on the torus, positional currents and the information flow

The positions of the particles are points of the torus `(ℝ/Lℤ)ᵈ`. Derivatives in the positions are derivatives along
translations of one coordinate of one particle.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace NoneqMW

/-- Configurations of the positions: one point of the torus `(ℝ/Lℤ)ᵈ` for every particle. -/
abbrev Tor (L : ℝ) (d : ℕ) (ι : Type) : Type := ι → Fin d → AddCircle L

section Torus

variable {L : ℝ} {d : ℕ} {ι : Type}

/-- The point of the torus with the real coordinates `x`. -/
def toTor (x : ι → Fin d → ℝ) : Tor L d ι := fun i c => (x i c : AddCircle L)

/-- Move the coordinate `c` of the particle `i` by `t`. -/
def shiftPos [DecidableEq ι] (i : ι) (c : Fin d) (t : ℝ) (r : Tor L d ι) : Tor L d ι :=
  r + Pi.single i (Pi.single c (t : AddCircle L))

/-- The partial derivative `∂f/∂r_{i,c}`. -/
def dR [DecidableEq ι] (i : ι) (c : Fin d) (f : Tor L d ι → ℝ) (r : Tor L d ι) : ℝ :=
  deriv (fun t : ℝ => f (shiftPos i c t r)) 0

/-- `f` is continuously differentiable of order `n` on the set `Ω` of positions, in the real coordinates. -/
def TorC [Fintype ι] (n : ℕ) (Ω : Set (Tor L d ι)) (f : Tor L d ι → ℝ) : Prop :=
  ∀ x : ι → Fin d → ℝ, toTor x ∈ Ω → ContDiffAt ℝ n (fun y : ι → Fin d → ℝ => f (toTor y)) x

/-- `f` is continuously differentiable of order `n` in the spins and the positions together, for positions in `Ω`. -/
def JointC [Fintype ι] {p : ℕ} (n : ℕ) (Ω : Set (Tor L d ι)) (f : Conf p ι × Tor L d ι → ℝ) : Prop :=
  ∀ (s : Conf p ι) (x : ι → Fin d → ℝ), OnSph s → toTor x ∈ Ω →
    ContDiffAt ℝ n (fun y : Conf p ι × (ι → Fin d → ℝ) => f (fun i => NormedSpace.normalize (y.1 i), toTor y.2)) (s, x)

/-- The squared minimum-image distance of the particles `i` and `j`. -/
def dist2 (r : Tor L d ι) (i j : ι) : ℝ := ∑ c, ‖r i c - r j c‖ ^ 2

/-- The hard-core domain: all distinct particles are farther apart than `rhc`. -/
def hardCoreDomain (rhc : ℝ) : Set (Tor L d ι) := {r | ∀ i j, i ≠ j → rhc ^ 2 < dist2 r i j}

/-- Exactly one pair, `{i, j}`, is in contact. -/
def SingleContact (rhc : ℝ) (r : Tor L d ι) (i j : ι) : Prop :=
  i ≠ j ∧ dist2 r i j = rhc ^ 2 ∧
    ∀ i' j', i' ≠ j' → ¬(i' = i ∧ j' = j) → ¬(i' = j ∧ j' = i) → rhc ^ 2 < dist2 r i' j'

/-- The representative in `(-L/2, L/2]` of a point of the circle `ℝ/Lℤ`. -/
def rep [Fact (0 < L)] (x : AddCircle L) : ℝ := (AddCircle.equivIoc L (-(L / 2)) x : ℝ)

/-- The component of a positional current along the normal direction `(d_{ij}, -d_{ij})` of the pair `(i, j)`, up to
the positive factor `√2 |d_{ij}|`. -/
def normalPart [Fact (0 < L)] (r : Tor L d ι) (i j : ι) (U : ι → Fin d → ℝ) : ℝ :=
  ∑ c, rep (r i c - r j c) * (U i c - U j c)

end Torus

namespace Model

variable {L : ℝ} [Fact (0 < L)] {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The marginal density `p_r = ∫ π dθ` of the positions. -/
def pr (X : Model 0 d ι (Tor L d ι)) (r : Tor L d ι) : ℝ := ∫ s, X.dens s r ∂(sphPi 0 ι)

/-- The marginal density `p_θ = ∫ π dr` of the angles. -/
def pth (X : Model 0 d ι (Tor L d ι)) (s : Conf 0 ι) : ℝ := ∫ r, X.dens s r ∂X.base

/-- The marginal positional current `∫ J^r dθ`. -/
def Jbar (Jr : ι → Fin d → Conf 0 ι × Tor L d ι → ℝ) (i : ι) (c : Fin d) (r : Tor L d ι) : ℝ :=
  ∫ s, Jr i c (s, r) ∂(sphPi 0 ι)

/-- A stationary state of a coupled fluid of angles and positions in the position domain `Ω`, with positional
probability current `Jr`: joint smoothness, the stationary equation `∑_j ∂_{θ_j} J_j^θ + ∇_r · J^r = 0`, and the
integrability conditions on `J^r · ∇_r ln π`, `(ln π) ∇_r · J^r` and `J̄^r · ∇_r ln p_r`. `Jr` is any such field. -/
structure StationaryFluid (X : Model 0 d ι (Tor L d ι)) (Ω : Set (Tor L d ι))
    (Jr : ι → Fin d → Conf 0 ι × Tor L d ι → ℝ) : Prop where
  admissible : X.Admissible
  base_eq : X.base = (volume : Measure (Tor L d ι)).restrict Ω
  dens_smooth : JointC 2 Ω fun q => X.dens q.1 q.2
  current_smooth : ∀ i c, JointC 1 Ω (Jr i c)
  stationary : ∀ s r, OnSph s → r ∈ Ω →
    ∑ j, Lk j 0 (fun s' => ⟪kill 0 (s' j), X.J j (s', r)⟫) s + ∑ i, ∑ c, dR i c (fun r' => Jr i c (s, r')) r = 0
  int_grad : Integrable (fun q : Conf 0 ι × Tor L d ι =>
    ∑ i, ∑ c, Jr i c q * dR i c (fun r => Real.log (X.dens q.1 r)) q.2) X.ref
  int_div : Integrable (fun q : Conf 0 ι × Tor L d ι =>
    Real.log (X.dens q.1 q.2) * ∑ i, ∑ c, dR i c (fun r => Jr i c (q.1, r)) q.2) X.ref
  int_marginal : Integrable (fun r => ∑ i, ∑ c, Jbar Jr i c r * dR i c (fun r' => Real.log (X.pr r')) r) X.base

/-- The information flow `İ_{r→θ} = N⁻¹ ∫ J^r · ∇_r ln π dθ dr`. -/
def Idot (X : Model 0 d ι (Tor L d ι)) (Jr : ι → Fin d → Conf 0 ι × Tor L d ι → ℝ) : ℝ :=
  1 / X.N * ∫ q, ∑ i, ∑ c, Jr i c q * dR i c (fun r => Real.log (X.dens q.1 r)) q.2 ∂X.ref

/-- The angular medium entropy production rate `ṡ_θ = (ND)⁻¹ ∑_j 𝔼 [(F_j - h sin θ_j) v_j]`, written
through the current. The paper writes it with the Stratonovich product `(F_j - h sin θ_j) ∘ dθ_j/dt`. Here
`sin θ_j` is the second component of `s_j`. -/
def sdotTheta (X : Model 0 d ι (Tor L d ι)) : ℝ :=
  1 / (X.N * X.D) * ∑ j, X.ex fun q => (X.drift 0 j q - X.h * q.1 j (Fin.succ 0)) * X.vel 0 j q

end Model

/-! ## Fixed lattices -/

/-- The stationary equation `∑_j ∂_{θ_j} J_j^θ = 0` at every fixed `w`, for `n = 2`. `IsLattice` is a separate condition. -/
def Model.LatticeStationary {d : ℕ} {ι W : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace W]
    (X : Model 0 d ι W) : Prop :=
  ∀ w s, OnSph s → ∑ j, Lk j 0 (fun s' => ⟪kill 0 (s' j), X.J j (s', w)⟫) s = 0

/-- The spatial Fourier sum over the spins of one layer. -/
def Model.fourLayer {p d L M : ℕ} [NeZero L] {W : Type} [MeasurableSpace W] (X : Model p d (Site d L M) W) (b : Fin M)
    (g : Site d L M → Conf p (Site d L M) × W → ℝ) (k : Fin d → ℝ) (q : Conf p (Site d L M) × W) : ℂ :=
  ((√((L : ℝ) ^ d))⁻¹ : ℝ) *
    ∑ x : Fin d → ZMod L, Complex.exp (Complex.I * (∑ c, k c * X.pos q.2 (x, b) c : ℝ)) * (g (x, b) q : ℂ)

/-- The stabilization power of the mode `k` in the layer `b`. -/
def Model.PLayer {d L M : ℕ} [NeZero L] {W : Type} [MeasurableSpace W] (X : Model 0 d (Site d L M) W) (b : Fin M)
    (k : Fin d → ℝ) : ℝ :=
  -(X.ex fun q => X.fourLayer b (X.vel 0) k q * X.fourLayer b (X.score 0) (-k) q).re

end NoneqMW

end

end

section

/-!
# Linear Gaussian systems with two modes, and the two-layer nonreciprocal XY lattice

Definitions for the theorem on the factor `4` and on the Goldstone enhancement. Vectors of the plane are functions
`Fin 2 → ℝ`; coordinate `0` is `φ` and coordinate `1` is `ψ`.
-/

open MeasureTheory Matrix

noncomputable section

namespace NoneqMW

/-! ## The stationary Fokker-Planck equation of a linear system -/

/-- The centred Gaussian density with covariance matrix `Q`. -/
def gaussDens (Q : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (2 * Real.pi * √Q.det)⁻¹ * Real.exp (-(x ⬝ᵥ Q⁻¹ *ᵥ x) / 2)

/-- The partial derivative in coordinate `i`. -/
def pd (i : Fin 2) (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ := fderiv ℝ f x (Pi.single i 1)

/-- The probability current of `dx = -B x dt + diag(√(2 T₀), √(2 T₁)) dW` in the state with density `ρ`. -/
def linCurrent (B : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 2 → ℝ) (ρ : (Fin 2 → ℝ) → ℝ) (i : Fin 2)
    (x : Fin 2 → ℝ) : ℝ :=
  -(B *ᵥ x) i * ρ x - T i * pd i ρ x

/-- `ρ` solves the stationary Fokker-Planck equation of the linear system. -/
def LinStationary (B : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 2 → ℝ) (ρ : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∀ x, ∑ i, pd i (linCurrent B T ρ i) x = 0

/-- `Q` is the covariance matrix of a nondegenerate centred Gaussian stationary state of the linear system. -/
def IsGaussStationary (B : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 2 → ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  Q.PosDef ∧ LinStationary B T (gaussDens Q)

/-- The variance `S_v = 𝔼 [v_φ²]` of the current velocity `v_φ = J_φ / ρ` of the first mode. -/
def Sv2 (B : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 2 → ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∫ x, (linCurrent B T (gaussDens Q) 0 x / gaussDens Q x) ^ 2 * gaussDens Q x

/-- The drift matrix of the two-mode system `dφ = (-a φ + g ψ) dt + …`, `dψ = (-e φ - b ψ) dt + …`. -/
def twoModeB (a g e b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, -g; e, b]

/-- For `a, D > 0`, `0 < χ < D/a`: the least current variance that Cramér-Rao and the quadratic bound allow at `χ`. -/
def SvBound (a D χ : ℝ) : ℝ := D ^ 2 * (1 / √χ - a / D * √χ) ^ 2

/-! ## Two coupled XY layers -/

/-- The drift of two aligned XY layers on `(ℤ/Lℤ)ᵈ` with exchange `J`, reciprocal coupling `γ` between the layers
and nonreciprocal coupling `±α`. Layer `0` feels `γ + α`, layer `1` feels `γ - α`. -/
def nrxyDrift {d L : ℕ} (J γ α : ℝ) (θ : (Fin d → ZMod L) × Fin 2 → ℝ) (j : (Fin d → ZMod L) × Fin 2) : ℝ :=
  -J * ∑ c, (Real.sin (θ j - θ (j.1 + Pi.single c 1, j.2)) + Real.sin (θ j - θ (j.1 - Pi.single c 1, j.2)))
    - (γ + if j.2 = 0 then α else -α) * Real.sin (θ j - θ (j.1, 1 - j.2))

/-- The Fourier modes `L^{-d/2} ∑_x e^{i k · x} (u (x, 0) ± u (x, 1)) / √2` of the symmetric (`0`) and antisymmetric (`1`)
combination of the two layers. -/
def layerMode {d L : ℕ} [NeZero L] (u : (Fin d → ZMod L) × Fin 2 → ℝ) (k : Fin d → ℝ) (i : Fin 2) : ℂ :=
  ((√((L : ℝ) ^ d))⁻¹ : ℝ) * ∑ x : Fin d → ZMod L, Complex.exp (Complex.I * (∑ c, k c * ((x c).val : ℝ) : ℝ)) *
    (((u (x, 0) + if i = 0 then u (x, 1) else -u (x, 1)) / √2 : ℝ) : ℂ)

/-- The dispersion `λ_k = 2 J ∑_c (1 - cos k_c)` of one layer. -/
def lamXY {d : ℕ} (J : ℝ) (k : Fin d → ℝ) : ℝ := 2 * J * ∑ c, (1 - Real.cos (k c))

/-- The drift matrix of the pair of modes with dispersion `l`. -/
def nrxyB (l γ α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![l, 2 * α; 0, l + 2 * γ]

end NoneqMW

end

end
