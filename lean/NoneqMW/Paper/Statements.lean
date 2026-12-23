-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Defs
public import NoneqMW.Theorems.Thm31
public import NoneqMW.Theorems.Stiffness
public import NoneqMW.Proofs.WaterFilling
public import NoneqMW.Theorems.Thm33
public import NoneqMW.Analysis.ClosedTwo
public import NoneqMW.Analysis.ClosedOne
public import NoneqMW.Analysis.Kernel
public import NoneqMW.Theorems.Fluid
public import NoneqMW.Theorems.Remarks
public import NoneqMW.Theorems.Cor34
public import NoneqMW.Theorems.Supplement
public import NoneqMW.Analysis.Watson
public import NoneqMW.Theorems.Decimals
public import NoneqMW.Theorems.Thm36Lattice
public import NoneqMW.Theorems.Thm36Fluid
public import NoneqMW.Theorems.Thm37
public import NoneqMW.Theorems.Witness

/-!
# The theorems of the paper

Every statement refers to the definitions in `NoneqMW/Defs.lean`. The number `n` of spin components is `p + 2`.
All systems are admissible (`Model.Admissible`). The theorems on stationary states (Theorem 3.6) also ask for a density
that is twice continuously differentiable.
-/

@[expose] public section

open MeasureTheory Filter Topology Matrix
open scoped RealInnerProductSpace ENNReal

noncomputable section

set_option linter.unusedVariables false

namespace NoneqMW

section Thm31

open Model

section Model

variable {p d : ℕ} {ι W : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace W] {X : Model p d ι W}

/-- **Theorem 3.1(1).** For N >= 1 spins, D S = F^(h) - V at every configuration of unit spins. -/
theorem theorem_3_1_1 [Nonempty ι] (hX : X.Admissible) (a : Fin (p + 1)) (k : Fin d → ℝ)
    (q : Conf p ι × W) (hq : OnSph q.1) : (X.D : ℂ) * X.S a k q = X.Fh a k q - X.V a k q :=
  Model.score_drift_current hX a k q hq

/-- **Theorem 3.1(2).** For N >= 1, m^2 <= chi I at every real wavevector for every sign of m, and both consequences. -/
theorem theorem_3_1_2 [Nonempty ι] (hX : X.Admissible) (a : Fin (p + 1)) (k : Fin d → ℝ) :
    X.mag ^ 2 ≤ X.chi a k * X.I a k ∧ (X.I a k = 0 → X.mag = 0) ∧
      (0 < X.I a k → X.mag ^ 2 / X.I a k ≤ X.chi a k) :=
  Model.cramer_rao hX a k

/-- **Theorem 3.1(3), identity.** For N >= 1, D I = K + h m + P at every wavevector of the box. -/
theorem theorem_3_1_3_identity [Nonempty ι] (hX : X.Admissible) (a : Fin (p + 1)) (k : Fin d → ℝ) (hk : IsMode X.Len k) :
    X.D * X.I a k = X.K a k + X.h * X.mag + X.P a k :=
  Model.fisher_identity hX a k hk

/-- **Theorem 3.1(3), quadratic bound.** For N >= 1, at every wavevector of the box: the bound for I with any
  Kbar >= max(K, 0). The radicand is nonnegative. -/
theorem theorem_3_1_3_bound [Nonempty ι] (hX : X.Admissible) (a : Fin (p + 1)) (k : Fin d → ℝ) (hk : IsMode X.Len k)
    (Kbar : ℝ) (hK : max (X.K a k) 0 ≤ Kbar) :
    0 ≤ X.Sv a k / (4 * X.D ^ 2) + (Kbar + X.h * X.mag) / X.D ∧
      X.I a k ≤ (√(X.Sv a k) / (2 * X.D) + √(X.Sv a k / (4 * X.D ^ 2) + (Kbar + X.h * X.mag) / X.D)) ^ 2 :=
  Model.quad_I hX a k hk Kbar hK

/-- **Theorem 3.1(4).** The Killing-field norm identity and its bound. -/
theorem theorem_3_1_4 (s v : E p) (hs : ‖s‖ = 1) (hv : ⟪s, v⟫ = 0) :
    ∑ a, ⟪kill a s, v⟫ ^ 2 = s 0 ^ 2 * ‖v‖ ^ 2 + v 0 ^ 2 ∧ s 0 ^ 2 * ‖v‖ ^ 2 + v 0 ^ 2 ≤ ‖v‖ ^ 2 :=
  Model.killing_norm s v hs hv

/-- **Theorem 3.1(5), n = 3.** For n = 3 there are a unit spin and a unit tangent velocity that all Killing projections
  miss. -/
theorem theorem_3_1_5_strict : ∃ s v : E 1, ‖s‖ = 1 ∧ ⟪s, v⟫ = 0 ∧ ∑ a, ⟪kill a s, v⟫ ^ 2 = 0 ∧ ‖v‖ = 1 :=
  Model.killing_strict

end Model

section Lattice

variable {p d L M : ℕ} [NeZero L] {W : Type} [MeasurableSpace W] {X : Model p d (Site d L M) W}

/-- **Theorem 3.1(5), Brillouin zone.** Every reciprocal-lattice wavevector 2 pi z/L in (-pi, pi]^d has exactly one
  representative. -/
theorem theorem_3_1_5_zone : Set.BijOn (kBZ (d := d) L) Set.univ
    {k | IsMode L k ∧ ∀ c, k c ∈ Set.Ioc (-Real.pi) Real.pi} :=
  kBZ_bijOn

/-- **Theorem 3.1(5), susceptibility.** First Parseval inequality with M >= 1 spins on a site. -/
theorem theorem_3_1_5_chi (hX : X.Admissible) (hL : X.IsLattice) (hM : 0 < M) :
    1 / (L : ℝ) ^ d * ∑ a, ∑ z : Fin d → ZMod L with z ≠ 0, X.chi a (kBZ L z) ≤ M * (1 - X.mag ^ 2) :=
  parseval_chi hX hL hM

/-- **Theorem 3.1(5), current spectrum.** Second Parseval inequality with sigma_fluct, for M >= 1 spins on a site. -/
theorem theorem_3_1_5_Sv (hX : X.Admissible) (hL : X.IsLattice) (hM : 0 < M) :
    1 / ((L : ℝ) ^ d * X.D) * ∑ a, ∑ z : Fin d → ZMod L with z ≠ 0, X.Sv a (kBZ L z) ≤ M * X.sigFluct :=
  parseval_Sv hX hL hM

/-- **Theorem 3.1(5), O(2) with one layer.** sigma_fluct is the expected spatial variance of the angular velocities
  divided by D, and it equals the normalized sum of the spectrum over k != 0. -/
theorem theorem_3_1_5_one_layer {X : Model 0 d (Site d L 1) W} (hX : X.Admissible) (hL : X.IsLattice) :
    X.sigFluct = 1 / (X.N * X.D) * ∑ j, X.ex (fun q => (X.vel 0 j q - X.vbar 0 q) ^ 2) ∧
      1 / ((L : ℝ) ^ d * X.D) * ∑ z : Fin d → ZMod L with z ≠ 0, X.Sv 0 (kBZ L z) = X.sigFluct :=
  sigFluct_one_layer hX hL

/-- **Theorem 3.1(5), uniform rotation.** For n = 2 and one layer: if all spins have the same angular velocity almost
  surely, then sigma_fluct = 0. -/
theorem theorem_3_1_5_uniform {X : Model 0 d (Site d L 1) W} (hX : X.Admissible) (hL : X.IsLattice)
    (Ω : Conf 0 (Site d L 1) × W → ℝ) (hv : ∀ j, ∀ᵐ q ∂X.law, X.vel 0 j q = Ω q) : X.sigFluct = 0 :=
  sigFluct_uniform hX hL Ω hv

/-- **Theorem 3.1(5), two layers.** For n = 2 and two layers with the constant angular velocities Omega and -Omega: zero
  spectrum at every k != 0 of the zone, and sigma_fluct = Omega^2/D. -/
theorem theorem_3_1_5_two_layers {X : Model 0 d (Site d L 2) W} (hX : X.Admissible) (hL : X.IsLattice) (Ω : ℝ)
    (hv : ∀ j : Site d L 2, ∀ᵐ q ∂X.law, X.vel 0 j q = if j.2 = 0 then Ω else -Ω) :
    (∀ z : Fin d → ZMod L, z ≠ 0 → X.Sv 0 (kBZ L z) = 0) ∧ X.sigFluct = Ω ^ 2 / X.D :=
  sigFluct_two_layers hX hL Ω hv

end Lattice

end Thm31

section Stiffness

open Model

section General

variable {p d : ℕ} {ι W : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace W] {X : Model p d ι W}

/-- **Theorem 3.1(3), stiffness.** For N >= 1 and d >= 1, K <= abs(K) <= C_avg k^2 and C_avg <= C_sharp. -/
theorem theorem_3_1_3_stiffness [Nonempty ι] (hd : 0 < d) (hX : X.Admissible) (a : Fin (p + 1)) (k : Fin d → ℝ) :
    X.K a k ≤ |X.K a k| ∧ |X.K a k| ≤ X.CFavg * sq k ∧ ENNReal.ofReal X.CFavg ≤ X.CFsharp :=
  Model.stiffness hX a k

end General

section Exchange

variable {p d L M : ℕ} [NeZero L] {W : Type} [MeasurableSpace W] {X : Model p d (Site d L M) W}

/-- **Theorem 3.1(3), exchange.** On a lattice with side L >= 2, C_sharp = abs(J) for nearest-neighbour exchange with
  arbitrary on-site couplings, which drop out of K. -/
theorem theorem_3_1_3_exchange (hX : X.Admissible) (hL : X.IsLattice) (hL2 : 2 ≤ L) (hd : 0 < d) (hM : 0 < M)
    (J : ℝ) (G : Site d L M → Conf p (Site d L M) → W → E p) (hG : X.IsExchange J G) :
    X.CFsharp = ENNReal.ofReal |J| ∧
      ∀ a k, X.K a k = ({ X with F := fun i s _ => exchange J i s } : Model p d (Site d L M) W).K a k :=
  exchange_stiffness hX hL hL2 hd hM J G hG

end Exchange

section Families

variable {p : ℕ} {D : ℝ}

/-- **Theorem 3.3, uniform stiffness hypothesis.** A uniform bound K <= g with g >= 0 gives the stiffness hypothesis
  used below. -/
theorem theorem_3_3_uniform {d : ℕ} {Ls Ms : ℕ → ℕ} [∀ i, NeZero (Ls i)] {W : ℕ → Type} [∀ i, MeasurableSpace (W i)]
    {X : ∀ i, ℝ → Model p d (Site d (Ls i) (Ms i)) (W i)} {Λ : ℝ} {g : (Fin d → ℝ) → ℝ}
    (hg : ∀ k, 0 < sq k → sq k ≤ Λ ^ 2 → 0 ≤ g k)
    (hK : ∀ i h, 0 < h → ∀ (a : Fin (p + 1)) (z : Fin d → ZMod (Ls i)), 0 < sq (kBZ (Ls i) z) →
      sq (kBZ (Ls i) z) ≤ Λ ^ 2 → (X i h).K a (kBZ (Ls i) z) ≤ g (kBZ (Ls i) z)) : StiffAt X Λ g :=
  stiffAt_of_le hg hK

/-- **Theorem 3.3, limsup stiffness hypothesis.** If the iterated limsup of sup K/k^2 over a lattice family is at most
  a number C_F > 0, the stiffness hypothesis used below holds with C_F k^2. -/
theorem theorem_3_3_limsup {d : ℕ} {D : ℝ} {Ls Ms : ℕ → ℕ} [∀ i, NeZero (Ls i)] {W : ℕ → Type} [∀ i, MeasurableSpace (W i)]
    {X : ∀ i, ℝ → Model p d (Site d (Ls i) (Ms i)) (W i)} (hX : LatticeFamily D Ls Ms W X) {CF Λ : ℝ} (hCF : 0 < CF)
    (hK : limsup (fun h => limsup (fun i => ⨆ a : Fin (p + 1),
      ⨆ z : {z : Fin d → ZMod (Ls i) // 0 < sq (kBZ (Ls i) z) ∧ sq (kBZ (Ls i) z) ≤ Λ ^ 2},
        (((X i h).K a (kBZ (Ls i) z.1) / sq (kBZ (Ls i) z.1) : ℝ) : EReal)) atTop) (𝓝[>] (0 : ℝ)) ≤ (CF : EReal)) :
    StiffAt X Λ fun k => CF * sq k :=
  stiffAt_of_limsup hCF hK

/-- **Theorem 3.3, stiffness from C_avg.** If the iterated limsup of C_avg is at most a number C_F > 0, the stiffness
  hypothesis used below holds with C_F k^2. -/
theorem theorem_3_3_CFavg {d : ℕ} {Ls Ms : ℕ → ℕ} [∀ i, NeZero (Ls i)] {W : ℕ → Type}
    [∀ i, MeasurableSpace (W i)] {X : ∀ i, ℝ → Model p d (Site d (Ls i) (Ms i)) (W i)} (hX : LatticeFamily D Ls Ms W X)
    {CF Λ : ℝ} (hCF : 0 < CF) (hK : sigLim (fun i h => (X i h).CFavg) ≤ CF) : StiffAt X Λ fun k => CF * sq k :=
  stiffAt_of_CFavg hX hCF hK

/-- **Theorem 3.3(4), stiffness from C_avg.** If the iterated limsup of C_avg is at most a number C_F > 0, the stiffness
  hypothesis for fluids holds with C_F. -/
theorem theorem_3_3_4_CFavg {d : ℕ} {Ns : ℕ → ℕ} {Lb : ℕ → ℝ} {W : ℕ → Type} [∀ i, MeasurableSpace (W i)]
    {X : ∀ i, ℝ → Model p d (Fin (Ns i)) (W i)} (hX : FluidFamily D Ns Lb W X) {CF Λ : ℝ} (hCF : 0 < CF)
    (hK : sigLim (fun i h => (X i h).CFavg) ≤ CF) : FluidStiff X Λ CF :=
  fluidStiff_of_CFavg hX hCF hK

/-- **Theorem 3.3(3), decay.** In one dimension with one layer, decay of the angular derivatives with exponent nu in [2,
  3) gives the power-law stiffness. -/
theorem theorem_3_3_3_decay {ν c0 : ℝ} (hν : 2 ≤ ν) (hν' : ν < 3) (hc : 0 < c0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (W : Type) [MeasurableSpace W] (X : Model p 1 (Site 1 L 1) W),
      X.Admissible → X.IsLattice →
      (∀ a i j q, OnSph q.1 → i ≠ j → |X.dF a i j q| ≤ c0 * √(sq (X.dvec q.2 i j)) ^ (-ν)) →
      ∀ a k, X.K a k ≤ C * √(sq k) ^ (ν - 1) :=
  decay_stiffness_power hν hν' hc

/-- **Theorem 3.3(3), decay at nu = d + 2.** In one and two dimensions with one layer, decay of the angular derivatives
  with exponent d + 2 gives the logarithmic stiffness. -/
theorem theorem_3_3_3_decay_log {d : ℕ} (hd : d = 1 ∨ d = 2) {c0 Λ : ℝ} (hc : 0 < c0) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (W : Type) [MeasurableSpace W] (X : Model p d (Site d L 1) W),
      X.Admissible → X.IsLattice →
      (∀ a i j q, OnSph q.1 → i ≠ j → |X.dF a i j q| ≤ c0 * √(sq (X.dvec q.2 i j)) ^ (-((d : ℝ) + 2))) →
      ∀ a k, 0 < sq k → sq k ≤ Λ ^ 2 → X.K a k ≤ C * sq k * Real.log (Real.exp 1 * Λ / √(sq k)) :=
  decay_stiffness_log hd hc hΛ

end Families

end Stiffness

section WaterFilling

open Model

/-- **Lemma 3.2.** The water-filling inequality and its case of equality. -/
theorem lemma_3_2 {x s y : ℝ} (hx : 0 < x) (hs : 0 ≤ s) (hy : 0 < y) :
    2 / y ^ 2 * (√(x ^ 2 + y ^ 2) - x) ≤ 1 / (√s + √(s + x)) ^ 2 + 4 / y ^ 2 * s ∧
      (1 / (√s + √(s + x)) ^ 2 + 4 / y ^ 2 * s = 2 / y ^ 2 * (√(x ^ 2 + y ^ 2) - x) ↔
        s = (√(x ^ 2 + y ^ 2) - x) ^ 2 / (4 * √(x ^ 2 + y ^ 2))) :=
  waterfill hx hs hy

variable {p d : ℕ} {ι W : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace W] {X : Model p d ι W}

end WaterFilling

section Thm33

open Model

section Lattice

variable {p : ℕ} {D : ℝ} {Ls Ms : ℕ → ℕ} [∀ i, NeZero (Ls i)] {W : ℕ → Type} [∀ i, MeasurableSpace (W i)]

/-- **Theorem 3.3(1).** The two-dimensional bound for M layers. -/
theorem theorem_3_3_1 {M : ℕ} {X : ∀ i, ℝ → Model p 2 (Site 2 (Ls i) M) (W i)} (hX : LatticeFamily D Ls (fun _ => M) W X)
    {m CF Λ : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hCF : 0 < CF) (hΛ : 0 < Λ) (hΛ' : Λ ≤ Real.pi)
    (hK : StiffAt X Λ fun k => CF * sq k) :
    (((p + 1) * CF * Λ ^ 4 / (2 * Real.pi * M) *
      (1 / (Real.exp (8 * Real.pi * M * CF * (1 - m ^ 2) / ((p + 1) * D * m ^ 2)) - 1)) : ℝ) : EReal) ≤
      sigLim fun i h => (X i h).sigFluct :=
  bound_two hX hm hCF hΛ hΛ' hK

/-- **Theorem 3.3(1), inverted.** Under the hypotheses of Theorem 3.3(1) (two dimensions, M layers, order m in (0, 1),
  stiffness at most C_F k^2): if the limiting dissipation is a finite number sigma, then sigma > 0 and m^2 has the
  logarithmic upper bound. -/
theorem theorem_3_3_1_inverse {M : ℕ} {X : ∀ i, ℝ → Model p 2 (Site 2 (Ls i) M) (W i)} (hX : LatticeFamily D Ls (fun _ => M) W X)
    {m CF Λ σ : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hCF : 0 < CF) (hΛ : 0 < Λ) (hΛ' : Λ ≤ Real.pi)
    (hK : StiffAt X Λ fun k => CF * sq k) (hσ : sigLim (fun i h => (X i h).sigFluct) = σ) :
    0 < σ ∧ m ^ 2 ≤ (1 + (p + 1) * D / (8 * Real.pi * M * CF) *
      Real.log (1 + (p + 1) * CF * Λ ^ 4 / (2 * Real.pi * M * σ)))⁻¹ :=
  order_le hX hm hCF hΛ hΛ' hK hσ

/-- **Theorem 3.3(2), family.** The inequality with c1(U) for every x_* > 0. -/
theorem theorem_3_3_2_family {M : ℕ} {X : ∀ i, ℝ → Model p 1 (Site 1 (Ls i) M) (W i)}
    (hX : LatticeFamily D Ls (fun _ => M) W X) {m CF Λ : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hCF : 0 < CF)
    (hΛ : 0 < Λ) (hΛ' : Λ ≤ Real.pi) (hK : StiffAt X Λ fun k => CF * sq k) {σ : ℝ}
    (hσ : sigLim (fun i h => (X i h).sigFluct) = σ) (s : ℝ) (hs : 0 < s) :
    1 / Real.pi * √(D / CF) * (c1 (Λ * √(CF / (D * s))) / √s) ≤
      M * (1 - m ^ 2) / ((p + 1) * m ^ 2) + M * σ / ((p + 1) * D * s ^ 2) :=
  bound_one_family hX hm hCF hΛ hΛ' hK hσ s hs

/-- **Theorem 3.3(2).** The one-dimensional bound for M layers with the exact cutoff. -/
theorem theorem_3_3_2 {M : ℕ} {X : ∀ i, ℝ → Model p 1 (Site 1 (Ls i) M) (W i)} (hX : LatticeFamily D Ls (fun _ => M) W X)
    {m CF Λ : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hCF : 0 < CF) (hΛ : 0 < Λ) (hΛ' : Λ ≤ Real.pi)
    (hK : StiffAt X Λ fun k => CF * sq k) :
    ((27 * c1inf ^ 4 / (256 * Real.pi ^ 4 * M ^ 4) * (D ^ 3 / CF ^ 2) *
      ((p + 1) / ((1 - m ^ 2) / ((p + 1) * m ^ 2) + D / (Real.pi * M * CF * Λ)) ^ 3) : ℝ) : EReal) ≤
      sigLim fun i h => (X i h).sigFluct :=
  bound_one hX hm hCF hΛ hΛ' hK

/-- **Theorem 3.3(3), nu in (2, 3).** The power-law bound in one dimension with one layer, for stiffness at most C
  k^gamma with 1 < gamma < 2. -/
theorem theorem_3_3_3_power {X : ∀ i, ℝ → Model p 1 (Site 1 (Ls i) 1) (W i)} (hX : LatticeFamily D Ls (fun _ => 1) W X)
    {m C Λ γ : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hC : 0 < C) (hΛ : 0 < Λ) (hΛ' : Λ ≤ Real.pi)
    (hγ : 1 < γ) (hγ' : γ < 2) (hK : StiffAt X Λ fun k => C * √(sq k) ^ γ) :
    (((p + 1) * D * ((γ - 1) * (γ + 1) ^ ((γ + 1) / (γ - 1)) / (2 * γ) ^ (2 * γ / (γ - 1))) *
      (Igam γ / Real.pi) ^ (2 * γ / (γ - 1)) * (D / C) ^ (2 / (γ - 1)) *
      ((1 - m ^ 2) / ((p + 1) * m ^ 2) + D / (Real.pi * (γ - 1) * C * Λ ^ (γ - 1))) ^ (-((γ + 1) / (γ - 1))) : ℝ) :
        EReal) ≤ sigLim fun i h => (X i h).sigFluct :=
  bound_power hX hm hC hΛ hΛ' hγ hγ' hK

/-- **Theorem 3.3(3), nu = 2.** The marginal bound in one dimension with one layer, for stiffness at most C k. -/
theorem theorem_3_3_3_linear {X : ∀ i, ℝ → Model p 1 (Site 1 (Ls i) 1) (W i)} (hX : LatticeFamily D Ls (fun _ => 1) W X)
    {m C Λ : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hC : 0 < C) (hΛ : 0 < Λ) (hΛ' : Λ ≤ Real.pi)
    (hK : StiffAt X Λ fun k => C * √(sq k)) :
    ((2 * (p + 1) * C * Λ ^ 2 / Real.pi *
      (1 / (Real.exp (2 * Real.pi * C * (1 - m ^ 2) / ((p + 1) * D * m ^ 2)) - 1)) : ℝ) : EReal) ≤
      sigLim fun i h => (X i h).sigFluct :=
  bound_one_linear hX hm hC hΛ hΛ' hK

/-- **Theorem 3.3(3), (d, nu) = (2, 4).** The double-exponential bound in two dimensions with one layer, for the
  logarithmic stiffness. It is strictly positive, and 0 < k_0 < Lambda. -/
theorem theorem_3_3_3_log_two {X : ∀ i, ℝ → Model p 2 (Site 2 (Ls i) 1) (W i)} (hX : LatticeFamily D Ls (fun _ => 1) W X)
    {m C Λ : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hC : 0 < C) (hΛ : 0 < Λ) (hΛ' : Λ ≤ Real.pi)
    (hK : StiffAt X Λ fun k => C * sq k * Real.log (Real.exp 1 * Λ / √(sq k))) :
    let k0 := Real.exp 1 * Λ *
      Real.exp (-Real.exp (4 * Real.pi * √2 * C * (1 - m ^ 2) / ((p + 1) * D * m ^ 2)))
    0 < k0 ∧ k0 < Λ ∧ 0 < (1 - m ^ 2) / m ^ 2 * D * xlog C D Λ k0 ^ 2 ∧
      (((1 - m ^ 2) / m ^ 2 * D * xlog C D Λ k0 ^ 2 : ℝ) : EReal) ≤ sigLim fun i h => (X i h).sigFluct :=
  bound_two_log hX hm hC hΛ hΛ' hK

/-- **Theorem 3.3(3), (d, nu) = (1, 3).** The log-corrected algebraic bound in one dimension with one layer, for the
  logarithmic stiffness and every delta in (0, 1). It is strictly positive. -/
theorem theorem_3_3_3_log_one {X : ∀ i, ℝ → Model p 1 (Site 1 (Ls i) 1) (W i)} (hX : LatticeFamily D Ls (fun _ => 1) W X)
    {m C Λ δ : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hC : 0 < C) (hΛ : 0 < Λ) (hΛ' : Λ ≤ Real.pi)
    (hδ : 0 < δ) (hδ' : δ < 1) (hK : StiffAt X Λ fun k => C * sq k * Real.log (Real.exp 1 * Λ / √(sq k))) :
    let γ := 2 - δ
    let Cν := C * (Real.exp 1 * Λ) ^ δ / δ
    let b : ℝ := (p + 1) * D * ((γ - 1) * (γ + 1) ^ ((γ + 1) / (γ - 1)) / (2 * γ) ^ (2 * γ / (γ - 1))) *
      (Igam γ / Real.pi) ^ (2 * γ / (γ - 1)) * (D / Cν) ^ (2 / (γ - 1)) *
      ((1 - m ^ 2) / ((p + 1) * m ^ 2) + D / (Real.pi * (γ - 1) * Cν * Λ ^ (γ - 1))) ^ (-((γ + 1) / (γ - 1)))
    0 < b ∧ (b : EReal) ≤ sigLim fun i h => (X i h).sigFluct :=
  bound_one_log hX hm hC hΛ hΛ' hδ hδ' hK

/-- **Theorem 3.5.** In one and two dimensions there is no spontaneous order if K <= C_F k^2 and S_v <= C_v k^2 for
  small k, uniformly in the system, and the number of layers is bounded. -/
theorem theorem_3_5 {d : ℕ} (hd : d = 1 ∨ d = 2) {X : ∀ i, ℝ → Model p d (Site d (Ls i) (Ms i)) (W i)}
    (hX : LatticeFamily D Ls Ms W X) (Mbar : ℕ) (hM : ∀ i, Ms i ≤ Mbar) {CF Cv Λ : ℝ} (hΛ : 0 < Λ) (hΛ' : Λ ≤ Real.pi)
    (hyp : ∀ i h, 0 < h → ∀ (a : Fin (p + 1)) (z : Fin d → ZMod (Ls i)),
      0 < sq (kBZ (Ls i) z) → sq (kBZ (Ls i) z) ≤ Λ ^ 2 →
        (X i h).K a (kBZ (Ls i) z) ≤ CF * sq (kBZ (Ls i) z) ∧
        (X i h).Sv a (kBZ (Ls i) z) ≤ Cv * sq (kBZ (Ls i) z)) :
    limsup (fun h => limsup (fun i => |(X i h).mag|) atTop) (𝓝[>] (0 : ℝ)) = 0 :=
  no_go hd hX Mbar hM hΛ hΛ' hyp

/-- **Theorem 3.5, bond currents.** If the projected velocities are lattice divergences of finitely many scalar bond
  currents with bounded spectrum, then S_v <= C k^2 at the wavevectors of the box, where C depends only on the number,
  the range and the spectral bound of the bonds. -/
theorem theorem_3_5_bond {d L M : ℕ} [NeZero L] {W : Type} [MeasurableSpace W] {X : Model p d (Site d L M) W}
    (hX : X.Admissible) (hL : X.IsLattice) {B : Type} [Fintype B] (r : B → Fin d → ℤ) (τ : B → Equiv.Perm (Fin M))
    (a : Fin (p + 1))
    (Jb : B → Site d L M → Conf p (Site d L M) × W → ℝ) (hJ : ∀ b j, MemLp (Jb b j) 2 X.law)
    (hdiv : ∀ j, ∀ᵐ q ∂X.law, X.vel a j q = ∑ b, (Jb b j q - Jb b (fun c => j.1 c - (r b c : ZMod L), τ b j.2) q))
    {Cb : ℝ} (hCb : ∀ b k, IsMode X.Len k → X.ex (fun q => ‖X.four (Jb b) k q‖ ^ 2) ≤ Cb) (k : Fin d → ℝ)
    (hk : IsMode X.Len k) :
    X.Sv a k ≤ Fintype.card B * (∑ b, ∑ c, (r b c : ℝ) ^ 2) * Cb * sq k :=
  bond_current hX hL r τ a Jb hJ hdiv hCb k hk

end Lattice

end Thm33

section ClosedTwo

open Model

/-- **Theorem 3.3(3), monotone.** x(k) increases strictly on (0, Lambda]. -/
theorem theorem_3_3_3_monotone {C D Λ : ℝ} (hC : 0 < C) (hD : 0 < D) (hΛ : 0 < Λ) :
    StrictMonoOn (xlog C D Λ) (Set.Ioc 0 Λ) :=
  xlog_strictMonoOn hC hD hΛ

/-- **Theorem 3.3(1), sigma to 0.** The upper bound for m^2 tends to 0 with the dissipation. -/
theorem theorem_3_3_1_equilibrium {M n1 C D Λ : ℝ} (hM : 0 < M) (hn : 0 < n1) (hC : 0 < C) (hD : 0 < D) (hΛ : 0 < Λ) :
    Tendsto (fun σ => (1 + n1 * D / (8 * Real.pi * M * C) * Real.log (1 + n1 * C * Λ ^ 4 / (2 * Real.pi * M * σ)))⁻¹)
      (𝓝[>] 0) (𝓝 0) :=
  invert_two_tendsto hM hn hC hD hΛ

/-- **Theorem 3.3(1), m to 1.** The asymptotic form of the bound as m tends to 1. -/
theorem theorem_3_3_1_large_m {M n1 C D Λ : ℝ} (hM : 0 < M) (hn : 0 < n1) (hC : 0 < C) (hD : 0 < D) (hΛ : 0 < Λ) :
    Asymptotics.IsEquivalent (𝓝[<] (1 : ℝ))
      (fun m => n1 * C * Λ ^ 4 / (2 * Real.pi * M) *
        (1 / (Real.exp (8 * Real.pi * M * C * (1 - m ^ 2) / (n1 * D * m ^ 2)) - 1)))
      (fun m => n1 ^ 2 * D * Λ ^ 4 / (16 * Real.pi ^ 2 * M ^ 2) * (m ^ 2 / (1 - m ^ 2))) :=
  bound_two_large_m hM hn hC hD hΛ

end ClosedTwo

section ClosedOne

open Model

/-- **Theorem 3.3(2), c1(infinity).** c1(U) tends to Gamma(1/4)^2/(3 sqrt(pi)). -/
theorem theorem_3_3_2_c1 : Tendsto c1 atTop (𝓝 c1inf) :=
  c1_tendsto

/-- **Theorem 3.3(2), tail.** c1(infinity) - c1(U) <= 1/U for every U > 0. -/
theorem theorem_3_3_2_tail {U : ℝ} (hU : 0 < U) : c1inf - c1 U ≤ 1 / U :=
  c1_tail hU

/-- **Theorem 3.3(2), decimals.** c1(infinity) = 2.47210 to five decimals. -/
theorem theorem_3_3_2_value : |c1inf - 2.47210| ≤ 0.000005 :=
  c1inf_approx

/-- **Theorem 3.3(2), coefficient.** The coefficient is 0.0404379 up to 0.00000005. -/
theorem theorem_3_3_2_coefficient : |27 * c1inf ^ 4 / (256 * Real.pi ^ 4) - 0.0404379| ≤ 0.00000005 :=
  coeff_approx

/-- **Theorem 3.3(2), small m.** The asymptotic form of the bound for small m, M = 1. -/
theorem theorem_3_3_2_small_m {n1 C D Λ : ℝ} (hn : 0 < n1) (hC : 0 < C) (hD : 0 < D) (hΛ : 0 < Λ) :
    Asymptotics.IsEquivalent (𝓝[>] (0 : ℝ))
      (fun m => 27 * c1inf ^ 4 / (256 * Real.pi ^ 4) * (D ^ 3 / C ^ 2) *
        (n1 / ((1 - m ^ 2) / (n1 * m ^ 2) + D / (Real.pi * C * Λ)) ^ 3))
      (fun m => 27 * c1inf ^ 4 / (256 * Real.pi ^ 4) * (D ^ 3 / C ^ 2) * n1 ^ 4 * m ^ 6 / (1 - m ^ 2) ^ 3) :=
  bound_one_small_m hn hC hD hΛ

/-- **Theorem 3.3(3), tail.** I_gamma(infinity) - I_gamma(U) <= 1/((gamma - 1) U^(gamma - 1)) for every gamma > 1 and U
  > 0. -/
theorem theorem_3_3_3_tail {γ U : ℝ} (hγ : 1 < γ) (hU : 0 < U) :
    Igam γ - ∫ u in (0 : ℝ)..U, 2 * (√(u ^ (2 * γ) + 1) - u ^ γ) ≤ 1 / ((γ - 1) * U ^ (γ - 1)) :=
  Igam_tail hγ hU

/-- **Theorem 3.3(2), scaling limit.** The bound for M = 1 has the same asymptotic form as for small m if D/(C_F Lambda)
  is small against (1 - m^2)/((n-1) m^2). -/
theorem theorem_3_3_2_scaling {β : Type} {l : Filter β} {n1 C D Λ m : β → ℝ} (hn : ∀ i, 0 < n1 i) (hC : ∀ i, 0 < C i)
    (hD : ∀ i, 0 < D i) (hΛ : ∀ i, 0 < Λ i) (hm : ∀ i, 0 < m i) (hm1 : ∀ i, m i < 1)
    (h : Tendsto (fun i => D i / (C i * Λ i) / ((1 - m i ^ 2) / (n1 i * m i ^ 2))) l (𝓝 0)) :
    Asymptotics.IsEquivalent l
      (fun i => 27 * c1inf ^ 4 / (256 * Real.pi ^ 4) * (D i ^ 3 / C i ^ 2) *
        (n1 i / ((1 - m i ^ 2) / (n1 i * m i ^ 2) + D i / (Real.pi * C i * Λ i)) ^ 3))
      (fun i => 27 * c1inf ^ 4 / (256 * Real.pi ^ 4) * (D i ^ 3 / C i ^ 2) * n1 i ^ 4 * m i ^ 6 / (1 - m i ^ 2) ^ 3) :=
  bound_one_scaling hn hC hD hΛ hm hm1 h

end ClosedOne

section Kernel

open Model

/-- **Theorem 3.3(4), kernel.** The torus kernel is real. -/
theorem theorem_3_3_4_real {d : ℕ} {L Λ : ℝ} (hL : 0 < L) (hΛ : 0 < Λ) (r : Fin d → ℝ) : wHatC L Λ r = (wHat L Λ r : ℂ) :=
  wHatC_eq hL hΛ r

/-- **Theorem 3.3(4), kernel positive.** The torus kernel is strictly positive. -/
theorem theorem_3_3_4_positive {d : ℕ} {L Λ : ℝ} (hL : 0 < L) (hΛ : 0 < Λ) (r : Fin d → ℝ) : 0 < wHat L Λ r :=
  wHat_pos hL hΛ r

end Kernel

section Fluid

open Model

section Fluid

variable {p : ℕ} {D : ℝ} {Ns : ℕ → ℕ} {Lb : ℕ → ℝ} {W : ℕ → Type} [∀ i, MeasurableSpace (W i)]

/-- **Theorem 3.3(4), packing.** Hard-core exclusion bounds the packing density, uniformly in N and h. -/
theorem theorem_3_3_4_packing {d : ℕ} {X : ∀ i, ℝ → Model p d (Fin (Ns i)) (W i)} (hX : FluidFamily D Ns Lb W X)
    {rhc Λ : ℝ} (hr : 0 < rhc) (hΛ : 0 < Λ)
    (hhc : ∀ i h, 0 < h → (X i h).HardCore rhc) :
    ∃ MΛ : ℝ, 0 < MΛ ∧ ∀ i h, 0 < h → ∀ᵐ w ∂(X i h).base, ∀ j, (X i h).packing Λ j w ≤ MΛ :=
  hardCore_packing hX hr hΛ hhc

/-- **Theorem 3.3(4), hard core, d = 2.** The hard-core bound in two dimensions, for N_i >= 1. M_Lambda is a bound for
  the packing density, as the packing theorem gives it. -/
theorem theorem_3_3_4_hard_two {X : ∀ i, ℝ → Model p 2 (Fin (Ns i)) (W i)} (hX : FluidFamily D Ns Lb W X)
    (hNs : ∀ i, 0 < Ns i) {m CF Λ MΛ : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hCF : 0 < CF) (hΛ : 0 < Λ) (hMΛ : 0 < MΛ)
    (hpack : ∀ i h, 0 < h → ∀ᵐ w ∂(X i h).base, ∀ j, (X i h).packing Λ j w ≤ MΛ) (hK : FluidStiff X Λ CF) :
    (((p + 1) * CF * Λ ^ 4 / (2 * Real.pi * Real.exp (1 / 2) * MΛ) *
      (1 / (Real.exp (8 * Real.pi * Real.exp (1 / 2) * MΛ * CF * (1 - m ^ 2) / ((p + 1) * D * m ^ 2)) - 1)) : ℝ) :
        EReal) ≤ sigLim fun i h => (X i h).sigS :=
  bound_hardCore_two hX hm hCF hΛ hMΛ hpack hK

/-- **Theorem 3.3(4), hard core, d = 1.** The hard-core bound in one dimension, for N_i >= 1, with the same M_Lambda. -/
theorem theorem_3_3_4_hard_one {X : ∀ i, ℝ → Model p 1 (Fin (Ns i)) (W i)} (hX : FluidFamily D Ns Lb W X)
    (hNs : ∀ i, 0 < Ns i) {m CF Λ MΛ : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hCF : 0 < CF) (hΛ : 0 < Λ) (hMΛ : 0 < MΛ)
    (hpack : ∀ i h, 0 < h → ∀ᵐ w ∂(X i h).base, ∀ j, (X i h).packing Λ j w ≤ MΛ) (hK : FluidStiff X Λ CF) :
    ((27 * c1inf ^ 4 / (256 * Real.pi ^ 4 * Real.exp 2) * (D ^ 3 / (MΛ ^ 4 * CF ^ 2)) * (p + 1) *
      ((1 - m ^ 2) / ((p + 1) * m ^ 2) + D / (Real.pi * Real.exp (1 / 2) * MΛ * CF * Λ)) ^ (-3 : ℤ) : ℝ) : EReal) ≤
      sigLim fun i h => (X i h).sigS :=
  bound_hardCore_one hX hm hCF hΛ hMΛ hpack hK

/-- **Theorem 3.3(4), soft core, moments.** The Hoelder bound for the transverse density. -/
theorem theorem_3_3_4_moment {d : ℕ} {ι W : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace W]
    {X : Model p d ι W} (hX : X.Admissible) {Λ r : ℝ} (hΛ : 0 < Λ) (hr : 1 < r) :
    X.Mperp Λ ≤ (1 / X.N * ∑ i, X.ex fun q => X.packing Λ i q.2 ^ r) ^ (1 / r) * (1 - X.mag ^ 2) ^ (1 - 1 / r) :=
  Mperp_le hX hΛ hr

/-- **Theorem 3.3(4), soft core, d = 2.** For N_i >= 1, the strictly positive bound for the density-weighted dissipation. -/
theorem theorem_3_3_4_soft {X : ∀ i, ℝ → Model p 2 (Fin (Ns i)) (W i)} (hX : FluidFamily D Ns Lb W X)
    (hNs : ∀ i, 0 < Ns i) {m CF Λ Mp : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hCF : 0 < CF) (hΛ : 0 < Λ) (hMp : 0 < Mp)
    (hK : sigLim (fun i h => (X i h).CFavg) ≤ CF) (hperp : sigLim (fun i h => (X i h).Mperp Λ) ≤ Mp) :
    let b : ℝ := (p + 1) * CF * Λ ^ 4 / (2 * Real.pi * Real.exp (1 / 2)) *
      (1 / (Real.exp (8 * Real.pi * Real.exp (1 / 2) * CF * Mp / ((p + 1) * D * m ^ 2)) - 1))
    0 < b ∧ (b : EReal) ≤ sigLim fun i h => (X i h).sigW Λ :=
  bound_softCore_two_avg hX hm hCF hΛ hMp hK hperp

end Fluid

end Fluid

section Remarks

open Model

/-- **Theorem 3.3(4), finite C_sharp.** Hard core, finite range and bounded angular derivatives bound C_sharp. -/
theorem theorem_3_3_4_CFsharp {p d : ℕ} {rhc Rint B : ℝ} (hr : 0 < rhc) (hR : 0 < Rint) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι W : Type) [Fintype ι] [DecidableEq ι] [MeasurableSpace W] (X : Model p d ι W),
      X.Admissible → X.HardCore rhc →
      (∀ a i j q, OnSph q.1 → i ≠ j → |X.dF a i j q| ≤ B) →
      (∀ a i j q, OnSph q.1 → i ≠ j → Rint ^ 2 < sq (X.dvec q.2 i j) → X.dF a i j q = 0) →
      X.CFsharp ≤ ENNReal.ofReal C :=
  CFsharp_le_of_hardCore hr hR hB

/-- **Theorem 3.5, vector currents.** On a ring of 2n sites there are fixed unit spins and random tangent velocities
  that are divergences of vector bond currents with bounded spectrum, while the projected velocities have the spectrum 1
  + cos k. So conservation of ambient vector currents alone does not give S_v = O(k^2). -/
theorem theorem_3_5_vector (p n : ℕ) [NeZero n] :
    ∃ (s : ZMod (2 * n) → E p) (Jb v : (ZMod (2 * n) → Bool) → ZMod (2 * n) → E p),
      (∀ j, ‖s j‖ = 1) ∧ (∀ ξ j, ⟪s j, v ξ j⟫ = 0) ∧ (∀ ξ j, v ξ j = Jb ξ j - Jb ξ (j - 1)) ∧
      (∀ z : ZMod (2 * n), signAvg (fun ξ => ∑ c, ‖((√(2 * n : ℝ))⁻¹ : ℝ) *
        ∑ j, (ZMod.stdAddChar (z * j) : ℂ) * (Jb ξ j c : ℂ)‖ ^ 2) ≤ 1) ∧
      ∀ z : ZMod (2 * n), signAvg (fun ξ => ‖((√(2 * n : ℝ))⁻¹ : ℝ) *
        ∑ j, (ZMod.stdAddChar (z * j) : ℂ) * (⟪kill 0 (s j), v ξ j⟫ : ℂ)‖ ^ 2) =
          1 + Real.cos (2 * Real.pi * (z.valMinAbs : ℝ) / (2 * n)) :=
  ambient_conservation_insufficient p n

end Remarks

section Cor34

open Model

/-- **Corollary 3.4, bound.** The bound on the full Brillouin zone of the square lattice with one layer, if K is at most
  C_F times the nearest-neighbour dispersion. -/
theorem corollary_3_4_bound {p : ℕ} {D : ℝ} {Ls : ℕ → ℕ} [∀ i, NeZero (Ls i)] {W : ℕ → Type} [∀ i, MeasurableSpace (W i)]
    {X : ∀ i, ℝ → Model p 2 (Site 2 (Ls i) 1) (W i)} (hX : LatticeFamily D Ls (fun _ => 1) W X) {m CF : ℝ}
    (hm : HasOrder (fun i h => (X i h).mag) m) (hCF : 0 < CF)
    (hK : ∀ i h, 0 < h → ∀ (a : Fin (p + 1)) (z : Fin 2 → ZMod (Ls i)),
      (X i h).K a (kBZ (Ls i) z) ≤ CF * lamSq (kBZ (Ls i) z)) :
    ((sigZ2 (p + 1) CF D m : ℝ) : EReal) ≤ sigLim fun i h => (X i h).sigFluct :=
  watson_bound hX hm hCF hK

/-- **Corollary 3.4, comparison.** The bound on the zone is at least the bound on an inscribed disk. -/
theorem corollary_3_4_tighter {n1 C D Λ m : ℝ} (hn : 0 < n1) (hC : 0 < C) (hD : 0 < D) (hΛ : 0 < Λ) (hΛ' : Λ ≤ Real.pi)
    (hm : 0 < m) (hm1 : m < 1) : sigDisk n1 C D Λ m ≤ sigZ2 n1 C D m :=
  sigDisk_le_sigZ2 hn hC hD hΛ hΛ' hm hm1

section Asymptotics

variable {β : Type} {l : Filter β} {n1 C D m : β → ℝ}

/-- **Corollary 3.4, amplification.** The ratio of the two bounds tends to 1024/Lambda^4 as alpha tends to infinity. -/
theorem corollary_3_4_ratio (hn : ∀ i, 0 < n1 i) (hC : ∀ i, 0 < C i) (hD : ∀ i, 0 < D i) (hm : ∀ i, 0 < m i)
    (hm1 : ∀ i, m i < 1) (hα : Tendsto (fun i => alphaW (n1 i) (C i) (D i) (m i)) l atTop) {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun i => sigZ2 (n1 i) (C i) (D i) (m i) / sigDisk (n1 i) (C i) (D i) Λ (m i)) l (𝓝 (1024 / Λ ^ 4)) :=
  watson_ratio hn hC hD hm hm1 hα hΛ

/-- **Corollary 3.4, asymptotics.** For large alpha the bound is 512 (n-1) C_F/pi exp(-2 alpha) with relative error
  O(alpha exp(-alpha)). -/
theorem corollary_3_4_asymptotics : ∃ c A : ℝ, ∀ n1 C D m : ℝ, 0 < n1 → 0 < C → 0 < D → 0 < m → m < 1 →
    A ≤ alphaW n1 C D m →
    |sigZ2 n1 C D m - 512 * n1 * C / Real.pi * Real.exp (-(8 * Real.pi * C * (1 - m ^ 2) / (n1 * D * m ^ 2)))| ≤
      512 * n1 * C / Real.pi * Real.exp (-(8 * Real.pi * C * (1 - m ^ 2) / (n1 * D * m ^ 2))) *
        (c * alphaW n1 C D m * Real.exp (-alphaW n1 C D m)) :=
  watson_asymptotics

/-- **Corollary 3.4, constants.** 1024/pi^4 is 10.512366 and 64/pi^2 is 6.484556, both up to 0.0000005. The latter is
  1024/Lambda^4 at the equal-area radius. -/
theorem corollary_3_4_constants : |1024 / Real.pi ^ 4 - 10.512366| ≤ 0.0000005 ∧ |64 / Real.pi ^ 2 - 6.484556| ≤ 0.0000005 ∧
    1024 / (2 * √Real.pi) ^ 4 = 64 / Real.pi ^ 2 :=
  watson_constants

/-- **Corollary 3.4, matching.** As alpha tends to infinity, sigma_disk is asymptotically (n-1) D^2 x_*^2/(8 pi C_F). -/
theorem corollary_3_4_matching (hn : ∀ i, 0 < n1 i) (hC : ∀ i, 0 < C i) (hD : ∀ i, 0 < D i) (hm : ∀ i, 0 < m i)
    (hm1 : ∀ i, m i < 1) (hα : Tendsto (fun i => alphaW (n1 i) (C i) (D i) (m i)) l atTop) {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun i => sigDisk (n1 i) (C i) (D i) Λ (m i) / (n1 i * D i ^ 2 / (8 * Real.pi * C i) *
      (C i * Λ ^ 2 / D i / Real.sinh (alphaW (n1 i) (C i) (D i) (m i))) ^ 2)) l (𝓝 1) :=
  disk_matching hn hC hD hm hm1 hα hΛ

end Asymptotics

/-- **Corollary 3.4, length scale.** The formula for L_*. -/
theorem corollary_3_4_length {n1 C D k x σ : ℝ} (hn : 0 < n1) (hC : 0 < C) (hD : 0 < D) (hk : 0 < k) (hx : C * k ^ 2 / D = x)
    (hσ : σ = n1 * D ^ 2 / (8 * Real.pi * C) * x ^ 2) :
    2 * Real.pi / k = 2 * Real.pi * (n1 * C / (8 * Real.pi * σ)) ^ (1 / 4 : ℝ) :=
  Lstar_eq hn hC hD hk hx hσ

end Cor34

section Supplement

open Model

section Layers

variable {d L M : ℕ} [NeZero L] {W : Type} [MeasurableSpace W]

/-- **Theorem 3.6(1), any layer basis.** For n = 2 and M >= 1, in a stationary state, the powers of all modes add up to
  zero in every orthonormal basis of the layers, which may depend on the wavevector. -/
theorem theorem_3_6_1_basis (hM : 0 < M) {X : Model 0 d (Site d L M) W} (hX : X.Admissible) (hL : X.IsLattice)
    (hsm : ∀ w, SphC 2 fun s => X.dens s w) (hst : X.LatticeStationary)
    (U : (Fin d → ZMod L) → Matrix (Fin M) (Fin M) ℂ) (hU : ∀ z, U z ∈ Matrix.unitaryGroup (Fin M) ℂ) :
    1 / X.N * ∑ a, ∑ z : Fin d → ZMod L, -(X.ex fun q =>
        (∑ b, star (U z b a) * X.fourLayer b (X.vel 0) (kBZ L z) q) *
          star (∑ b, star (U z b a) * X.fourLayer b (X.score 0) (kBZ L z) q)).re =
        -(1 / X.N * ∑ j, X.ex fun q => X.vel 0 j q * X.score 0 j q) ∧
      -(1 / X.N * ∑ j, X.ex fun q => X.vel 0 j q * X.score 0 j q) = 0 :=
  zero_sum_basis hX hL hsm hst U hU

end Layers

/-- **Corollary 3.4, exchange.** For J > 0, nearest-neighbour exchange on the square lattice obeys K <= J times the
  nearest-neighbour dispersion at every wavevector of the zone. This is the dispersion bound with C_F = J. -/
theorem corollary_3_4_exchange {p L M : ℕ} [NeZero L] {W : Type} [MeasurableSpace W] {X : Model p 2 (Site 2 L M) W}
    (hX : X.Admissible) (hL : X.IsLattice) {J : ℝ} (hJ : 0 < J) (G : Site 2 L M → Conf p (Site 2 L M) → W → E p)
    (hG : X.IsExchange J G) (a : Fin (p + 1)) (z : Fin 2 → ZMod L) :
    X.K a (kBZ L z) ≤ J * lamSq (kBZ L z) :=
  exchange_dispersion hX hL hJ G hG a z

/-- **Corollary 3.4, explicit bound.** For one layer and K at most C_F times the nearest-neighbour dispersion: the
  asymptotic lower bound for the limiting dissipation, for alpha >= A. Here c and A do not depend on the system. -/
theorem corollary_3_4_explicit : ∃ c A : ℝ, ∀ (p : ℕ) (D : ℝ) (Ls : ℕ → ℕ) [∀ i, NeZero (Ls i)] (W : ℕ → Type)
    [∀ i, MeasurableSpace (W i)] (X : ∀ i, ℝ → Model p 2 (Site 2 (Ls i) 1) (W i)) (m CF : ℝ),
    LatticeFamily D Ls (fun _ => 1) W X → HasOrder (fun i h => (X i h).mag) m → 0 < CF →
    (∀ i h, 0 < h → ∀ (a : Fin (p + 1)) (z : Fin 2 → ZMod (Ls i)),
      (X i h).K a (kBZ (Ls i) z) ≤ CF * lamSq (kBZ (Ls i) z)) →
    A ≤ alphaW (p + 1) CF D m →
    ((512 * (p + 1) * CF / Real.pi * Real.exp (-(8 * Real.pi * CF * (1 - m ^ 2) / ((p + 1) * D * m ^ 2))) *
      (1 - c * alphaW (p + 1) CF D m * Real.exp (-alphaW (p + 1) CF D m)) : ℝ) : EReal) ≤
        sigLim fun i h => (X i h).sigFluct :=
  watson_explicit

/-- **Corollary 3.4, optimum of the disk.** The disk bound is the maximum over x_* and is attained at the printed x_*.
  -/
theorem corollary_3_4_optimum {n1 C D Λ m : ℝ} (hn : 0 < n1) (hC : 0 < C) (hD : 0 < D) (hΛ : 0 < Λ) (hm : 0 < m) (hm1 : m < 1) :
    let f : ℝ → ℝ := fun s => n1 * D * s ^ 2 *
      (1 / (2 * Real.pi) ^ 2 * (∫ k in {k : Fin 2 → ℝ | sq k ≤ Λ ^ 2}, wf (C * sq k / D) s) - (1 - m ^ 2) / (n1 * m ^ 2))
    f (C * Λ ^ 2 / D / Real.sinh (alphaW n1 C D m)) = sigDisk n1 C D Λ m ∧ ∀ s, 0 < s → f s ≤ sigDisk n1 C D Λ m :=
  disk_optimum hn hC hD hΛ hm hm1

/-- **Corollary 3.4, equal area.** The disk of radius 2 sqrt(pi) has the area of the zone and is not inscribed. -/
theorem corollary_3_4_equal_area : volume {k : Fin 2 → ℝ | sq k ≤ (2 * √Real.pi) ^ 2} = volume zone ∧ Real.pi < 2 * √Real.pi :=
  equal_area

section Model

variable {L : ℝ} [Fact (0 < L)] {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Theorem 3.6(2), marginal current.** In a stationary fluid the marginal positional current has divergence zero. -/
theorem theorem_3_6_2_marginal {X : Model 0 d ι (Tor L d ι)} {Ω : Set (Tor L d ι)}
    {Jr : ι → Fin d → Conf 0 ι × Tor L d ι → ℝ} (hΩ : IsOpen Ω) (hS : X.StationaryFluid Ω Jr) {r : Tor L d ι}
    (hr : r ∈ Ω) : ∑ i, ∑ c, dR i c (Jbar Jr i c) r = 0 :=
  Model.marginal_divergence hΩ hS hr

end Model

end Supplement

section Watson

open Model

/-- **Corollary 3.4, Green's function.** The square-lattice Green's function: ln(32/delta)/(4 pi) + O(delta ln delta).
  -/
theorem corollary_3_4_green :
    (fun δ : ℝ => 1 / (2 * Real.pi) ^ 2 * (∫ k in zone, 1 / (lamSq k + δ)) - 1 / (4 * Real.pi) * Real.log (32 / δ))
      =O[𝓝[>] 0] fun δ => δ * Real.log δ :=
  green_rate

end Watson

section Decimals

open Model

/-- **Corollary 3.4, m = 0.50.** The ratio of the bound on the zone to the bound on the disk of radius pi is 10.51 up to
  0.005 for C_F = D = 1, n = 2. -/
theorem corollary_3_4_m050 : |sigZ2 1 1 1 0.50 / sigDisk 1 1 1 Real.pi 0.50 - 10.51| ≤ 0.005 :=
  ratio_050

/-- **Corollary 3.4, m = 0.90.** The ratio of the bound on the zone to the bound on the disk of radius pi is 6.47 up to
  0.005 for C_F = D = 1, n = 2. -/
theorem corollary_3_4_m090 : |sigZ2 1 1 1 0.90 / sigDisk 1 1 1 Real.pi 0.90 - 6.47| ≤ 0.005 :=
  ratio_090

/-- **Corollary 3.4, m = 0.95.** The ratio of the bound on the zone to the bound on the disk of radius pi is 3.04 up to
  0.005 for C_F = D = 1, n = 2. -/
theorem corollary_3_4_m095 : |sigZ2 1 1 1 0.95 / sigDisk 1 1 1 Real.pi 0.95 - 3.04| ≤ 0.005 :=
  ratio_095

end Decimals

section Thm36Lattice

open Model

variable {d L M : ℕ} [NeZero L] {W : Type} [MeasurableSpace W]

/-- **Theorem 3.6(1).** In a stationary state of a lattice with n = 2 and one layer the powers of all modes add up to
  zero. -/
theorem theorem_3_6_1 {X : Model 0 d (Site d L 1) W} (hX : X.Admissible) (hL : X.IsLattice)
    (hsm : ∀ w, SphC 2 fun s => X.dens s w) (hst : X.LatticeStationary) :
    1 / X.N * ∑ z : Fin d → ZMod L, X.P 0 (kBZ L z) = -(1 / X.N * ∑ j, X.ex fun q => X.vel 0 j q * X.score 0 j q) ∧
      -(1 / X.N * ∑ j, X.ex fun q => X.vel 0 j q * X.score 0 j q) = 0 :=
  zero_sum hX hL hsm hst

/-- **Theorem 3.6(1), several layers.** For n = 2, in a stationary state, the layer-resolved powers of all modes and
  layers add up to zero. -/
theorem theorem_3_6_1_layers {X : Model 0 d (Site d L M) W} (hX : X.Admissible) (hL : X.IsLattice)
    (hsm : ∀ w, SphC 2 fun s => X.dens s w) (hst : X.LatticeStationary) :
    1 / X.N * ∑ b, ∑ z : Fin d → ZMod L, X.PLayer b (kBZ L z) =
        -(1 / X.N * ∑ j, X.ex fun q => X.vel 0 j q * X.score 0 j q) ∧
      -(1 / X.N * ∑ j, X.ex fun q => X.vel 0 j q * X.score 0 j q) = 0 :=
  zero_sum_layers hX hL hsm hst

/-- **Theorem 3.6(1), contractions.** The sum over layer-averaged modes contains the contractions between layers. -/
theorem theorem_3_6_1_contractions {X : Model 0 d (Site d L M) W} (hX : X.Admissible) (hL : X.IsLattice) (hM : 0 < M) :
    1 / X.N * ∑ z : Fin d → ZMod L, X.P 0 (kBZ L z) =
      -(1 / (M * X.N) * ∑ x : Fin d → ZMod L, ∑ b, ∑ b', X.ex fun q => X.vel 0 (x, b) q * X.score 0 (x, b') q) :=
  sum_P_layers hX hL hM

/-- **Theorem 3.6(1), balance.** For n = 2 and one layer: in a stationary state the positive and the negative powers
  have equal totals, and if one power is positive, then another one is negative. -/
theorem theorem_3_6_1_balance {X : Model 0 d (Site d L 1) W} (hX : X.Admissible) (hL : X.IsLattice)
    (hsm : ∀ w, SphC 2 fun s => X.dens s w) (hst : X.LatticeStationary) :
    ∑ z : Fin d → ZMod L, max (X.P 0 (kBZ L z)) 0 = ∑ z : Fin d → ZMod L, max (-X.P 0 (kBZ L z)) 0 ∧
      ((∃ z : Fin d → ZMod L, 0 < X.P 0 (kBZ L z)) → ∃ z : Fin d → ZMod L, X.P 0 (kBZ L z) < 0) :=
  power_balance hX hL hsm hst

end Thm36Lattice

section Thm36Fluid

open Model

section Model

variable {L : ℝ} [Fact (0 < L)] {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : Model 0 d ι (Tor L d ι)}
  {Jr : ι → Fin d → Conf 0 ι × Tor L d ι → ℝ}

/-- **Theorem 3.6(2), full torus.** In a stationary fluid on the full torus the real-space sum is the information flow,
  in both forms. -/
theorem theorem_3_6_2_torus [Nonempty ι] (hS : X.StationaryFluid Set.univ Jr) :
    -(1 / X.N * ∑ j, X.ex fun q => X.vel 0 j q * X.score 0 j q) = X.Idot Jr ∧
      X.Idot Jr = 1 / X.N * ∫ q, ∑ i, ∑ c,
        Jr i c q * dR i c (fun r => Real.log (X.dens q.1 r / (X.pr r * X.pth q.1))) q.2 ∂X.ref :=
  Model.infoflow_torus hS

/-- **Theorem 3.6(2), hard core, added boundary condition.** In a stationary fluid on the hard-core domain with 0 < r_hc
  < L/2 the real-space sum is again the information flow, in both forms, if the positional current is bounded and
  extends continuously to every single-contact configuration with zero normal component. In the second form the integral
  over the angles is taken first. -/
theorem theorem_3_6_2_hard [Nonempty ι] {rhc : ℝ} (h0 : 0 < rhc) (h1 : rhc < L / 2)
    (hS : X.StationaryFluid (hardCoreDomain rhc) Jr) {C : ℝ}
    (hb : ∀ i c s r, OnSph s → r ∈ hardCoreDomain rhc → |Jr i c (s, r)| ≤ C)
    (Jext : ι → Fin d → Conf 0 ι × Tor L d ι → ℝ)
    (hext : ∀ s r0 i j, OnSph s → SingleContact rhc r0 i j → ∀ i' c,
      Tendsto (Jr i' c) (𝓝[{q | OnSph q.1 ∧ q.2 ∈ hardCoreDomain rhc}] (s, r0)) (𝓝 (Jext i' c (s, r0))))
    (hnormal : ∀ s r0 i j, OnSph s → SingleContact rhc r0 i j →
      normalPart r0 i j (fun i' c => Jext i' c (s, r0)) = 0) :
    -(1 / X.N * ∑ j, X.ex fun q => X.vel 0 j q * X.score 0 j q) = X.Idot Jr ∧
      X.Idot Jr = 1 / X.N * ∫ r in hardCoreDomain rhc, ∫ s, ∑ i, ∑ c,
        Jr i c (s, r) * dR i c (fun r' => Real.log (X.dens s r' / (X.pr r' * X.pth s))) r ∂(sphPi 0 ι) :=
  Model.infoflow_hardCore h0 h1 hS hb Jext hext hnormal

/-- **Theorem 3.6(2), entropy balance.** In a stationary fluid s_theta = sigma_theta - I, and a negative s_theta certifies
  I > sigma_theta >= 0. The hypothesis hI is the first conclusion of the theorems on the full torus and on hard cores. -/
theorem theorem_3_6_2_entropy [Nonempty ι] {Ω : Set (Tor L d ι)} (hS : X.StationaryFluid Ω Jr)
    (hI : -(1 / X.N * ∑ j, X.ex fun q => X.vel 0 j q * X.score 0 j q) = X.Idot Jr) :
    X.sdotTheta = X.sigS - X.Idot Jr ∧ 0 ≤ X.sigS ∧
      (X.sdotTheta < 0 → X.Idot Jr = X.sigS - X.sdotTheta ∧ X.sigS < X.Idot Jr) :=
  Model.entropy_balance hS.admissible hI

/-- **Theorem 3.6(2), total balance.** s_r = sigma_r + I, and the two rates add up to sigma_tot >= 0, for every constant
  positive definite diffusion matrix D_r on the positions. The hypothesis hI is as before, and hv says that the
  positional velocity is square integrable. -/
theorem theorem_3_6_2_total [Nonempty ι] {Ω : Set (Tor L d ι)} (hΩ : MeasurableSet Ω) (hS : X.StationaryFluid Ω Jr)
    (hI : -(1 / X.N * ∑ j, X.ex fun q => X.vel 0 j q * X.score 0 j q) = X.Idot Jr)
    (Dr : Matrix (ι × Fin d) (ι × Fin d) ℝ) (hDr : Dr.PosDef) (G : ι → Fin d → Conf 0 ι × Tor L d ι → ℝ)
    (hJ : ∀ i c s r, OnSph s → r ∈ Ω →
      Jr i c (s, r) = G i c (s, r) * X.dens s r - ∑ b : ι × Fin d, Dr (i, c) b * dR b.1 b.2 (X.dens s) r)
    (hv : ∀ i c, MemLp (fun q => Jr i c q / X.dens q.1 q.2) 2 X.law) :
    let u : Conf 0 ι × Tor L d ι → ι × Fin d → ℝ := fun q a => Jr a.1 a.2 q / X.dens q.1 q.2
    let sdotR := 1 / X.N * X.ex fun q => (fun a : ι × Fin d => G a.1 a.2 q) ⬝ᵥ (Dr⁻¹ *ᵥ u q)
    let sigR := 1 / X.N * X.ex fun q => u q ⬝ᵥ (Dr⁻¹ *ᵥ u q)
    sdotR = sigR + X.Idot Jr ∧ X.sdotTheta + sdotR = X.sigS + sigR ∧ 0 ≤ X.sigS + sigR :=
  Model.total_balance hΩ hS hI Dr hDr G hJ hv

end Model

end Thm36Fluid

section Thm37

open Model

/-- **Theorem 3.7(1), bound.** Let a, D > 0, 0 < chi < D/a and S_v >= 0. The Cramer-Rao inequality and the quadratic
  bound can hold together at susceptibility chi exactly if S_v >= S_bound. -/
theorem theorem_3_7_1_bound {a D χ S : ℝ} (ha : 0 < a) (hD : 0 < D) (h0 : 0 < χ) (h1 : χ < D / a) (hS : 0 ≤ S) :
    (∃ I : ℝ, 1 ≤ χ * I ∧ I ≤ (√S / (2 * D) + √(S / (4 * D ^ 2) + a / D)) ^ 2) ↔ SvBound a D χ ≤ S :=
  quad_requires ha hD h0 h1 hS

/-- **Theorem 3.7(1), Lyapunov equation.** A centred Gaussian density with positive definite covariance matrix is
  stationary exactly when this matrix solves the Lyapunov equation. -/
theorem theorem_3_7_1_lyapunov (B : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 2 → ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : Q.PosDef) : LinStationary B T (gaussDens Q) ↔ B * Q + Q * Bᵀ = (2 : ℝ) • Matrix.diagonal T :=
  linStationary_iff_lyapunov B T Q hQ

/-- **Theorem 3.7(1), Gaussian law.** Mass, mean and covariance of the Gaussian density. -/
theorem theorem_3_7_1_gauss (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Q.PosDef) :
    Integrable (gaussDens Q) ∧ ∫ x, gaussDens Q x = 1 ∧ (∀ i, ∫ x, x i * gaussDens Q x = 0) ∧
      ∀ i j, ∫ x, x i * x j * gaussDens Q x = Q i j :=
  gaussDens_law Q hQ

/-- **Theorem 3.7(1), minimum.** Let a, D > 0, 0 < chi < D/a and c = D/chi - a. Among all nondegenerate centred Gaussian
  stationary states with variance chi of the first mode, the least current variance is 4 D c. -/
theorem theorem_3_7_1_minimum {a D χ : ℝ} (ha : 0 < a) (hD : 0 < D) (h0 : 0 < χ) (h1 : χ < D / a) :
    IsLeast {S : ℝ | ∃ (g e b Dψ : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ), 0 ≤ Dψ ∧
      IsGaussStationary (twoModeB a g e b) ![D, Dψ] Q ∧ Q 0 0 = χ ∧ S = Sv2 (twoModeB a g e b) ![D, Dψ] Q}
      (4 * D * (D / χ - a)) :=
  twoMode_isLeast ha hD h0 h1

/-- **Theorem 3.7(1), construction.** For a, D > 0, 0 < chi < D/a, b > 2c and g > 0 the printed parameters attain the
  minimum. The drift matrix is stable, and there is exactly one nondegenerate centred Gaussian stationary state. -/
theorem theorem_3_7_1_construction {a D χ b g : ℝ} (ha : 0 < a) (hD : 0 < D) (h0 : 0 < χ) (h1 : χ < D / a)
    (hb : 2 * (D / χ - a) < b) (hg : 0 < g) :
    let c := D / χ - a
    let e := c / (g * χ) * (2 * D + b * χ)
    let Dψ := c * D * (b - 2 * c) / g ^ 2
    0 < c ∧ 0 < e ∧ 0 < Dψ ∧ 0 < (twoModeB a g e b).trace ∧ 0 < (twoModeB a g e b).det ∧
      ∃ Q, IsGaussStationary (twoModeB a g e b) ![D, Dψ] Q ∧
        (∀ Q', IsGaussStationary (twoModeB a g e b) ![D, Dψ] Q' → Q' = Q) ∧
        Q 0 0 = χ ∧ Sv2 (twoModeB a g e b) ![D, Dψ] Q = 4 * D * c :=
  twoMode_construction ha hD h0 h1 hb hg

/-- **Theorem 3.7(1), ratio.** With R = a chi/D in (0, 1) the ratio is (1 - R)/4 and its inverse 4/(1 - R). -/
theorem theorem_3_7_1_ratio {a D χ : ℝ} (ha : 0 < a) (hD : 0 < D) (h0 : 0 < χ) (h1 : χ < D / a) :
    SvBound a D χ / (4 * D * (D / χ - a)) = (1 - a * χ / D) / 4 ∧
      4 * D * (D / χ - a) / SvBound a D χ = 4 / (1 - a * χ / D) :=
  factor_four ha hD h0 h1

/-- **Theorem 3.7(1), limit.** The ratio tends to 1/4 as R tends to 0. -/
theorem theorem_3_7_1_limit {β : Type*} {l : Filter β} (a D χ : β → ℝ) (ha : ∀ i, 0 < a i) (hD : ∀ i, 0 < D i)
    (h0 : ∀ i, 0 < χ i) (h1 : ∀ i, χ i < D i / a i) (hR : Tendsto (fun i => a i * χ i / D i) l (𝓝[>] 0)) :
    Tendsto (fun i => SvBound (a i) (D i) (χ i) / (4 * D i * (D i / χ i - a i))) l (𝓝 (1 / 4)) :=
  factor_four_tendsto a D χ ha hD h0 h1 hR

/-- **Theorem 3.7(2), drift matrix.** The derivative of the two-layer drift at the aligned state acts on the symmetric
  and antisymmetric modes as -A(k), with A(k) upper triangular, rows (lambda_k, 2 alpha) and (0, lambda_k + 2 gamma). -/
theorem theorem_3_7_2_matrix {d L : ℕ} [NeZero L] (J γ α : ℝ) (u : (Fin d → ZMod L) × Fin 2 → ℝ) (z : Fin d → ℤ)
    (i : Fin 2) :
    let k : Fin d → ℝ := fun c => 2 * Real.pi * z c / L
    DifferentiableAt ℝ (nrxyDrift (d := d) (L := L) J γ α) 0 ∧
    layerMode (fderiv ℝ (nrxyDrift (d := d) (L := L) J γ α) 0 u) k i =
      -∑ j, ((nrxyB (lamXY J k) γ α i j : ℝ) : ℂ) * layerMode u k j :=
  nrxy_linearization J γ α u z i

/-- **Theorem 3.7(2), dispersion.** For J > 0 the dispersion is positive at nonzero wavevectors of the zone. -/
theorem theorem_3_7_2_dispersion {d : ℕ} {J : ℝ} (hJ : 0 < J) {k : Fin d → ℝ} (hk : k ≠ 0) (hB : ∀ c, k c ∈ Set.Ioc (-Real.pi) Real.pi) :
    0 < lamXY J k :=
  lamXY_pos hJ hk hB

/-- **Theorem 3.7(2), covariance.** For positive dispersion, gamma > 0 and D > 0 the Lyapunov equation has exactly one
  solution. It is positive definite and has the printed first entry. -/
theorem theorem_3_7_2_covariance {l γ α D : ℝ} (hl : 0 < l) (hγ : 0 < γ) (hD : 0 < D) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.PosDef ∧
      (∀ Q' : Matrix (Fin 2) (Fin 2) ℝ, nrxyB l γ α * Q' + Q' * (nrxyB l γ α)ᵀ = (2 * D) • (1 : Matrix _ _ ℝ) ↔ Q' = Q) ∧
      Q 0 0 = D / l * (1 + 2 * α ^ 2 / ((l + γ) * (l + 2 * γ))) :=
  nrxy_covariance hl hγ hD

/-- **Theorem 3.7(2), infrared limit.** The asymptotic form of this first entry as k tends to 0, for d, J, gamma, D > 0. -/
theorem theorem_3_7_2_infrared {d : ℕ} (hd : 0 < d) {J γ α D : ℝ} (hJ : 0 < J) (hγ : 0 < γ) (hD : 0 < D) :
    Asymptotics.IsEquivalent (𝓝[≠] (0 : Fin d → ℝ))
      (fun k => D / lamXY J k * (1 + 2 * α ^ 2 / ((lamXY J k + γ) * (lamXY J k + 2 * γ))))
      (fun k => D * (1 + α ^ 2 / γ ^ 2) / (J * ∑ c, k c ^ 2)) :=
  nrxy_infrared hJ hγ hD

end Thm37

section Witness

open Model

/-- **Example (not in the paper).** There is an admissible lattice family with order m in (0, 1), K = 0 and finite
  limiting dissipation, so the hypotheses of the lattice bounds hold together. The proof takes independent spins, a
  tilted density and zero drift. This density is in general not stationary (it is at h = D), and the bounds do not ask
  for it. -/
theorem example_lattice_hypotheses (p d M : ℕ) (hM : 0 < M) {D : ℝ} (hD : 0 < D) :
    ∃ (m : ℝ) (X : ∀ i : ℕ, ℝ → Model p d (Site d (i + 1) M) Unit),
      LatticeFamily D (fun i => i + 1) (fun _ => M) (fun _ => Unit) X ∧ HasOrder (fun i h => (X i h).mag) m ∧
        (∀ i h, 0 < h → ∀ a k, (X i h).K a k = 0) ∧ sigLim (fun i h => (X i h).sigFluct) < ⊤ :=
  lattice_hypotheses_hold p d M hM hD

end Witness

end NoneqMW
