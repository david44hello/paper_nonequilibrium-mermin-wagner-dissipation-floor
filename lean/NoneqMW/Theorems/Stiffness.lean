-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Defs
public import NoneqMW.Proofs.Equivariance
public import NoneqMW.Analysis.LatticeSums
public import NoneqMW.Theorems.StiffnessLattice

/-!
# The directional force stiffness
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace NoneqMW

open StiffAux

section General

variable {p d : ℕ} {ι W : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace W] {X : Model p d ι W}

/-- **Theorem 3.1(3), stiffness.** `K_α(k) ≤ |K_α(k)| ≤ C_F^avg |k|²` and `C_F^avg ≤ C_F^sharp`. -/
theorem Model.stiffness (hX : X.Admissible) (a : Fin (p + 1)) (k : Fin d → ℝ) :
    X.K a k ≤ |X.K a k| ∧ |X.K a k| ≤ X.CFavg * sq k ∧ ENNReal.ofReal X.CFavg ≤ X.CFsharp := by
  refine ⟨le_abs_self _, (abs_K_le hX a k).trans ?_, CFavg_le_CFsharp hX⟩
  rw [CFavg_eq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((qf_le_lamMax _ k).trans ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_right
    (le_ciSup (f := fun a => Model.lamMax (avgMat X a)) (Set.finite_range _).bddAbove a) (zero_le_sq k)

theorem StiffAux.K_le_CFavg (hX : X.Admissible) (a : Fin (p + 1)) (k : Fin d → ℝ) : X.K a k ≤ X.CFavg * sq k :=
  (Model.stiffness hX a k).1.trans (Model.stiffness hX a k).2.1

end General

section Exchange

variable {p d L M : ℕ} [NeZero L] {W : Type} [MeasurableSpace W] {X : Model p d (Site d L M) W}

/-- **Theorem 3.1(3), exchange.** For nearest-neighbour exchange of either sign with arbitrary on-site couplings the
uniform stiffness is exactly `|J|`, and the on-site couplings drop out of `K_α(k)`. -/
theorem exchange_stiffness (hX : X.Admissible) (hL : X.IsLattice) (hL2 : 2 ≤ L) (hd : 0 < d) (hM : 0 < M)
    (J : ℝ) (G : Site d L M → Conf p (Site d L M) → W → E p) (hG : X.IsExchange J G) :
    X.CFsharp = ENNReal.ofReal |J| ∧
      ∀ a k, X.K a k = ({ X with F := fun i s _ => exchange J i s } : Model p d (Site d L M) W).K a k :=
  ⟨CFsharp_exchange hX hL hL2 hd hM hG, fun a k => K_exchange hX hL hG a k⟩

end Exchange

section Families

variable {p : ℕ} {D : ℝ}

theorem StiffAux.coe_lt_one_add_mul {CF ε : ℝ} (hCF : 0 < CF) (hε : 0 < ε) :
    (CF : EReal) < (((1 + ε) * CF : ℝ) : EReal) := by
  rw [EReal.coe_lt_coe_iff]
  nlinarith [mul_pos hε hCF]

/-- A bound on the double limit of a sequence of constants holds eventually, up to a factor `1 + ε`. -/
theorem StiffAux.eventually_CFavg_lt {f : ℕ → ℝ → ℝ} {CF ε : ℝ} (hCF : 0 < CF) (hε : 0 < ε) (hK : sigLim f ≤ CF) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ i in atTop, f i h < (1 + ε) * CF := by
  filter_upwards [eventually_lt_of_limsup_lt (hK.trans_lt (coe_lt_one_add_mul hCF hε))] with h hh
  filter_upwards [eventually_lt_of_limsup_lt hh] with i hi using EReal.coe_lt_coe_iff.1 hi

/-- A uniform stiffness bound for all systems by a nonnegative function gives `StiffAt`. -/
theorem stiffAt_of_le {d : ℕ} {Ls Ms : ℕ → ℕ} [∀ i, NeZero (Ls i)] {W : ℕ → Type} [∀ i, MeasurableSpace (W i)]
    {X : ∀ i, ℝ → Model p d (Site d (Ls i) (Ms i)) (W i)} {Λ : ℝ} {g : (Fin d → ℝ) → ℝ}
    (hg : ∀ k, 0 < sq k → sq k ≤ Λ ^ 2 → 0 ≤ g k)
    (hK : ∀ i h, 0 < h → ∀ (a : Fin (p + 1)) (z : Fin d → ZMod (Ls i)), 0 < sq (kBZ (Ls i) z) →
      sq (kBZ (Ls i) z) ≤ Λ ^ 2 → (X i h).K a (kBZ (Ls i) z) ≤ g (kBZ (Ls i) z)) : StiffAt X Λ g := by
  intro ε hε
  filter_upwards [self_mem_nhdsWithin] with h hh
  refine Eventually.of_forall fun i a z hz hz' => (hK i h hh a z hz hz').trans ?_
  have := mul_nonneg hε.le (hg _ hz hz')
  linarith

/-- **Theorem 3.3(1), stiffness hypothesis.** The printed condition
`limsup_{h → 0⁺} limsup_{N → ∞} sup_{0 < |k| ≤ Λ} K_α(k)/|k|² ≤ C_F` gives `StiffAt`. -/
theorem stiffAt_of_limsup {d : ℕ} {Ls Ms : ℕ → ℕ} [∀ i, NeZero (Ls i)] {W : ℕ → Type}
    [∀ i, MeasurableSpace (W i)] {X : ∀ i, ℝ → Model p d (Site d (Ls i) (Ms i)) (W i)} {CF Λ : ℝ} (hCF : 0 < CF)
    (hK : limsup (fun h => limsup (fun i => ⨆ a : Fin (p + 1),
      ⨆ z : {z : Fin d → ZMod (Ls i) // 0 < sq (kBZ (Ls i) z) ∧ sq (kBZ (Ls i) z) ≤ Λ ^ 2},
        (((X i h).K a (kBZ (Ls i) z.1) / sq (kBZ (Ls i) z.1) : ℝ) : EReal)) atTop) (𝓝[>] (0 : ℝ)) ≤ (CF : EReal)) :
    StiffAt X Λ fun k => CF * sq k := by
  intro ε hε
  filter_upwards [eventually_lt_of_limsup_lt (hK.trans_lt (coe_lt_one_add_mul hCF hε))] with h hh
  filter_upwards [eventually_lt_of_limsup_lt hh] with i hi a z hz hz'
  have h0 := le_iSup (fun z : {z : Fin d → ZMod (Ls i) // 0 < sq (kBZ (Ls i) z) ∧ sq (kBZ (Ls i) z) ≤ Λ ^ 2} =>
    (((X i h).K a (kBZ (Ls i) z.1) / sq (kBZ (Ls i) z.1) : ℝ) : EReal)) ⟨z, hz, hz'⟩
  have h1 := (h0.trans (le_iSup (fun a : Fin (p + 1) =>
    ⨆ z : {z : Fin d → ZMod (Ls i) // 0 < sq (kBZ (Ls i) z) ∧ sq (kBZ (Ls i) z) ≤ Λ ^ 2},
      (((X i h).K a (kBZ (Ls i) z.1) / sq (kBZ (Ls i) z.1) : ℝ) : EReal)) a)).trans_lt hi
  have h2 := (div_lt_iff₀ hz).1 (EReal.coe_lt_coe_iff.1 h1)
  rw [← mul_assoc]
  exact h2.le

/-- **Theorem 3.3(1), stiffness hypothesis.** It is enough to bound `C_F^avg` in the limit. -/
theorem stiffAt_of_CFavg {d : ℕ} {Ls Ms : ℕ → ℕ} [∀ i, NeZero (Ls i)] {W : ℕ → Type}
    [∀ i, MeasurableSpace (W i)] {X : ∀ i, ℝ → Model p d (Site d (Ls i) (Ms i)) (W i)} (hX : LatticeFamily D Ls Ms W X)
    {CF Λ : ℝ} (hCF : 0 < CF) (hK : sigLim (fun i h => (X i h).CFavg) ≤ CF) : StiffAt X Λ fun k => CF * sq k := by
  intro ε hε
  filter_upwards [eventually_CFavg_lt hCF hε hK, self_mem_nhdsWithin] with h hh hpos
  filter_upwards [hh] with i hi a z hz _
  have h1 := K_le_CFavg (hX.admissible i h hpos) a (kBZ (Ls i) z)
  rw [← mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_right hi.le hz.le)

/-- **Theorem 3.3(4), stiffness hypothesis.** For off-lattice families it is enough to bound `C_F^avg` in the limit. -/
theorem fluidStiff_of_CFavg {d : ℕ} {Ns : ℕ → ℕ} {Lb : ℕ → ℝ} {W : ℕ → Type} [∀ i, MeasurableSpace (W i)]
    {X : ∀ i, ℝ → Model p d (Fin (Ns i)) (W i)} (hX : FluidFamily D Ns Lb W X) {CF Λ : ℝ} (hCF : 0 < CF)
    (hK : sigLim (fun i h => (X i h).CFavg) ≤ CF) : FluidStiff X Λ CF := by
  intro ε hε
  filter_upwards [eventually_CFavg_lt hCF hε hK, self_mem_nhdsWithin] with h hh hpos
  filter_upwards [hh] with i hi a k _ hk _
  have h1 := K_le_CFavg (hX.admissible i h hpos) a k
  rw [← mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_right hi.le hk.le)

/-- **Theorem 3.3(3), decay gives stiffness, `d = 1`, `2 ≤ ν < 3`.** The constant depends only on `c₀` and `ν`. -/
theorem decay_stiffness_power {ν c0 : ℝ} (hν : 2 ≤ ν) (hν' : ν < 3) (hc : 0 < c0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (W : Type) [MeasurableSpace W] (X : Model p 1 (Site 1 L 1) W),
      X.Admissible → X.IsLattice →
      (∀ a i j q, OnSph q.1 → i ≠ j → |X.dF a i j q| ≤ c0 * √(sq (X.dvec q.2 i j)) ^ (-ν)) →
      ∀ a k, X.K a k ≤ C * √(sq k) ^ (ν - 1) := by
  obtain ⟨C, hC, h⟩ := lattice_sum_power hν hν'
  refine ⟨c0 * C, mul_pos hc hC, fun L _ W _ X hX hL hdec a k => ?_⟩
  refine (K_le_of_decay hX hL a (hdec a) k).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h L k) hc.le

/-- **Theorem 3.3(3), decay gives stiffness, `(d, ν) = (1, 3)` and `(2, 4)`.** -/
theorem decay_stiffness_log {d : ℕ} (hd : d = 1 ∨ d = 2) {c0 Λ : ℝ} (hc : 0 < c0) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (W : Type) [MeasurableSpace W] (X : Model p d (Site d L 1) W),
      X.Admissible → X.IsLattice →
      (∀ a i j q, OnSph q.1 → i ≠ j → |X.dF a i j q| ≤ c0 * √(sq (X.dvec q.2 i j)) ^ (-((d : ℝ) + 2))) →
      ∀ a k, 0 < sq k → sq k ≤ Λ ^ 2 → X.K a k ≤ C * sq k * Real.log (Real.exp 1 * Λ / √(sq k)) := by
  obtain ⟨C, hC, h⟩ := lattice_sum_log hd hΛ
  refine ⟨c0 * C, mul_pos hc hC, fun L _ W _ X hX hL hdec a k hk hkΛ => ?_⟩
  refine (K_le_of_decay hX hL a (hdec a) k).trans ?_
  rw [mul_assoc c0 C, mul_assoc c0]
  exact mul_le_mul_of_nonneg_left (h L k hk hkΛ) hc.le

end Families

end NoneqMW
