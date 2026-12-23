-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Defs
public import NoneqMW.Proofs.Parseval
public import NoneqMW.Proofs.WaterFilling
public import NoneqMW.Analysis.Riemann

/-!
# From one mode to the thermodynamic limit
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace NoneqMW

theorem sq_nonneg' {d : ℕ} (k : Fin d → ℝ) : 0 ≤ sq k := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_sq {d : ℕ} : Continuous (sq : (Fin d → ℝ) → ℝ) := by unfold sq; fun_prop

theorem continuous_wf {s : ℝ} : Continuous fun x => wf x s := by unfold wf; fun_prop

section Finite

variable {p d L M : ℕ} [NeZero L] {W : Type} [MeasurableSpace W] {X : Model p d (Site d L M) W}

theorem ne_zero_of_sq_pos {z : Fin d → ZMod L} (h : 0 < sq (kBZ L z)) : z ≠ 0 := by
  rintro rfl
  rw [kBZ_zero] at h
  simp [sq] at h

/-- The Riemann-sum inequality in finite volume, for any set `T` of nonzero wavevectors. -/
theorem master_riemann_set (hX : X.Admissible) (hL : X.IsLattice) (hM : 0 < M) (hh : 0 < X.h) (hm : 0 < X.mag) {y : ℝ}
    (hy : 0 < y) (T : Finset (Fin d → ZMod L)) (hT : ∀ z ∈ T, z ≠ 0) (g : (Fin d → ℝ) → ℝ)
    (hg : ∀ z ∈ T, 0 ≤ g (kBZ L z)) (hK : ∀ (a : Fin (p + 1)), ∀ z ∈ T, X.K a (kBZ L z) ≤ g (kBZ L z)) :
    (p + 1) * (1 / (L : ℝ) ^ d * ∑ z ∈ T, wf ((g (kBZ L z) + X.h) / X.D) y) ≤
      M * (1 - X.mag ^ 2) / X.mag ^ 2 + M * X.sigFluct / (X.D * y ^ 2) := by
  have hD := hX.D_pos
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := by have := NeZero.pos L; positivity
  have hm1 : X.mag ≤ 1 := (abs_le.1 (Model.abs_mag_le hX)).2
  have hmode : ∀ z : Fin d → ZMod L, IsMode X.Len (kBZ L z) := fun z => by rw [hL.1]; exact isMode_kBZ z
  have h1 : ∀ a : Fin (p + 1), ∑ z ∈ T, wf ((g (kBZ L z) + X.h) / X.D) y ≤ ∑ z : Fin d → ZMod L with z ≠ 0,
        (X.chi a (kBZ L z) / X.mag ^ 2 + X.Sv a (kBZ L z) / (X.D ^ 2 * y ^ 2)) := by
    intro a
    refine (Finset.sum_le_sum fun z hz => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => ?_)
    · have hg0 := hg z hz
      refine Model.mode_bound hX a _ (hmode z) (by positivity) hy hm ?_
      refine div_le_div_of_nonneg_right (add_le_add (max_le (hK a z hz) hg0) ?_) hD.le
      nlinarith
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ z, hT z hz⟩
    · have := Model.chi_nonneg (X := X) a (kBZ L z)
      have := Model.Sv_nonneg (X := X) a (kBZ L z)
      positivity
  have h2 := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin (p + 1)))) => h1 a
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  simp only [Finset.sum_add_distrib, ← Finset.sum_div] at h2
  have h3 := Model.parseval_chi_aux hX hL hM
  have h4 := Model.parseval_Sv_aux hX hL hM
  set A := ∑ a, ∑ z : Fin d → ZMod L with z ≠ 0, X.chi a (kBZ L z)
  set B := ∑ a, ∑ z : Fin d → ZMod L with z ≠ 0, X.Sv a (kBZ L z)
  set S := ∑ z ∈ T, wf ((g (kBZ L z) + X.h) / X.D) y
  push_cast at h2
  calc (p + 1 : ℝ) * (1 / (L : ℝ) ^ d * S) = 1 / (L : ℝ) ^ d * ((p + 1) * S) := by ring
    _ ≤ 1 / (L : ℝ) ^ d * (A / X.mag ^ 2 + B / (X.D ^ 2 * y ^ 2)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (1 / (L : ℝ) ^ d * A) / X.mag ^ 2 + (1 / ((L : ℝ) ^ d * X.D) * B) / (X.D * y ^ 2) := by field_simp
    _ ≤ M * (1 - X.mag ^ 2) / X.mag ^ 2 + M * X.sigFluct / (X.D * y ^ 2) := by gcongr

/-- **The Riemann-sum inequality in finite volume.** -/
theorem master_riemann (hX : X.Admissible) (hL : X.IsLattice) (hM : 0 < M) (hh : 0 < X.h) (hm : 0 < X.mag) {Λ y : ℝ}
    (hy : 0 < y) (g : (Fin d → ℝ) → ℝ) (hg : ∀ k, sq k ≤ Λ ^ 2 → 0 ≤ g k)
    (hK : ∀ (a : Fin (p + 1)) (z : Fin d → ZMod L), 0 < sq (kBZ L z) → sq (kBZ L z) ≤ Λ ^ 2 →
      X.K a (kBZ L z) ≤ g (kBZ L z)) :
    (p + 1) * (1 / (L : ℝ) ^ d * ∑ z : Fin d → ZMod L with 0 < sq (kBZ L z) ∧ sq (kBZ L z) ≤ Λ ^ 2,
      wf ((g (kBZ L z) + X.h) / X.D) y) ≤ M * (1 - X.mag ^ 2) / X.mag ^ 2 + M * X.sigFluct / (X.D * y ^ 2) := by
  refine master_riemann_set hX hL hM hh hm hy _ (fun z hz => ?_) g (fun z hz => ?_) fun a z hz => ?_
  all_goals rw [Finset.mem_filter] at hz
  · exact ne_zero_of_sq_pos hz.2.1
  · exact hg _ hz.2.2
  · exact hK a z hz.2.1 hz.2.2

/-- `I ≤ C |k|² + 2h/D` under the hypotheses of the no-go theorem. -/
theorem I_le_of_conserved (hX : X.Admissible) (hh : 0 ≤ X.h) (a : Fin (p + 1)) {k : Fin d → ℝ} (hk : IsMode X.Len k)
    {CF Cv : ℝ} (h1 : X.K a k ≤ CF * sq k) (h2 : X.Sv a k ≤ Cv * sq k) :
    X.I a k ≤ (Cv / X.D ^ 2 + 2 * CF / X.D) * sq k + 2 * X.h / X.D := by
  have hD := hX.D_pos
  have h3 := Model.fisher_identity_aux hX a k hk
  have h4 := Model.P_sq_le hX a k
  have hI := Model.I_nonneg (X := X) a k
  have hS := Model.Sv_nonneg (X := X) a k
  have hm1 : X.mag ≤ 1 := (abs_le.1 (Model.abs_mag_le hX)).2
  have h5 : X.P a k ≤ X.D / 2 * X.I a k + X.Sv a k / (2 * X.D) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have : X.Sv a k * X.I a k ≤ (X.D / 2 * X.I a k + X.Sv a k / (2 * X.D)) ^ 2 := by
      have e : (X.D / 2 * X.I a k + X.Sv a k / (2 * X.D)) ^ 2 - X.Sv a k * X.I a k =
          (X.D / 2 * X.I a k - X.Sv a k / (2 * X.D)) ^ 2 := by field_simp; ring
      nlinarith [sq_nonneg (X.D / 2 * X.I a k - X.Sv a k / (2 * X.D))]
    exact h4.trans this
  have h6 : X.h * X.mag ≤ X.h := by nlinarith
  have h7 : X.Sv a k / (2 * X.D) ≤ Cv * sq k / (2 * X.D) := by gcongr
  have h8 : X.D / 2 * X.I a k ≤ CF * sq k + X.h + Cv * sq k / (2 * X.D) := by linarith
  have h9 : X.I a k ≤ 2 / X.D * (CF * sq k + X.h + Cv * sq k / (2 * X.D)) := by
    calc X.I a k = 2 / X.D * (X.D / 2 * X.I a k) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h8 (by positivity)
  refine h9.trans (le_of_eq ?_)
  field_simp
  ring

/-- The finite-volume inequality behind the no-go theorem. -/
theorem no_go_finite (hX : X.Admissible) (hL : X.IsLattice) (hM : 0 < M) (hh : 0 < X.h) {CF Cv Λ : ℝ} (hCF : 0 ≤ CF)
    (hCv : 0 ≤ Cv)
    (hyp : ∀ (a : Fin (p + 1)) (z : Fin d → ZMod L), 0 < sq (kBZ L z) → sq (kBZ L z) ≤ Λ ^ 2 →
      X.K a (kBZ L z) ≤ CF * sq (kBZ L z) ∧ X.Sv a (kBZ L z) ≤ Cv * sq (kBZ L z)) :
    X.mag ^ 2 * (1 / (L : ℝ) ^ d * ∑ z : Fin d → ZMod L with 0 < sq (kBZ L z) ∧ sq (kBZ L z) ≤ Λ ^ 2,
      1 / ((Cv / X.D ^ 2 + 2 * CF / X.D) * sq (kBZ L z) + 2 * X.h / X.D)) ≤ M := by
  have hD := hX.D_pos
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := by have := NeZero.pos L; positivity
  have hmode : ∀ z : Fin d → ZMod L, IsMode X.Len (kBZ L z) := fun z => by rw [hL.1]; exact isMode_kBZ z
  set S := ∑ z : Fin d → ZMod L with 0 < sq (kBZ L z) ∧ sq (kBZ L z) ≤ Λ ^ 2,
      1 / ((Cv / X.D ^ 2 + 2 * CF / X.D) * sq (kBZ L z) + 2 * X.h / X.D) with hS
  have h1 : X.mag ^ 2 * S ≤ ∑ z : Fin d → ZMod L with z ≠ 0, X.chi 0 (kBZ L z) := by
    rw [hS, Finset.mul_sum]
    refine (Finset.sum_le_sum fun z hz => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => Model.chi_nonneg 0 _)
    · rw [Finset.mem_filter] at hz
      obtain ⟨hK, hSv⟩ := hyp 0 z hz.2.1 hz.2.2
      have h2 := I_le_of_conserved hX hh.le 0 (hmode z) hK hSv
      have h3 := Model.cramer_rao_aux hX 0 (kBZ L z)
      have h4 := Model.chi_nonneg (X := X) 0 (kBZ L z)
      have h5 : 0 < (Cv / X.D ^ 2 + 2 * CF / X.D) * sq (kBZ L z) + 2 * X.h / X.D := by
        have := hz.2.1; positivity
      rw [mul_one_div, div_le_iff₀ h5]
      exact h3.trans (mul_le_mul_of_nonneg_left h2 h4)
    · rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, ne_zero_of_sq_pos hz.2.1⟩
  have h2 : ∑ z : Fin d → ZMod L with z ≠ 0, X.chi 0 (kBZ L z) ≤
      ∑ a : Fin (p + 1), ∑ z : Fin d → ZMod L with z ≠ 0, X.chi a (kBZ L z) :=
    Finset.single_le_sum (f := fun a : Fin (p + 1) => ∑ z : Fin d → ZMod L with z ≠ 0, X.chi a (kBZ L z))
      (fun a _ => Finset.sum_nonneg fun z _ => Model.chi_nonneg a _) (Finset.mem_univ 0)
  have h3 := Model.parseval_chi_aux hX hL hM
  calc X.mag ^ 2 * (1 / (L : ℝ) ^ d * S) = 1 / (L : ℝ) ^ d * (X.mag ^ 2 * S) := by ring
    _ ≤ 1 / (L : ℝ) ^ d * ∑ a : Fin (p + 1), ∑ z : Fin d → ZMod L with z ≠ 0, X.chi a (kBZ L z) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ ≤ M * (1 - X.mag ^ 2) := h3
    _ ≤ M := by nlinarith [sq_nonneg X.mag, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]

end Finite

section Limit

variable {p d : ℕ} {D : ℝ} {Ls : ℕ → ℕ} [∀ i, NeZero (Ls i)] {W : ℕ → Type} [∀ i, MeasurableSpace (W i)]

/-- `φ(t) = c (1 - t²)/t²` decreases on `(0, 1]`. -/
theorem phi_antitone {c : ℝ} (hc : 0 ≤ c) : AntitoneOn (fun t : ℝ => c * (1 - t ^ 2) / t ^ 2) (Set.Ioc 0 1) := by
  intro s hs t ht hst
  have h : ∀ r : ℝ, 0 < r → c * (1 - r ^ 2) / r ^ 2 = c * (1 / r ^ 2 - 1) := fun r hr => by field_simp
  simp only [h s hs.1, h t ht.1]
  have hs0 := hs.1
  gcongr

theorem phi_continuousOn (c : ℝ) : ContinuousOn (fun t : ℝ => c * (1 - t ^ 2) / t ^ 2) (Set.Ioc 0 1) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
  have := ht.1; positivity

theorem noise_pos {M : ℕ} {X : ∀ i, ℝ → Model p d (Site d (Ls i) M) (W i)}
    (hX : LatticeFamily D Ls (fun _ => M) W X) : 0 < D := by
  rw [← hX.noise 0 1 one_pos]; exact (hX.admissible 0 1 one_pos).D_pos

/-- The thermodynamic limit at a slightly larger stiffness. -/
theorem family_bound_eps (hd : 0 < d) {M : ℕ} {X : ∀ i, ℝ → Model p d (Site d (Ls i) M) (W i)}
    (hX : LatticeFamily D Ls (fun _ => M) W X) {m Λ y ε : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hΛ : 0 < Λ)
    (hΛ' : Λ ≤ Real.pi) (hy : 0 < y) (hε : 0 < ε) (g : (Fin d → ℝ) → ℝ) (hgc : Continuous g)
    (hg : ∀ k, sq k ≤ Λ ^ 2 → 0 ≤ g k) (hK : StiffAt X Λ g) :
    ((((1 / (2 * Real.pi) ^ d * ∫ k in {k : Fin d → ℝ | sq k ≤ Λ ^ 2}, wf ((1 + ε) * g k / D) y) -
      M / (p + 1) * (1 - m ^ 2) / m ^ 2) / (M / ((p + 1) * D * y ^ 2)) : ℝ) : EReal) ≤
        sigLim fun i h => (X i h).sigFluct := by
  have hD := noise_pos hX
  have hM : 0 < M := hX.layers 0
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hpos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  refine limit_passage (φ := fun t => M / (p + 1) * (1 - t ^ 2) / t ^ 2)
    (R := fun i h => 1 / (Ls i : ℝ) ^ d * ∑ z : Fin d → ZMod (Ls i) with
      0 < sq (kBZ (Ls i) z) ∧ sq (kBZ (Ls i) z) ≤ Λ ^ 2, wf (((1 + ε) * g (kBZ (Ls i) z) + h) / D) y)
    (Rh := fun h => 1 / (2 * Real.pi) ^ d * ∫ k in {k : Fin d → ℝ | sq k ≤ Λ ^ 2}, wf (((1 + ε) * g k + h) / D) y)
    hm.1 hm.2.1 (by positivity) ?_ hm.2.2 (phi_antitone (by positivity)) (phi_continuousOn _) ?_ ?_ ?_
  · filter_upwards [hpos] with h hh i using Model.abs_mag_le (hX.admissible i h hh)
  · filter_upwards [hpos, hK ε hε] with h hh hKh
    filter_upwards [hKh] with i hKi hmi
    have h1 := master_riemann (hX.admissible i h hh) (hX.lattice i h hh) hM (by rw [hX.field i h hh]; exact hh) hmi hy
      (fun k => (1 + ε) * g k) (fun k hk => mul_nonneg (by positivity) (hg k hk)) hKi
    rw [hX.field i h hh, hX.noise i h hh] at h1
    have hp : (0 : ℝ) < p + 1 := by positivity
    rw [← mul_le_mul_iff_right₀ hp]
    refine h1.trans (le_of_eq ?_)
    field_simp
  · filter_upwards [hpos] with h hh
    exact tendsto_riemann_lattice hd Ls hX.side hΛ hΛ' (fun k => wf (((1 + ε) * g k + h) / D) y)
      (continuous_wf.comp (by fun_prop))
  · refine Tendsto.const_mul _ ?_
    have h1 := tendsto_integral_wf (l := 𝓝[>] (0 : ℝ)) (Λ := Λ) hy (fun h k => ((1 + ε) * g k + max h 0) / D)
      (fun k => (1 + ε) * g k / D) (fun h => by fun_prop)
      (fun h k hk => div_nonneg (add_nonneg (mul_nonneg (by positivity) (hg k hk)) (le_max_right _ _)) hD.le) (fun k _ => by
        have h2 : Tendsto (fun h : ℝ => ((1 + ε) * g k + max h 0) / D) (𝓝 0) (𝓝 (((1 + ε) * g k + max 0 0) / D)) :=
          Continuous.tendsto (by fun_prop) 0
        rw [max_self, add_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds)
    refine h1.congr' ?_
    filter_upwards [hpos] with h hh
    simp only [max_eq_left hh.le]

/-- **The master inequality in the thermodynamic limit.** -/
theorem family_bound (hd : 0 < d) {M : ℕ} {X : ∀ i, ℝ → Model p d (Site d (Ls i) M) (W i)}
    (hX : LatticeFamily D Ls (fun _ => M) W X) {m Λ y : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hΛ : 0 < Λ)
    (hΛ' : Λ ≤ Real.pi) (hy : 0 < y) (g : (Fin d → ℝ) → ℝ) (hgc : Continuous g)
    (hg : ∀ k, sq k ≤ Λ ^ 2 → 0 ≤ g k) (hK : StiffAt X Λ g) {σ : ℝ}
    (hσ : sigLim (fun i h => (X i h).sigFluct) = σ) :
    1 / (2 * Real.pi) ^ d * ∫ k in {k : Fin d → ℝ | sq k ≤ Λ ^ 2}, wf (g k / D) y ≤
      M * ((1 - m ^ 2) / ((p + 1) * m ^ 2)) + M * σ / ((p + 1) * D * y ^ 2) := by
  have hD := noise_pos hX
  have hM' : (0 : ℝ) < M := by exact_mod_cast hX.layers 0
  have h1 : ∀ ε : ℝ, 0 < ε → 1 / (2 * Real.pi) ^ d * ∫ k in {k : Fin d → ℝ | sq k ≤ Λ ^ 2}, wf ((1 + ε) * g k / D) y ≤
      M * ((1 - m ^ 2) / ((p + 1) * m ^ 2)) + M * σ / ((p + 1) * D * y ^ 2) := by
    intro ε hε
    have h := family_bound_eps hd hX hm hΛ hΛ' hy hε g hgc hg hK
    rw [hσ, EReal.coe_le_coe_iff, div_le_iff₀ (by positivity)] at h
    have e1 : M / (p + 1) * (1 - m ^ 2) / m ^ 2 = M * ((1 - m ^ 2) / ((p + 1) * m ^ 2)) := by
      have := hm.1; field_simp
    have e2 : σ * (M / ((p + 1) * D * y ^ 2)) = M * σ / ((p + 1) * D * y ^ 2) := by ring
    rw [e1, e2] at h
    linarith
  have h2 := tendsto_integral_wf (l := 𝓝[>] (0 : ℝ)) (Λ := Λ) hy (fun ε k => (1 + max ε 0) * g k / D)
    (fun k => g k / D) (fun ε => by fun_prop)
    (fun ε k hk => div_nonneg (mul_nonneg (by positivity) (hg k hk)) hD.le) (fun k _ => by
      have h2 : Tendsto (fun ε : ℝ => (1 + max ε 0) * g k / D) (𝓝 0) (𝓝 ((1 + max 0 0) * g k / D)) :=
        Continuous.tendsto (by fun_prop) 0
      rw [max_self, add_zero, one_mul] at h2
      exact h2.mono_left nhdsWithin_le_nhds)
  refine le_of_tendsto (h2.const_mul (1 / (2 * Real.pi) ^ d)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [max_eq_left (le_of_lt hε)]
  exact h1 ε hε

/-- A lower bound that holds for every finite value of the limit holds in the extended reals. -/
theorem family_ereal (hd : 0 < d) {M : ℕ} {X : ∀ i, ℝ → Model p d (Site d (Ls i) M) (W i)}
    (hX : LatticeFamily D Ls (fun _ => M) W X) {m Λ : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hΛ : 0 < Λ)
    (hΛ' : Λ ≤ Real.pi) (g : (Fin d → ℝ) → ℝ) (hgc : Continuous g) (hg : ∀ k, sq k ≤ Λ ^ 2 → 0 ≤ g k)
    (hK : StiffAt X Λ g) {b : ℝ} (H : ∀ σ : ℝ, sigLim (fun i h => (X i h).sigFluct) = σ → b ≤ σ) :
    (b : EReal) ≤ sigLim fun i h => (X i h).sigFluct := by
  have h := family_bound_eps hd hX hm hΛ hΛ' one_pos one_pos g hgc hg hK
  induction hs : sigLim (fun i h => (X i h).sigFluct) with
  | bot => rw [hs] at h; exact absurd (le_bot_iff.1 h) (EReal.coe_ne_bot _)
  | top => exact le_top
  | coe σ => exact EReal.coe_le_coe_iff.2 (H σ hs)

end Limit

end NoneqMW
