-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Theorems.Thm31
public import NoneqMW.Theorems.Thm36FluidHard

/-!
# The positional information flow in coupled fluids (`n = 2`)

On the hard-core domain the boundary condition is the following. The positional current is bounded, extends
continuously to every configuration with exactly one contact, and has no normal component there. In the
mutual-information form of the flow the integral over the angles is taken first.
-/

@[expose] public section

open MeasureTheory Filter Topology Matrix
open scoped RealInnerProductSpace ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace NoneqMW

namespace Model

variable {L : ℝ} [Fact (0 < L)] {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : Model 0 d ι (Tor L d ι)}
  {Jr : ι → Fin d → Conf 0 ι × Tor L d ι → ℝ}

/-- **Theorem 3.6(2), full torus.** The real-space sum is the information flow, also in its mutual-information form. -/
theorem infoflow_torus [Nonempty ι] (hS : X.StationaryFluid Set.univ Jr) :
    -(1 / X.N * ∑ j, X.ex fun q => X.vel 0 j q * X.score 0 j q) = X.Idot Jr ∧
      X.Idot Jr = 1 / X.N * ∫ q, ∑ i, ∑ c,
        Jr i c q * dR i c (fun r => Real.log (X.dens q.1 r / (X.pr r * X.pth q.1))) q.2 ∂X.ref := by
  have hΩ : IsOpen (Set.univ : Set (Tor L d ι)) := isOpen_univ
  have hJ : NoFlux Set.univ (Jbar Jr) := noFlux_of_univ fun i c => (integral_slice hΩ (hS.current_smooth i c)).1
  refine ⟨hS.sum_eq_Idot MeasurableSet.univ fun s hs => noFlux_of_univ fun i c => (hS.current_smooth i c).torC hs, ?_⟩
  -- the pairing of the current with the marginal density of the positions is continuous on a compact set
  have hc : ContinuousOn (fun q : Conf 0 ι × Tor L d ι =>
      ∑ i, ∑ c, Jr i c q * dR i c (fun r => Real.log (X.pr r)) q.2) ({s | OnSph s} ×ˢ Set.univ) := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun c _ => ContinuousOn.mul ?_ ?_
    · exact (hS.current_smooth i c).continuousOn
    · exact (continuousOn_dR i c hΩ (hS.torC_log_pr hΩ)).comp continuousOn_snd fun q hq => hq.2
  have href := hS.ref_eq
  rw [Measure.restrict_univ] at href
  have hG : Integrable (fun q : Conf 0 ι × Tor L d ι =>
      ∑ i, ∑ c, Jr i c q * dR i c (fun r => Real.log (X.pr r)) q.2) X.ref := by
    have h1 : X.ref.restrict ({s | OnSph s} ×ˢ Set.univ) = X.ref := Measure.restrict_eq_self_of_ae_mem (by
      filter_upwards [ae_onSph_ref hS.admissible] with q hq using ⟨hq, Set.mem_univ _⟩)
    rw [← h1, href]
    exact hc.integrableOn_compact (isCompact_onSph.prod isCompact_univ)
  have hG0 : ∫ q, ∑ i, ∑ c, Jr i c q * dR i c (fun r => Real.log (X.pr r)) q.2 ∂X.ref = 0 := by
    have h1 := hS.integral_marginal hΩ hJ
    rw [Measure.restrict_univ] at h1
    rw [href] at hG ⊢
    rw [integral_prod_symm _ hG, ← h1]
    exact integral_congr_ae (Eventually.of_forall fun r => (hS.integral_Jr_log_pr (Set.mem_univ r)).2)
  have h2 := integral_sub hS.int_grad hG
  rw [hG0, sub_zero] at h2
  rw [Idot, ← h2]
  congr 1
  refine integral_congr_ae ?_
  have h3 : ∀ᵐ q ∂X.ref, 0 < X.pth q.1 := by
    rw [href]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_pth_pos hS.admissible)
  filter_upwards [ae_onSph_ref hS.admissible, h3] with q hq hq1
  exact (hS.sum_log_div hΩ hq hq1 (Set.mem_univ q.2)).symm

/-- **Theorem 3.6(2), hard core.** The same identities on the hard-core domain, for a bounded positional current that
extends continuously to every single-contact configuration with zero normal component. -/
theorem infoflow_hardCore [Nonempty ι] {rhc : ℝ} (h0 : 0 < rhc) (h1 : rhc < L / 2)
    (hS : X.StationaryFluid (hardCoreDomain rhc) Jr) {C : ℝ}
    (hb : ∀ i c s r, OnSph s → r ∈ hardCoreDomain rhc → |Jr i c (s, r)| ≤ C)
    (Jext : ι → Fin d → Conf 0 ι × Tor L d ι → ℝ)
    (hext : ∀ s r0 i j, OnSph s → SingleContact rhc r0 i j → ∀ i' c,
      Tendsto (Jr i' c) (𝓝[{q | OnSph q.1 ∧ q.2 ∈ hardCoreDomain rhc}] (s, r0)) (𝓝 (Jext i' c (s, r0))))
    (hnormal : ∀ s r0 i j, OnSph s → SingleContact rhc r0 i j →
      normalPart r0 i j (fun i' c => Jext i' c (s, r0)) = 0) :
    -(1 / X.N * ∑ j, X.ex fun q => X.vel 0 j q * X.score 0 j q) = X.Idot Jr ∧
      X.Idot Jr = 1 / X.N * ∫ r in hardCoreDomain rhc, ∫ s, ∑ i, ∑ c,
        Jr i c (s, r) * dR i c (fun r' => Real.log (X.dens s r' / (X.pr r' * X.pth s))) r ∂(sphPi 0 ι) := by
  have hΩ : IsOpen (hardCoreDomain rhc : Set (Tor L d ι)) := isOpen_hardCoreDomain rhc
  have hn := fun (s : Conf 0 ι) (hs : OnSph s) (r0 : Tor L d ι) (i j : ι) (h : SingleContact rhc r0 i j) =>
    tendsto_normal_Jr h0 h1 Jext hext hnormal hs h
  refine ⟨hS.sum_eq_Idot hΩ.measurableSet fun s hs => noFlux_of_hardCore h0 h1
    (fun i c => (hS.current_smooth i c).torC hs) (fun i c r hr => hb i c s r hs hr) (hn s hs), ?_⟩
  refine hS.Idot_eq_iterated hΩ (noFlux_of_hardCore h0 h1 (fun i c => (integral_slice hΩ (hS.current_smooth i c)).1)
    (fun i c r hr => abs_Jbar_le hb i c hr) fun r0 i j h => ?_)
  -- the normal part of the marginal current tends to zero by dominated convergence in the angles
  have h2 : Tendsto (fun r => ∫ s, normalPart r i j (fun i c => Jr i c (s, r)) ∂(sphPi 0 ι))
      (𝓝[hardCoreDomain rhc] r0) (𝓝 (∫ _, (0 : ℝ) ∂(sphPi 0 ι))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => d * (L / 2 * (C + C))) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr using (normalPart_Jbar hS hr i j).1.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r hr
      filter_upwards [ae_onSph] with s hs using abs_normalPart_le fun i c => hb i c s r hs hr
    · filter_upwards [ae_onSph] with s hs using hn s hs r0 i j h
  rw [integral_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr using (normalPart_Jbar hS hr i j).2.symm

/-- **Theorem 3.6(2), entropy balance.** `ṡ_θ = σ_θ - İ` with `σ_θ ≥ 0`, whenever the real-space sum is the information
flow. In particular `ṡ_θ < 0` certifies `İ > σ_θ ≥ 0`. -/
theorem entropy_balance [Nonempty ι] (hX : X.Admissible)
    (hI : -(1 / X.N * ∑ j, X.ex fun q => X.vel 0 j q * X.score 0 j q) = X.Idot Jr) :
    X.sdotTheta = X.sigS - X.Idot Jr ∧ 0 ≤ X.sigS ∧
      (X.sdotTheta < 0 → X.Idot Jr = X.sigS - X.sdotTheta ∧ X.sigS < X.Idot Jr) := by
  have hD := hX.D_pos
  have hN : 0 < X.N := by unfold N; exact_mod_cast Fintype.card_pos
  have h1 : ∀ j, X.ex (fun q => (X.drift 0 j q - X.h * q.1 j (Fin.succ 0)) * X.vel 0 j q) =
      X.D * X.ex (fun q => X.vel 0 j q * X.score 0 j q) + X.ex fun q => ‖X.v j q‖ ^ 2 := by
    intro j
    have h2 : Integrable (fun q => X.vel 0 j q * X.score 0 j q) X.law :=
      (memLp_vel hX 0 j).integrable_mul (memLp_score hX 0 j)
    rw [← ex_vel_sq_two hX j]
    simp only [ex]
    rw [← integral_const_mul, ← integral_add (h2.const_mul X.D) (memLp_vel hX 0 j).integrable_sq]
    refine integral_congr_ae ?_
    filter_upwards [ae_onSph_law hX] with q hq
    have h3 := score_drift_vel hX 0 j q hq
    linear_combination -X.vel 0 j q * h3
  have h4 : X.sdotTheta = X.sigS - X.Idot Jr := by
    rw [← hI, sdotTheta, sigS]
    simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    field_simp
    ring
  have h5 : 0 ≤ X.sigS := by
    unfold sigS
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => integral_nonneg fun q => by positivity)
  exact ⟨h4, h5, fun h => ⟨by linarith, by linarith⟩⟩

/-- `(D g) · (D⁻¹ u) = g · u` for a symmetric positive definite matrix `D`. -/
theorem mulVec_dotProduct_inv {ν : Type} [Fintype ν] [DecidableEq ν] {A : Matrix ν ν ℝ} (hA : A.PosDef) (g u : ν → ℝ) :
    (A *ᵥ g) ⬝ᵥ (A⁻¹ *ᵥ u) = g ⬝ᵥ u := by
  have h1 : Aᵀ = A := by
    have h := hA.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have h2 : A * A⁻¹ = 1 := mul_nonsing_inv A (isUnit_iff_ne_zero.2 hA.det_pos.ne')
  rw [dotProduct_mulVec, ← vecMul_transpose, h1, vecMul_vecMul, h2, vecMul_one]

/-- **Theorem 3.6(2), total balance.** Let the positional current be `J^r = G π - D_r ∇_r π` with a constant symmetric
positive definite diffusion matrix `D_r` on all positional coordinates, and let `v^r = J^r/π` be square integrable. Then
`ṡ_r = σ_r + İ`, and the sum of the two medium entropy production rates is the total rate `σ_θ + σ_r ≥ 0`. -/
theorem total_balance [Nonempty ι] {Ω : Set (Tor L d ι)} (hΩ : MeasurableSet Ω) (hS : X.StationaryFluid Ω Jr)
    (hI : -(1 / X.N * ∑ j, X.ex fun q => X.vel 0 j q * X.score 0 j q) = X.Idot Jr)
    (Dr : Matrix (ι × Fin d) (ι × Fin d) ℝ) (hDr : Dr.PosDef) (G : ι → Fin d → Conf 0 ι × Tor L d ι → ℝ)
    (hJ : ∀ i c s r, OnSph s → r ∈ Ω →
      Jr i c (s, r) = G i c (s, r) * X.dens s r - ∑ b : ι × Fin d, Dr (i, c) b * dR b.1 b.2 (X.dens s) r)
    (hv : ∀ i c, MemLp (fun q => Jr i c q / X.dens q.1 q.2) 2 X.law) :
    let u : Conf 0 ι × Tor L d ι → ι × Fin d → ℝ := fun q a => Jr a.1 a.2 q / X.dens q.1 q.2
    let sdotR := 1 / X.N * X.ex fun q => (fun a : ι × Fin d => G a.1 a.2 q) ⬝ᵥ (Dr⁻¹ *ᵥ u q)
    let sigR := 1 / X.N * X.ex fun q => u q ⬝ᵥ (Dr⁻¹ *ᵥ u q)
    sdotR = sigR + X.Idot Jr ∧ X.sdotTheta + sdotR = X.sigS + sigR ∧ 0 ≤ X.sigS + sigR := by
  intro u sdotR sigR
  have hX := hS.admissible
  have hN : 0 < X.N := by unfold N; exact_mod_cast Fintype.card_pos
  have hent := entropy_balance hX hI
  have hu : ∀ a, MemLp (fun q => u q a) 2 X.law := fun a => hv a.1 a.2
  have hv2 : Integrable (fun q => u q ⬝ᵥ (Dr⁻¹ *ᵥ u q)) X.law := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
    refine (((hu a).integrable_mul (hu b)).const_mul (Dr⁻¹ a b)).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.mul_apply]
    ring
  -- the pairing of the mean velocity with the gradient of the logarithm of the density
  have h1 : ∀ᵐ q ∂X.ref, X.dens q.1 q.2 • ∑ i, ∑ c, Jr i c q / X.dens q.1 q.2 *
      dR i c (fun r => Real.log (X.dens q.1 r)) q.2 =
        ∑ i, ∑ c, Jr i c q * dR i c (fun r => Real.log (X.dens q.1 r)) q.2 := by
    filter_upwards [ae_onSph_ref hX] with q hq
    have h2 := (hX.dens_pos q.1 q.2 hq).ne'
    simp only [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
    field_simp
  have h3 : Integrable (fun q => ∑ i, ∑ c, Jr i c q / X.dens q.1 q.2 *
      dR i c (fun r => Real.log (X.dens q.1 r)) q.2) X.law := by
    rw [integrable_law_iff hX]
    exact (integrable_congr h1).2 hS.int_grad
  have h4 : X.ex (fun q => ∑ i, ∑ c, Jr i c q / X.dens q.1 q.2 * dR i c (fun r => Real.log (X.dens q.1 r)) q.2) =
      ∫ q, ∑ i, ∑ c, Jr i c q * dR i c (fun r => Real.log (X.dens q.1 r)) q.2 ∂X.ref := by
    rw [ex_eq_ref hX]
    exact integral_congr_ae h1
  have h5 : X.ex (fun q => (fun a : ι × Fin d => G a.1 a.2 q) ⬝ᵥ (Dr⁻¹ *ᵥ u q)) =
      X.ex (fun q => u q ⬝ᵥ (Dr⁻¹ *ᵥ u q)) +
        ∫ q, ∑ i, ∑ c, Jr i c q * dR i c (fun r => Real.log (X.dens q.1 r)) q.2 ∂X.ref := by
    rw [← h4]
    simp only [ex]
    rw [← integral_add hv2 h3]
    refine integral_congr_ae ?_
    filter_upwards [ae_onSph_law hX, law_ac (hS.ae_mem hΩ)] with q hq hqΩ
    have h6 := (hX.dens_pos q.1 q.2 hq).ne'
    let g : ι × Fin d → ℝ := fun b => dR b.1 b.2 (fun r => Real.log (X.dens q.1 r)) q.2
    have h7 : ∀ b : ι × Fin d, dR b.1 b.2 (X.dens q.1) q.2 = X.dens q.1 q.2 * g b := by
      intro b
      simp only [g]
      rw [dR_log b.1 b.2 ((hS.dens_smooth.of_le (m := 1) (by norm_num)).torC hq) hqΩ h6]
      field_simp
    have h8 : (fun a : ι × Fin d => G a.1 a.2 q) = u q + Dr *ᵥ g := by
      funext a
      have h9 : Jr a.1 a.2 q = G a.1 a.2 q * X.dens q.1 q.2 - X.dens q.1 q.2 * (Dr *ᵥ g) a := by
        have h10 : X.dens q.1 q.2 * (Dr *ᵥ g) a = ∑ b : ι × Fin d, Dr a b * dR b.1 b.2 (X.dens q.1) q.2 := by
          simp only [mulVec, dotProduct, Finset.mul_sum, h7]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [h10]
        exact hJ a.1 a.2 q.1 q.2 hq hqΩ
      simp only [Pi.add_apply, u]
      rw [h9]
      field_simp
      ring
    have h11 : g ⬝ᵥ u q = ∑ i, ∑ c, Jr i c q / X.dens q.1 q.2 * dR i c (fun r => Real.log (X.dens q.1 r)) q.2 := by
      simp only [dotProduct, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [h8, add_dotProduct, mulVec_dotProduct_inv hDr, h11]
  have h10 : sdotR = sigR + X.Idot Jr := by
    simp only [sdotR, sigR, Idot]
    rw [h5]
    ring
  have h11 : 0 ≤ sigR := by
    refine mul_nonneg (by positivity) (integral_nonneg fun q => ?_)
    simpa using hDr.inv.posSemidef.dotProduct_mulVec_nonneg (u q)
  exact ⟨h10, by rw [hent.1, h10]; ring, add_nonneg hent.2.1 h11⟩

end Model

end NoneqMW
