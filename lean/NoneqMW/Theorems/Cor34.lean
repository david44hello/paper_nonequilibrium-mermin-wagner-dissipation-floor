-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Proofs.LatticeBounds
public import NoneqMW.Analysis.Watson

/-!
# The square lattice: bounds on the full Brillouin zone
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace NoneqMW

/-- Dominated convergence for `wf` on the zone. -/
theorem tendsto_integral_wf_zone {β : Type} {l : Filter β} [l.IsCountablyGenerated] {s : ℝ} (hs : 0 < s)
    (x : β → (Fin 2 → ℝ) → ℝ) (x0 : (Fin 2 → ℝ) → ℝ) (hc : ∀ i, Continuous (x i)) (h0 : ∀ i k, 0 ≤ x i k)
    (hx : ∀ k, Tendsto (fun i => x i k) l (𝓝 (x0 k))) :
    Tendsto (fun i => ∫ k in zone, wf (x i k) s) l (𝓝 (∫ k in zone, wf (x0 k) s)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 / s ^ 2 * s) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun i => (continuous_wf.comp (hc i)).aestronglyMeasurable
  · refine Eventually.of_forall fun i => Eventually.of_forall fun k => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Riem.wf_nonneg _)]
    exact Riem.wf_le hs (h0 i k)
  · exact integrableOn_const Watson.volume_zone_lt_top.ne
  · exact Eventually.of_forall fun k => (continuous_wf.tendsto _).comp (hx k)

/-- The bound at one value of `s`, in the extended real numbers. -/
theorem watson_bound_at {p : ℕ} {D : ℝ} {Ls : ℕ → ℕ} [∀ i, NeZero (Ls i)] {W : ℕ → Type}
    [∀ i, MeasurableSpace (W i)] {X : ∀ i, ℝ → Model p 2 (Site 2 (Ls i) 1) (W i)}
    (hX : LatticeFamily D Ls (fun _ => 1) W X) {m CF : ℝ} (hm : HasOrder (fun i h => (X i h).mag) m) (hCF : 0 < CF)
    (hK : ∀ i h, 0 < h → ∀ (a : Fin (p + 1)) (z : Fin 2 → ZMod (Ls i)),
      (X i h).K a (kBZ (Ls i) z) ≤ CF * lamSq (kBZ (Ls i) z)) {s : ℝ} (hs : 0 < s) :
    (((p + 1) * D * s ^ 2 * (1 / (2 * Real.pi) ^ 2 * (∫ k in zone, wf (CF * lamSq k / D) s) -
      (1 - m ^ 2) / ((p + 1) * m ^ 2)) : ℝ) : EReal) ≤ sigLim fun i h => (X i h).sigFluct := by
  have hD := noise_pos hX
  have hp : (0 : ℝ) < p + 1 := by positivity
  have hm0 := hm.1
  have hlam : ∀ k, 0 ≤ CF * lamSq k := fun k => mul_nonneg hCF.le (Watson.lamSq_nonneg k)
  have hlc : Continuous fun k => CF * lamSq k := continuous_const.mul Watson.continuous_lamSq
  have hpos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  have main := limit_passage (mN := fun i h => (X i h).mag) (sN := fun i h => (X i h).sigFluct)
    (φ := fun t => 1 / (p + 1) * (1 - t ^ 2) / t ^ 2) (b := 1 / ((p + 1) * D * s ^ 2))
    (R := fun i h => 1 / (Ls i : ℝ) ^ 2 * ∑ z : Fin 2 → ZMod (Ls i) with z ≠ 0,
      wf ((CF * lamSq (kBZ (Ls i) z) + h) / D) s)
    (Rh := fun h => 1 / (2 * Real.pi) ^ 2 * ∫ k in zone, wf ((CF * lamSq k + h) / D) s)
    (R0 := 1 / (2 * Real.pi) ^ 2 * ∫ k in zone, wf (CF * lamSq k / D) s)
    hm.1 hm.2.1 (by positivity) ?_ hm.2.2 (phi_antitone (by positivity)) (phi_continuousOn _) ?_ ?_ ?_
  · refine le_trans (le_of_eq ?_) main
    congr 1
    field_simp
  · filter_upwards [hpos] with h hh i using Model.abs_mag_le (hX.admissible i h hh)
  · filter_upwards [hpos] with h hh
    refine Eventually.of_forall fun i hmi => ?_
    have h1 := master_riemann_set (hX.admissible i h hh) (hX.lattice i h hh) one_pos
      (by rw [hX.field i h hh]; exact hh) hmi hs (Finset.univ.filter fun z => z ≠ 0)
      (fun z hz => (Finset.mem_filter.1 hz).2) (fun k => CF * lamSq k) (fun z _ => hlam _)
      fun a z _ => hK i h hh a z
    rw [hX.field i h hh, hX.noise i h hh] at h1
    rw [← mul_le_mul_iff_right₀ hp]
    refine h1.trans (le_of_eq ?_)
    push_cast
    field_simp
  · filter_upwards [hpos] with h hh
    exact tendsto_riemann_zone Ls hX.side (fun k => wf ((CF * lamSq k + h) / D) s)
      (continuous_wf.comp ((hlc.add_const h).div_const D))
  · refine Tendsto.const_mul _ ?_
    have h1 := tendsto_integral_wf_zone (l := 𝓝[>] (0 : ℝ)) hs (fun h k => (CF * lamSq k + max h 0) / D)
      (fun k => CF * lamSq k / D) (fun h => (hlc.add_const _).div_const D)
      (fun h k => div_nonneg (add_nonneg (hlam k) (le_max_right _ _)) hD.le) (fun k => by
        have h2 : Tendsto (fun h : ℝ => (CF * lamSq k + max h 0) / D) (𝓝 0) (𝓝 ((CF * lamSq k + max 0 0) / D)) :=
          Continuous.tendsto (by fun_prop) 0
        rw [max_self, add_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds)
    refine h1.congr' ?_
    filter_upwards [hpos] with h hh
    simp only [max_eq_left hh.le]

/-- **Corollary 3.4, bound.** With `K_α(k) ≤ λ(k)` on the whole zone the dissipation is at least `sigZ2`. -/
theorem watson_bound {p : ℕ} {D : ℝ} {Ls : ℕ → ℕ} [∀ i, NeZero (Ls i)] {W : ℕ → Type} [∀ i, MeasurableSpace (W i)]
    {X : ∀ i, ℝ → Model p 2 (Site 2 (Ls i) 1) (W i)} (hX : LatticeFamily D Ls (fun _ => 1) W X) {m CF : ℝ}
    (hm : HasOrder (fun i h => (X i h).mag) m) (hCF : 0 < CF)
    (hK : ∀ i h, 0 < h → ∀ (a : Fin (p + 1)) (z : Fin 2 → ZMod (Ls i)),
      (X i h).K a (kBZ (Ls i) z) ≤ CF * lamSq (kBZ (Ls i) z)) :
    ((sigZ2 (p + 1) CF D m : ℝ) : EReal) ≤ sigLim fun i h => (X i h).sigFluct := by
  have H := fun (s : {s : ℝ // 0 < s}) => watson_bound_at hX hm hCF hK s.2
  have hne : Nonempty {s : ℝ // 0 < s} := ⟨⟨1, one_pos⟩⟩
  induction hs : sigLim (fun i h => (X i h).sigFluct) with
  | bot =>
    have h1 := H ⟨1, one_pos⟩
    rw [hs] at h1
    exact absurd (le_bot_iff.1 h1) (EReal.coe_ne_bot _)
  | top => exact le_top
  | coe σ =>
    refine EReal.coe_le_coe_iff.2 (ciSup_le fun s => ?_)
    have h1 := H s
    rw [hs] at h1
    exact EReal.coe_le_coe_iff.1 h1

/-- `sigZ2` in terms of the one-parameter function `PhiZ`. -/
theorem sigZ2_eq {n1 C D m : ℝ} (hn : 0 < n1) (hC : 0 < C) (hD : 0 < D) (hm : 0 < m) (hm1 : m < 1) :
    sigZ2 n1 C D m = n1 * C * PhiZ (alphaW n1 C D m) := by
  have h1 : 0 < 1 - m ^ 2 := by nlinarith
  rw [sigZ2, scaling_PhiZ hn hC hD (by positivity), alphaW]
  congr 2
  field_simp

/-- **Corollary 3.4, comparison.** The bound on the full zone is at least the bound on an inscribed disk. -/
theorem sigDisk_le_sigZ2 {n1 C D Λ m : ℝ} (hn : 0 < n1) (hC : 0 < C) (hD : 0 < D) (hΛ : 0 < Λ) (hΛ' : Λ ≤ Real.pi)
    (hm : 0 < m) (hm1 : m < 1) : sigDisk n1 C D Λ m ≤ sigZ2 n1 C D m := by
  have h1 : 0 < 1 - m ^ 2 := by nlinarith
  rw [sigZ2_eq hn hC hD hm hm1]
  have h := disk_le_PhiZ (α := alphaW n1 C D m) (by unfold alphaW; positivity) hΛ hΛ'
  have e : 2 * alphaW n1 C D m = 8 * Real.pi * C * (1 - m ^ 2) / (n1 * D * m ^ 2) := by unfold alphaW; ring
  rw [e] at h
  calc sigDisk n1 C D Λ m = n1 * C * (Λ ^ 4 / (2 * Real.pi) *
        (1 / (Real.exp (8 * Real.pi * C * (1 - m ^ 2) / (n1 * D * m ^ 2)) - 1))) := by unfold sigDisk; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem alphaW_pos {n1 C D m : ℝ} (hn : 0 < n1) (hC : 0 < C) (hD : 0 < D) (hm : 0 < m) (hm1 : m < 1) :
    0 < alphaW n1 C D m := by
  have h1 : 0 < 1 - m ^ 2 := by nlinarith
  unfold alphaW
  positivity

theorem two_alphaW (n1 C D m : ℝ) :
    8 * Real.pi * C * (1 - m ^ 2) / (n1 * D * m ^ 2) = 2 * alphaW n1 C D m := by
  unfold alphaW; ring

/-- `e^{2α} - 1 = e^{2α} (1 - e^{-2α})` -/
theorem exp_two_sub_one (α : ℝ) : Real.exp (2 * α) - 1 = Real.exp (2 * α) * (1 - Real.exp (-(2 * α))) := by
  rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem tendsto_one_sub_exp : Tendsto (fun α : ℝ => 1 - Real.exp (-(2 * α))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun α : ℝ => 2 * α) atTop atTop := tendsto_id.const_mul_atTop two_pos
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_sub 1

/-- The ratio of the bound on the zone and the bound on a disk is a function of `α`. -/
theorem ratio_eq {n1 C D Λ m : ℝ} (hn : 0 < n1) (hC : 0 < C) (hD : 0 < D) (hΛ : 0 < Λ) (hm : 0 < m) (hm1 : m < 1) :
    sigZ2 n1 C D m / sigDisk n1 C D Λ m = PhiZ (alphaW n1 C D m) * Real.exp (2 * alphaW n1 C D m) *
      (1 - Real.exp (-(2 * alphaW n1 C D m))) * (2 * Real.pi / Λ ^ 4) := by
  have hα := alphaW_pos hn hC hD hm hm1
  rw [sigZ2_eq hn hC hD hm hm1, sigDisk, two_alphaW]
  generalize alphaW n1 C D m = α at *
  have h1 : 0 < Real.exp (2 * α) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 (by linarith))
  rw [mul_assoc (PhiZ α), ← exp_two_sub_one]
  generalize Real.exp (2 * α) - 1 = q at *
  field_simp

/-- The quotient of the disk bound and its form in terms of `x_*` is `1 - e^{-2α}`. -/
theorem matching_eq {n1 C D Λ m : ℝ} (hn : 0 < n1) (hC : 0 < C) (hD : 0 < D) (hΛ : 0 < Λ) (hm : 0 < m)
    (hm1 : m < 1) :
    sigDisk n1 C D Λ m / (n1 * D ^ 2 / (8 * Real.pi * C) *
      (C * Λ ^ 2 / D / Real.sinh (alphaW n1 C D m)) ^ 2) = 1 - Real.exp (-(2 * alphaW n1 C D m)) := by
  have hα := alphaW_pos hn hC hD hm hm1
  rw [sigDisk, two_alphaW]
  generalize alphaW n1 C D m = α at *
  have hs : 0 < Real.sinh α := Real.sinh_pos_iff.2 hα
  have h1 : 0 < Real.exp (2 * α) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 (by linarith))
  have h2 : 4 * Real.sinh α ^ 2 = (Real.exp (2 * α) - 1) * (1 - Real.exp (-(2 * α))) := by
    have e1 : Real.exp (2 * α) = Real.exp α ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have e2 : Real.exp (-(2 * α)) = Real.exp (-α) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e3 : Real.exp α * Real.exp (-α) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Real.sinh_eq, e1, e2]
    linear_combination (Real.exp α * Real.exp (-α) - 1) * e3
  have h3 : n1 * C * Λ ^ 4 / (2 * Real.pi) * (1 / (Real.exp (2 * α) - 1)) / (n1 * D ^ 2 / (8 * Real.pi * C) *
      (C * Λ ^ 2 / D / Real.sinh α) ^ 2) = 4 * Real.sinh α ^ 2 / (Real.exp (2 * α) - 1) := by
    generalize Real.exp (2 * α) - 1 = q at *
    field_simp
    ring
  rw [h3, h2, mul_div_cancel_left₀ _ h1.ne']

section Asymptotics

variable {β : Type} {l : Filter β} {n1 C D m : β → ℝ}

/-- **Corollary 3.4, amplification.** Along any parameters with `α → ∞` the ratio of the two bounds tends to
`1024/Λ⁴`. -/
theorem watson_ratio (hn : ∀ i, 0 < n1 i) (hC : ∀ i, 0 < C i) (hD : ∀ i, 0 < D i) (hm : ∀ i, 0 < m i)
    (hm1 : ∀ i, m i < 1) (hα : Tendsto (fun i => alphaW (n1 i) (C i) (D i) (m i)) l atTop) {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun i => sigZ2 (n1 i) (C i) (D i) (m i) / sigDisk (n1 i) (C i) (D i) Λ (m i)) l (𝓝 (1024 / Λ ^ 4)) := by
  have hpi := Real.pi_pos
  have h1 := ((PhiZ_tendsto.mul tendsto_one_sub_exp).mul_const (2 * Real.pi / Λ ^ 4)).comp hα
  have e : 512 / Real.pi * 1 * (2 * Real.pi / Λ ^ 4) = 1024 / Λ ^ 4 := by field_simp; norm_num
  rw [e] at h1
  exact h1.congr fun i => (ratio_eq (hn i) (hC i) (hD i) hΛ (hm i) (hm1 i)).symm

/-- **Corollary 3.4, asymptotics.** `σ = (512 (n-1) C_F/π) e^{-2α} [1 + O(α e^{-α})]`, with one constant for all
parameters. -/
theorem watson_asymptotics : ∃ c A : ℝ, ∀ n1 C D m : ℝ, 0 < n1 → 0 < C → 0 < D → 0 < m → m < 1 →
    A ≤ alphaW n1 C D m →
    |sigZ2 n1 C D m - 512 * n1 * C / Real.pi * Real.exp (-(8 * Real.pi * C * (1 - m ^ 2) / (n1 * D * m ^ 2)))| ≤
      512 * n1 * C / Real.pi * Real.exp (-(8 * Real.pi * C * (1 - m ^ 2) / (n1 * D * m ^ 2))) *
        (c * alphaW n1 C D m * Real.exp (-alphaW n1 C D m)) := by
  have hpi := Real.pi_pos
  obtain ⟨c, hc⟩ := PhiZ_rate.bound
  obtain ⟨A, hA⟩ := eventually_atTop.1 hc
  refine ⟨c, A, fun n1 C D m hn hC hD hm hm1 hAα => ?_⟩
  have hα := alphaW_pos hn hC hD hm hm1
  have h1 := hA _ hAα
  rw [sigZ2_eq hn hC hD hm hm1, two_alphaW]
  generalize alphaW n1 C D m = α at *
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ α * Real.exp (-α)), ← mul_assoc] at h1
  have h2 : Real.exp (2 * α) * Real.exp (-(2 * α)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 : n1 * C * PhiZ α - 512 * n1 * C / Real.pi * Real.exp (-(2 * α)) =
      512 * n1 * C / Real.pi * Real.exp (-(2 * α)) * (PhiZ α * Real.exp (2 * α) / (512 / Real.pi) - 1) := by
    have h4 : 512 * n1 * C / Real.pi * Real.exp (-(2 * α)) * (PhiZ α * Real.exp (2 * α) / (512 / Real.pi) - 1) =
        n1 * C * PhiZ α * (Real.exp (2 * α) * Real.exp (-(2 * α))) -
          512 * n1 * C / Real.pi * Real.exp (-(2 * α)) := by field_simp
    rw [h4, h2, mul_one]
  have h5 : 0 ≤ 512 * n1 * C / Real.pi * Real.exp (-(2 * α)) := by positivity
  rw [h3, abs_mul, abs_of_nonneg h5]
  exact mul_le_mul_of_nonneg_left h1 h5

/-- **Corollary 3.4, constants.** `1024/π⁴ ≈ 10.512366`, and `64/π² ≈ 6.484556` is the value `1024/Λ⁴` at the
equal-area radius `Λ = 2 √π`. -/
theorem watson_constants : |1024 / Real.pi ^ 4 - 10.512366| ≤ 0.0000005 ∧ |64 / Real.pi ^ 2 - 6.484556| ≤ 0.0000005 ∧
    1024 / (2 * √Real.pi) ^ 4 = 64 / Real.pi ^ 2 := by
  refine ⟨watson_const.1, watson_const.2, ?_⟩
  have h : (2 * √Real.pi) ^ 4 = 16 * Real.pi ^ 2 := by
    rw [mul_pow, show √Real.pi ^ 4 = (√Real.pi ^ 2) ^ 2 by ring, Real.sq_sqrt Real.pi_pos.le]; norm_num
  rw [h]; field_simp; norm_num

/-- **Corollary 3.4, matching.** The optimum of the disk bound is `x_* = (C_F Λ²/D)/sinh α`, and
`σ_disk ∼ (n-1) D² x_*²/(8 π C_F)` as `α → ∞`. -/
theorem disk_matching (hn : ∀ i, 0 < n1 i) (hC : ∀ i, 0 < C i) (hD : ∀ i, 0 < D i) (hm : ∀ i, 0 < m i)
    (hm1 : ∀ i, m i < 1) (hα : Tendsto (fun i => alphaW (n1 i) (C i) (D i) (m i)) l atTop) {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun i => sigDisk (n1 i) (C i) (D i) Λ (m i) / (n1 i * D i ^ 2 / (8 * Real.pi * C i) *
      (C i * Λ ^ 2 / D i / Real.sinh (alphaW (n1 i) (C i) (D i) (m i))) ^ 2)) l (𝓝 1) :=
  (tendsto_one_sub_exp.comp hα).congr fun i => (matching_eq (hn i) (hC i) (hD i) hΛ (hm i) (hm1 i)).symm

end Asymptotics

/-- **Corollary 3.4, length scale.** If `C_F k_*²/D = x_*` and `σ = (n-1) D² x_*²/(8 π C_F)`, then
`2π/k_* = 2π ((n-1) C_F/(8 π σ))^{1/4}`. -/
theorem Lstar_eq {n1 C D k x σ : ℝ} (hn : 0 < n1) (hC : 0 < C) (hD : 0 < D) (hk : 0 < k) (hx : C * k ^ 2 / D = x)
    (hσ : σ = n1 * D ^ 2 / (8 * Real.pi * C) * x ^ 2) :
    2 * Real.pi / k = 2 * Real.pi * (n1 * C / (8 * Real.pi * σ)) ^ (1 / 4 : ℝ) := by
  have h : n1 * C / (8 * Real.pi * σ) = (1 / k) ^ 4 := by
    rw [hσ, ← hx]; field_simp
  rw [h, ← Real.rpow_natCast (1 / k) 4, ← Real.rpow_mul (by positivity)]
  norm_num
  ring

end NoneqMW
