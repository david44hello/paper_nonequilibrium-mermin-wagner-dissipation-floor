-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Theorems.FluidFinite

/-!
# The thermodynamic limit of the weighted infrared inequality

The finite-volume inequality is passed to the limit `N → ∞`, then `h → 0⁺`, and finally the slack `δ` in the bounds
for the stiffness and for the transverse density is sent to zero.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace NoneqMW

/-! ## Limits superior of nonnegative rates -/

theorem sigLim_nonneg {s : ℕ → ℝ → ℝ} (h0 : ∀ i h, 0 < h → 0 ≤ s i h) : 0 ≤ sigLim s := by
  have h1 : limsup (fun _ : ℝ => (0 : EReal)) (𝓝[>] (0 : ℝ)) = 0 := limsup_const _
  rw [← h1, sigLim]
  refine limsup_le_limsup ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have h2 : limsup (fun _ : ℕ => (0 : EReal)) atTop = 0 := limsup_const _
  rw [← h2]
  refine limsup_le_limsup (Eventually.of_forall fun i => ?_)
  exact EReal.coe_nonneg.2 (h0 i h hh)

/-- For a lower bound on a nonnegative rate the limit superior may be taken to be a real number. -/
theorem le_sigLim_of_real {s : ℕ → ℝ → ℝ} (h0 : ∀ i h, 0 < h → 0 ≤ s i h) {b : ℝ}
    (H : ∀ σ : ℝ, sigLim s = σ → b ≤ σ) : (b : EReal) ≤ sigLim s := by
  have h1 := sigLim_nonneg h0
  rcases hs : sigLim s with _ | σ
  · rw [hs] at h1
    exact absurd h1 (not_le.2 EReal.bot_lt_zero)
  · rcases σ with _ | σ
    · exact le_top
    · exact EReal.coe_le_coe_iff.2 (H σ hs)

/-- An upper bound for the iterated limit superior holds eventually, up to any slack. -/
theorem eventually_le_of_sigLim_le {f : ℕ → ℝ → ℝ} {M : ℝ} (hf : sigLim f ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ i in atTop, f i h ≤ M + δ := by
  have h1 : sigLim f < ((M + δ : ℝ) : EReal) := hf.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
  filter_upwards [eventually_lt_of_limsup_lt h1] with h hh
  filter_upwards [eventually_lt_of_limsup_lt hh] with i hi
  exact (EReal.coe_lt_coe_iff.1 hi).le

section Fluid

variable {p d : ℕ} {D : ℝ} {Ns : ℕ → ℕ} {Lb : ℕ → ℝ} {W : ℕ → Type} [∀ i, MeasurableSpace (W i)]
  {X : ∀ i, ℝ → Model p d (Fin (Ns i)) (W i)}

theorem FluidFamily.D_pos (hX : FluidFamily D Ns Lb W X) : 0 < D := by
  rw [← hX.noise 0 1 one_pos]
  exact (hX.admissible 0 1 one_pos).D_pos

theorem FluidFamily.Lb_pos (hX : FluidFamily D Ns Lb W X) (i : ℕ) : 0 < Lb i := by
  rw [← hX.len i 1 one_pos]
  exact (hX.admissible i 1 one_pos).Len_pos

/-- The sides of the boxes have a positive lower bound. -/
theorem FluidFamily.exists_side_ge (hX : FluidFamily D Ns Lb W X) : ∃ L0 : ℝ, 0 < L0 ∧ ∀ i, L0 ≤ Lb i := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hX.side.eventually_ge_atTop 1)
  have h : ∀ n : ℕ, ∃ a : ℝ, 0 < a ∧ ∀ i < n, a ≤ Lb i := by
    intro n
    induction n with
    | zero => exact ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ n ih =>
      obtain ⟨a, ha, h⟩ := ih
      refine ⟨min a (Lb n), lt_min ha (hX.Lb_pos n), fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
      · exact (min_le_left _ _).trans (h i h1)
      · exact min_le_right _ _
  obtain ⟨a, ha, h⟩ := h n
  refine ⟨min a 1, lt_min ha one_pos, fun i => ?_⟩
  rcases lt_or_ge i n with hi | hi
  · exact (min_le_left _ _).trans (h i hi)
  · exact (min_le_right _ _).trans (hn i hi)

/-- The Riemann sum of the water-filling function over the wavevectors of a box. -/
def rSum (d : ℕ) (C D Λ y L h : ℝ) : ℝ :=
  1 / L ^ d * ∑' z : Fin d → ℤ,
    if 0 < sq (mode L z) ∧ sq (mode L z) ≤ Λ ^ 2 then wf ((C * sq (mode L z) + h) / D) y else 0

/-- The inequality for one system, solved for the Riemann sum. -/
theorem rSum_le (hX : FluidFamily D Ns Lb W X) {Λ C y h : ℝ} (hΛ : 0 < Λ) (hC : 0 < C) (hy : 0 < y) (hh : 0 < h)
    {i : ℕ} (hm : 0 < (X i h).mag)
    (hK : ∀ a k, IsMode (X i h).Len k → 0 < sq k → sq k ≤ Λ ^ 2 → (X i h).K a k ≤ C * sq k) :
    rSum d C D Λ y (Lb i) h ≤ Real.exp (1 / 2) / (p + 1) *
      ((X i h).Mperp Λ / (X i h).mag ^ 2 + (X i h).sigW Λ / (D * y ^ 2)) := by
  have h1 := Model.finite_volume (hX.admissible i h hh) hΛ hC hy hm (by rw [hX.field i h hh]; exact hh) hK
  rw [hX.field i h hh, hX.noise i h hh, hX.len i h hh] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.exp (1 / 2) / ((p : ℝ) + 1))
  refine le_trans (le_of_eq ?_) h2
  have h3 : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
  have h4 : (p : ℝ) + 1 ≠ 0 := by positivity
  change rSum d C D Λ y (Lb i) h = Real.exp (1 / 2) / (p + 1) *
    (Real.exp (-1 / 2) * ((p + 1) * rSum d C D Λ y (Lb i) h))
  have h5 : ∀ u v r : ℝ, u / ((p : ℝ) + 1) * (v * ((p + 1) * r)) = u * v * r := fun u v r => by field_simp
  rw [h5, h3, one_mul]

/-- The limiting inequality with slack `δ`. -/
theorem fluid_limit_slack (hd : 0 < d) (hX : FluidFamily D Ns Lb W X) {m CF Λ c : ℝ}
    (hm : HasOrder (fun i h => (X i h).mag) m) (hCF : 0 < CF) (hΛ : 0 < Λ) (hK : FluidStiff X Λ CF) (hc : 0 < c)
    {g : ℝ → ℝ} (hg0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u) (hga : AntitoneOn g (Set.Ioc 0 1))
    (hgc : ContinuousOn g (Set.Ioc 0 1)) {s : ℕ → ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hM : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ i in atTop, (X i h).Mperp Λ ≤ g (X i h).mag + δ)
    (hS : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ i in atTop, (X i h).sigW Λ ≤ c * s i h) {σ : ℝ} (hσ : sigLim s = σ) {y : ℝ}
    (hy : 0 < y) :
    1 / (2 * Real.pi) ^ d * ∫ k in {k : Fin d → ℝ | sq k ≤ Λ ^ 2}, wf ((1 + δ) * CF * sq k / D) y ≤
      Real.exp (1 / 2) / (p + 1) * ((g m + δ) / m ^ 2 + c * σ / (D * y ^ 2)) := by
  have hD := hX.D_pos
  obtain ⟨hm0, hm1, hlim⟩ := hm
  have hC : 0 < (1 + δ) * CF := by positivity
  have hE : 0 < Real.exp (1 / 2) / ((p : ℝ) + 1) := by positivity
  have hφ : AntitoneOn (fun u => Real.exp (1 / 2) / ((p : ℝ) + 1) * ((g u + δ) / u ^ 2)) (Set.Ioc 0 1) := by
    intro u hu v hv huv
    refine mul_le_mul_of_nonneg_left ?_ hE.le
    exact div_le_div₀ (add_nonneg (hg0 u hu) hδ.le) (by linarith [hga hu hv huv]) (pow_pos hu.1 2)
      (pow_le_pow_left₀ hu.1.le huv 2)
  have hφc : ContinuousOn (fun u => Real.exp (1 / 2) / ((p : ℝ) + 1) * ((g u + δ) / u ^ 2)) (Set.Ioc 0 1) :=
    continuousOn_const.mul ((hgc.add continuousOn_const).div (by fun_prop) fun u hu => (pow_pos hu.1 2).ne')
  have h := limit_passage (mN := fun i h => (X i h).mag) (sN := s)
    (R := fun i h => rSum d ((1 + δ) * CF) D Λ y (Lb i) h)
    (Rh := fun h => 1 / (2 * Real.pi) ^ d *
      ∫ k in {k : Fin d → ℝ | sq k ≤ Λ ^ 2}, wf (((1 + δ) * CF * sq k + |h|) / D) y)
    (R0 := 1 / (2 * Real.pi) ^ d * ∫ k in {k : Fin d → ℝ | sq k ≤ Λ ^ 2}, wf ((1 + δ) * CF * sq k / D) y)
    (b := Real.exp (1 / 2) / ((p : ℝ) + 1) * (c / (D * y ^ 2))) hm0 hm1 (by positivity) ?_ hlim hφ hφc ?_ ?_ ?_
  · rw [hσ, EReal.coe_le_coe_iff, div_le_iff₀ (by positivity)] at h
    refine (sub_le_iff_le_add.1 h).trans (le_of_eq ?_)
    ring
  · filter_upwards [self_mem_nhdsWithin] with h hh i using Model.abs_mag_le (hX.admissible i h hh)
  · filter_upwards [self_mem_nhdsWithin, hM, hS, hK δ hδ] with h hh h1 h2 h3
    filter_upwards [h1, h2, h3] with i h4 h5 h6 h7
    have h8 := rSum_le hX (C := (1 + δ) * CF) hΛ hC hy hh h7 fun a k hk hk0 hkΛ => by
      rw [mul_assoc]; exact h6 a k hk hk0 hkΛ
    refine h8.trans ?_
    have h9 : (X i h).Mperp Λ / (X i h).mag ^ 2 + (X i h).sigW Λ / (D * y ^ 2) ≤
        (g (X i h).mag + δ) / (X i h).mag ^ 2 + c * s i h / (D * y ^ 2) := by gcongr
    refine (mul_le_mul_of_nonneg_left h9 hE.le).trans (le_of_eq ?_)
    ring
  · filter_upwards [self_mem_nhdsWithin] with h hh
    rw [abs_of_pos hh]
    refine tendsto_riemann_box hd Lb hX.side hΛ (fun k => wf (((1 + δ) * CF * sq k + h) / D) y) ?_
    refine (Riem.continuous_wf y).comp ?_
    exact ((continuous_const.mul Riem.continuous_sq).add continuous_const).div_const _
  · refine Tendsto.const_mul _ ?_
    refine tendsto_integral_wf hy (fun h k => ((1 + δ) * CF * sq k + |h|) / D) (fun k => (1 + δ) * CF * sq k / D)
      (fun h => ((continuous_const.mul Riem.continuous_sq).add continuous_const).div_const _) (fun h k _ => ?_)
      fun k _ => ?_
    · exact div_nonneg (add_nonneg (mul_nonneg hC.le (Riem.sq_nonneg k)) (abs_nonneg h)) hD.le
    · have h1 : Continuous fun h : ℝ => ((1 + δ) * CF * sq k + |h|) / D := by fun_prop
      exact (h1.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds

/-- **The weighted infrared inequality in the thermodynamic limit.** -/
theorem fluid_limit (hd : 0 < d) (hX : FluidFamily D Ns Lb W X) {m CF Λ c : ℝ}
    (hm : HasOrder (fun i h => (X i h).mag) m) (hCF : 0 < CF) (hΛ : 0 < Λ) (hK : FluidStiff X Λ CF) (hc : 0 < c)
    {g : ℝ → ℝ} (hg0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u) (hga : AntitoneOn g (Set.Ioc 0 1))
    (hgc : ContinuousOn g (Set.Ioc 0 1)) {s : ℕ → ℝ → ℝ}
    (hM : ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ i in atTop, (X i h).Mperp Λ ≤ g (X i h).mag + δ)
    (hS : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ i in atTop, (X i h).sigW Λ ≤ c * s i h) {σ : ℝ} (hσ : sigLim s = σ) {y : ℝ}
    (hy : 0 < y) :
    1 / (2 * Real.pi) ^ d * ∫ k in {k : Fin d → ℝ | sq k ≤ Λ ^ 2}, wf (CF * sq k / D) y ≤
      Real.exp (1 / 2) / (p + 1) * (g m / m ^ 2 + c * σ / (D * y ^ 2)) := by
  have hD := hX.D_pos
  have h1 : Tendsto (fun δ : ℝ => 1 / (2 * Real.pi) ^ d *
      ∫ k in {k : Fin d → ℝ | sq k ≤ Λ ^ 2}, wf ((1 + |δ|) * CF * sq k / D) y) (𝓝[>] 0)
      (𝓝 (1 / (2 * Real.pi) ^ d * ∫ k in {k : Fin d → ℝ | sq k ≤ Λ ^ 2}, wf (CF * sq k / D) y)) := by
    refine Tendsto.const_mul _ ?_
    refine tendsto_integral_wf hy (fun δ k => (1 + |δ|) * CF * sq k / D) (fun k => CF * sq k / D)
      (fun δ => (continuous_const.mul Riem.continuous_sq).div_const _) (fun δ k _ => ?_) fun k _ => ?_
    · exact div_nonneg (mul_nonneg (by positivity) (Riem.sq_nonneg k)) hD.le
    · have h2 : Continuous fun δ : ℝ => (1 + |δ|) * CF * sq k / D := by fun_prop
      exact (h2.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun δ : ℝ => Real.exp (1 / 2) / (p + 1) * ((g m + δ) / m ^ 2 + c * σ / (D * y ^ 2))) (𝓝[>] 0)
      (𝓝 (Real.exp (1 / 2) / (p + 1) * (g m / m ^ 2 + c * σ / (D * y ^ 2)))) := by
    have h3 : Continuous fun δ : ℝ => Real.exp (1 / 2) / (p + 1) * ((g m + δ) / m ^ 2 + c * σ / (D * y ^ 2)) := by
      fun_prop
    exact (h3.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  rw [abs_of_pos hδ]
  exact fluid_limit_slack hd hX hm hCF hΛ hK hc hg0 hga hgc hδ (hM δ hδ) hS hσ hy

/-- The limiting inequality under a uniform bound on the packing density. -/
theorem hardCore_limit (hd : 0 < d) (hX : FluidFamily D Ns Lb W X) {m CF Λ MΛ : ℝ}
    (hm : HasOrder (fun i h => (X i h).mag) m) (hCF : 0 < CF) (hΛ : 0 < Λ) (hMΛ : 0 < MΛ)
    (hpack : ∀ i h, 0 < h → ∀ᵐ w ∂(X i h).base, ∀ j, (X i h).packing Λ j w ≤ MΛ) (hK : FluidStiff X Λ CF) {σ : ℝ}
    (hσ : sigLim (fun i h => (X i h).sigS) = σ) {y : ℝ} (hy : 0 < y) :
    1 / (2 * Real.pi) ^ d * ∫ k in {k : Fin d → ℝ | sq k ≤ Λ ^ 2}, wf (CF * sq k / D) y ≤
      Real.exp (1 / 2) * MΛ * ((1 - m ^ 2) / ((p + 1) * m ^ 2)) +
        Real.exp (1 / 2) * MΛ * σ / ((p + 1) * D * y ^ 2) := by
  have hD := hX.D_pos
  have hm0 := hm.1
  refine (fluid_limit hd hX hm hCF hΛ hK hMΛ (g := fun u => MΛ * (1 - u ^ 2)) (fun u hu => ?_) (fun u hu v hv huv => ?_)
    (by fun_prop) (fun δ hδ => ?_) ?_ hσ hy).trans (le_of_eq ?_)
  · exact mul_nonneg hMΛ.le (sub_nonneg.2 (pow_le_one₀ hu.1.le hu.2))
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ hu.1.le huv 2) _) hMΛ.le
  · filter_upwards [self_mem_nhdsWithin] with h hh
    filter_upwards [hX.particles.eventually_gt_atTop 0] with i hi
    have hN : 0 < (X i h).N := by simpa [Model.N] using hi
    have := Model.Mperp_le_of_packing (hX.admissible i h hh) hN hΛ hMΛ.le (hpack i h hh)
    linarith
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact Eventually.of_forall fun i => Model.sigW_le_of_packing (hX.admissible i h hh) hΛ (hpack i h hh)
  · field_simp

/-- The limiting inequality for the density-weighted dissipation. -/
theorem softCore_limit (hd : 0 < d) (hX : FluidFamily D Ns Lb W X) {m CF Λ Mp : ℝ}
    (hm : HasOrder (fun i h => (X i h).mag) m) (hCF : 0 < CF) (hΛ : 0 < Λ) (hMp : 0 < Mp)
    (hK : FluidStiff X Λ CF) (hperp : sigLim (fun i h => (X i h).Mperp Λ) ≤ Mp) {σ : ℝ}
    (hσ : sigLim (fun i h => (X i h).sigW Λ) = σ) {y : ℝ} (hy : 0 < y) :
    1 / (2 * Real.pi) ^ d * ∫ k in {k : Fin d → ℝ | sq k ≤ Λ ^ 2}, wf (CF * sq k / D) y ≤
      Real.exp (1 / 2) * (Mp / ((p + 1) * m ^ 2)) + Real.exp (1 / 2) * σ / ((p + 1) * D * y ^ 2) := by
  have hD := hX.D_pos
  have hm0 := hm.1
  refine (fluid_limit hd hX hm hCF hΛ hK one_pos (g := fun _ => Mp) (fun _ _ => hMp.le) antitoneOn_const
    continuousOn_const (fun δ hδ => eventually_le_of_sigLim_le hperp hδ)
    (Eventually.of_forall fun h => Eventually.of_forall fun i => (one_mul _).ge) hσ hy).trans (le_of_eq ?_)
  field_simp

end Fluid

end NoneqMW
