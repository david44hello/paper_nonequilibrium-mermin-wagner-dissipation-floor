-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Theorems.Cor34
public import NoneqMW.Theorems.Stiffness
public import NoneqMW.Theorems.Thm36Fluid
public import NoneqMW.Theorems.Thm36Lattice

/-!
# Supplements: layer bases, exchange dispersion, the explicit square-lattice bound, the marginal current
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace NoneqMW

section Layers

variable {d L M : ℕ} [NeZero L] {W : Type} [MeasurableSpace W]

/-- A unitary change of basis preserves the inner product. -/
theorem sum_unitary_mul {U : Matrix (Fin M) (Fin M) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin M) ℂ) (x y : Fin M → ℂ) :
    ∑ a, (∑ b, star (U b a) * x b) * star (∑ b, star (U b a) * y b) = ∑ b, x b * star (y b) := by
  have h1 : ∀ b' b, ∑ a, U b' a * star (U b a) = if b' = b then 1 else 0 := fun b' b => by
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 hU) b') b
    rwa [Matrix.mul_apply, Matrix.one_apply] at h
  calc ∑ a, (∑ b, star (U b a) * x b) * star (∑ b, star (U b a) * y b)
      = ∑ a, ∑ b, ∑ b', x b * star (y b') * (U b' a * star (U b a)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [star_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
        rw [star_mul', star_star]; ring
    _ = ∑ b, ∑ b', x b * star (y b') * ∑ a, U b' a * star (U b a) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = ∑ b, x b * star (y b) := by
        simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem memLp_fourLayer {p : ℕ} {X : Model p d (Site d L M) W} (hL : X.IsLattice) (b : Fin M)
    {g : Site d L M → Conf p (Site d L M) × W → ℝ} (hg : ∀ j, MemLp (g j) 2 X.law) (z : Fin d → ZMod L) :
    MemLp (fun q => X.fourLayer b g (kBZ L z) q) 2 X.law := by
  simp only [Model.fourLayer_lattice hL]
  exact (Model.memLp_chr_sum (fun x => hg (x, b)) z).const_mul _

/-- At every wavevector the total power of the layer-resolved modes does not depend on the basis of the layers. -/
theorem sum_basis_eq {X : Model 0 d (Site d L M) W} (hX : X.Admissible) (hL : X.IsLattice)
    {U : Matrix (Fin M) (Fin M) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin M) ℂ) (z : Fin d → ZMod L) :
    ∑ a, -(X.ex fun q =>
        (∑ b, star (U b a) * X.fourLayer b (X.vel 0) (kBZ L z) q) *
          star (∑ b, star (U b a) * X.fourLayer b (X.score 0) (kBZ L z) q)).re = ∑ b, X.PLayer b (kBZ L z) := by
  have hv := fun b => memLp_fourLayer hL b (Model.memLp_vel hX 0) z
  have hs := fun b => memLp_fourLayer hL b (Model.memLp_score hX 0) z
  have i1 : ∀ a, Integrable (fun q => (∑ b, star (U b a) * X.fourLayer b (X.vel 0) (kBZ L z) q) *
      star (∑ b, star (U b a) * X.fourLayer b (X.score 0) (kBZ L z) q)) X.law := fun a =>
    (memLp_finsetSum Finset.univ fun b _ => (hv b).const_mul (star (U b a))).integrable_mul
      (memLp_finsetSum Finset.univ fun b _ => (hs b).const_mul (star (U b a))).star
  have i2 : ∀ b, Integrable (fun q => X.fourLayer b (X.vel 0) (kBZ L z) q *
      star (X.fourLayer b (X.score 0) (kBZ L z) q)) X.law := fun b => (hv b).integrable_mul (hs b).star
  simp only [Model.PLayer, Model.fourLayer_neg, ← Complex.star_def]
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Complex.re_sum, ← Complex.re_sum]
  simp only [Model.ex]
  rw [← integral_finsetSum _ fun a _ => i1 a, ← integral_finsetSum _ fun b _ => i2 b]
  simp only [sum_unitary_mul hU]

/-- **Theorem 3.6(1), any layer basis.** In a stationary state and for every choice of an orthonormal basis of the
layers at every wavevector (the columns of a unitary matrix `U z`), the powers `-Re 𝔼 [V_a(k) conj (S_a(k))]` of the
layer-resolved modes add up to zero. -/
theorem zero_sum_basis {X : Model 0 d (Site d L M) W} (hX : X.Admissible) (hL : X.IsLattice)
    (hsm : ∀ w, SphC 2 fun s => X.dens s w) (hst : X.LatticeStationary)
    (U : (Fin d → ZMod L) → Matrix (Fin M) (Fin M) ℂ) (hU : ∀ z, U z ∈ Matrix.unitaryGroup (Fin M) ℂ) :
    1 / X.N * ∑ a, ∑ z : Fin d → ZMod L, -(X.ex fun q =>
        (∑ b, star (U z b a) * X.fourLayer b (X.vel 0) (kBZ L z) q) *
          star (∑ b, star (U z b a) * X.fourLayer b (X.score 0) (kBZ L z) q)).re =
        -(1 / X.N * ∑ j, X.ex fun q => X.vel 0 j q * X.score 0 j q) ∧
      -(1 / X.N * ∑ j, X.ex fun q => X.vel 0 j q * X.score 0 j q) = 0 := by
  have h := zero_sum_layers hX hL hsm hst
  refine ⟨?_, h.2⟩
  rw [← h.1, Finset.sum_comm, Finset.sum_comm (γ := Fin M)]
  simp only [sum_basis_eq hX hL (hU _)]

end Layers

section Exchange

open StiffAux

variable {p d L M : ℕ} [NeZero L] {W : Type} [MeasurableSpace W] {X : Model p d (Site d L M) W}

/-- For a wavevector of the lattice the phase `k y` depends on `y` modulo `L` only, up to multiples of `2π`. -/
theorem cos_kBZ_valMinAbs (z : Fin d → ZMod L) (c : Fin d) (e : ℤ) :
    Real.cos (kBZ L z c * (((e : ZMod L).valMinAbs : ℤ) : ℝ)) = Real.cos (kBZ L z c * e) := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have h1 : (((e : ZMod L).valMinAbs - e : ℤ) : ZMod L) = 0 := by
    rw [Int.cast_sub, ZMod.coe_valMinAbs, sub_self]
  obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).1 h1
  have h2 : (((e : ZMod L).valMinAbs : ℤ) : ℝ) = e + L * n := by
    have : (e : ZMod L).valMinAbs = e + L * n := by omega
    exact_mod_cast this
  have h3 : kBZ L z c * (e + L * n) = kBZ L z c * e + (((z c).valMinAbs * n : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [kBZ]; push_cast; field_simp
  rw [h2, h3, Real.cos_add_int_mul_two_pi]

/-- The phase of a bond in the direction `c` is `± k_c`, up to multiples of `2π`. -/
theorem cos_nb (hL : X.IsLattice) (z : Fin d → ZMod L) (w : W) (i : Site d L M) (b : Fin d × Bool) :
    Real.cos (∑ c, kBZ L z c * X.dvec w i (nb i b) c) = Real.cos (kBZ L z b.1) := by
  have h : ∀ c, X.dvec w i (nb i b) c = if c = b.1 then (((-step L b b.1).valMinAbs : ℤ) : ℝ) else 0 := by
    intro c
    rw [dvec_lattice hL]
    have h1 : i.1 c - (nb i b).1 c = -step L b c := by simp [nb]
    rw [h1]
    split_ifs with hc
    · rw [hc]
    · have h2 : step L b c = 0 := by
        rcases b with ⟨c0, _ | _⟩ <;> simp [step, hc]
      rw [h2, neg_zero, ZMod.valMinAbs_zero, Int.cast_zero]
  simp only [h, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rcases b with ⟨c0, _ | _⟩
  · simpa [step] using cos_kBZ_valMinAbs z c0 1
  · simpa [step] using cos_kBZ_valMinAbs z c0 (-1)

/-- The summand of the stiffness for nearest-neighbour exchange is a sum over the bonds of the spin `i`. -/
theorem exchange_term (hX : X.Admissible) (hL : X.IsLattice) {J : ℝ} {G : Site d L M → Conf p (Site d L M) → W → E p}
    (hG : X.IsExchange J G) (a : Fin (p + 1)) (z : Fin d → ZMod L) (i j : Site d L M) {s : Conf p (Site d L M)}
    (hs : OnSph s) (w : W) :
    (1 - Real.cos (∑ c, kBZ L z c * X.dvec w i j c)) * X.dF a i j (s, w) =
      ∑ b, if nb i b = j then J * (1 - Real.cos (kBZ L z b.1)) * kap a (s i) (s j) else 0 := by
  by_cases hj : j.1 = i.1
  · have h0 : 1 - Real.cos (∑ c, kBZ L z c * X.dvec w i j c) = 0 := by simp [dvec_same_site hL w hj]
    rw [h0, zero_mul]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    split_ifs with hb
    · rw [← cos_nb hL z w i b, hb, h0, mul_zero, zero_mul]
    · rfl
  · rw [dF_exchange hX hG a hj hs, Lk_exDrift J a hj hs, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hb
    · rw [← cos_nb hL z w i b, hb]; ring
    · rw [mul_zero, mul_zero]

theorem exchange_ex_le (hX : X.Admissible) (hL : X.IsLattice) {J : ℝ} (hJ : 0 < J)
    {G : Site d L M → Conf p (Site d L M) → W → E p} (hG : X.IsExchange J G) (a : Fin (p + 1)) (z : Fin d → ZMod L)
    (i j : Site d L M) :
    X.ex (fun q => (1 - Real.cos (∑ c, kBZ L z c * X.dvec q.2 i j c)) * X.dF a i j q) ≤
      ∑ b, if nb i b = j then J * (1 - Real.cos (kBZ L z b.1)) else 0 := by
  have := hX.total
  have hb := norm_integral_le_of_norm_le_const (μ := X.law)
    (C := ∑ b, if nb i b = j then J * (1 - Real.cos (kBZ L z b.1)) else 0)
    (f := fun q => (1 - Real.cos (∑ c, kBZ L z c * X.dvec q.2 i j c)) * X.dF a i j q) (by
      filter_upwards [Model.ae_onSph_law hX] with q hq
      rw [show X.dF a i j q = X.dF a i j (q.1, q.2) from rfl, exchange_term hX hL hG a z i j hq q.2]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      split_ifs
      · have h1 := abs_kap_le a (hq i) (hq j)
        have h2 : 0 ≤ J * (1 - Real.cos (kBZ L z b.1)) := mul_nonneg hJ.le (sub_nonneg.2 (Real.cos_le_one _))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2]
        exact mul_le_of_le_one_right h2 h1
      · simp)
  refine (le_abs_self _).trans ?_
  simpa [Model.ex] using hb

/-- The stiffness of nearest-neighbour exchange is at most the sum of `J (1 - cos k_c)` over the bonds of one spin. -/
theorem K_exchange_le (hX : X.Admissible) (hL : X.IsLattice) {J : ℝ} (hJ : 0 < J)
    {G : Site d L M → Conf p (Site d L M) → W → E p} (hG : X.IsExchange J G) (a : Fin (p + 1)) (z : Fin d → ZMod L) :
    X.K a (kBZ L z) ≤ ∑ b : Fin d × Bool, J * (1 - Real.cos (kBZ L z b.1)) := by
  set S := ∑ b : Fin d × Bool, J * (1 - Real.cos (kBZ L z b.1)) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun b _ => mul_nonneg hJ.le (sub_nonneg.2 (Real.cos_le_one _))
  have hi : ∀ i : Site d L M,
      ∑ j, X.ex (fun q => (1 - Real.cos (∑ c, kBZ L z c * X.dvec q.2 i j c)) * X.dF a i j q) ≤ S := by
    intro i
    refine (Finset.sum_le_sum fun j _ => exchange_ex_le hX hL hJ hG a z i j).trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    simp [hS]
  calc X.K a (kBZ L z) ≤ 1 / X.N * ∑ _i : Site d L M, S :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hi i) (one_div_nonneg.2 Model.N_nonneg)
    _ = X.N / X.N * S := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        change 1 / X.N * X.N * S = _
        rw [one_div_mul_eq_div]
    _ ≤ S := mul_le_of_le_one_left hS0 (div_self_le_one _)

end Exchange

/-- **Corollary 3.4, exchange.** Nearest-neighbour exchange with `J > 0` and arbitrary on-site couplings obeys the
dispersion bound on the whole Brillouin zone with `C_F = J`. -/
theorem exchange_dispersion {p L M : ℕ} [NeZero L] {W : Type} [MeasurableSpace W] {X : Model p 2 (Site 2 L M) W}
    (hX : X.Admissible) (hL : X.IsLattice) {J : ℝ} (hJ : 0 < J) (G : Site 2 L M → Conf p (Site 2 L M) → W → E p)
    (hG : X.IsExchange J G) (a : Fin (p + 1)) (z : Fin 2 → ZMod L) :
    X.K a (kBZ L z) ≤ J * lamSq (kBZ L z) := by
  refine (K_exchange_le hX hL hJ hG a z).trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type, lamSq]
  simp only [Fintype.sum_bool, Fin.sum_univ_two]
  ring

/-- **Corollary 3.4, explicit bound.** The dissipation is at least `(512 (n-1) C_F/π) e^{-2α} [1 - c α e^{-α}]` for all
`α ≥ A`, with constants `c` and `A` that depend on nothing. -/
theorem watson_explicit : ∃ c A : ℝ, ∀ (p : ℕ) (D : ℝ) (Ls : ℕ → ℕ) [∀ i, NeZero (Ls i)] (W : ℕ → Type)
    [∀ i, MeasurableSpace (W i)] (X : ∀ i, ℝ → Model p 2 (Site 2 (Ls i) 1) (W i)) (m CF : ℝ),
    LatticeFamily D Ls (fun _ => 1) W X → HasOrder (fun i h => (X i h).mag) m → 0 < CF →
    (∀ i h, 0 < h → ∀ (a : Fin (p + 1)) (z : Fin 2 → ZMod (Ls i)),
      (X i h).K a (kBZ (Ls i) z) ≤ CF * lamSq (kBZ (Ls i) z)) →
    A ≤ alphaW (p + 1) CF D m →
    ((512 * (p + 1) * CF / Real.pi * Real.exp (-(8 * Real.pi * CF * (1 - m ^ 2) / ((p + 1) * D * m ^ 2))) *
      (1 - c * alphaW (p + 1) CF D m * Real.exp (-alphaW (p + 1) CF D m)) : ℝ) : EReal) ≤
        sigLim fun i h => (X i h).sigFluct := by
  obtain ⟨c, A, h⟩ := watson_asymptotics
  refine ⟨c, A, fun p D Ls _ W _ X m CF hX hm hCF hK hA => ?_⟩
  have h1 := h (p + 1) CF D m (by positivity) hCF (noise_pos hX) hm.1 hm.2.1 hA
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (watson_bound hX hm hCF hK)
  have h2 := (abs_le.1 h1).1
  linarith

/-- `sinh u ≤ u cosh u` for `u ≥ 0` -/
theorem sinh_le_self_mul_cosh {u : ℝ} (hu : 0 ≤ u) : Real.sinh u ≤ u * Real.cosh u := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => x * Real.cosh x - Real.sinh x) (x * Real.sinh x) x := fun x =>
    (((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)).congr_deriv (by simp)
  have hm : MonotoneOn (fun x => x * Real.cosh x - Real.sinh x) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    exact mul_nonneg (le_of_lt hx) (Real.sinh_nonneg_iff.2 (le_of_lt hx))
  have h := hm Set.self_mem_Ici hu hu
  simp only [zero_mul, Real.sinh_zero, sub_zero] at h
  linarith

/-- `(t - α) sinh α ≤ sinh (t - α) sinh t` for `α, t > 0` -/
theorem sub_mul_sinh_le {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    (t - α) * Real.sinh α ≤ Real.sinh (t - α) * Real.sinh t := by
  have hsα := Real.sinh_pos_iff.2 hα
  have hst := Real.sinh_pos_iff.2 ht
  rcases le_total α t with h | h
  · have h1 : t - α ≤ Real.sinh (t - α) := Real.self_le_sinh_iff.2 (sub_nonneg.2 h)
    have h2 : Real.sinh α ≤ Real.sinh t := Real.sinh_le_sinh.2 h
    exact mul_le_mul h1 h2 hsα.le ((sub_nonneg.2 h).trans h1)
  · obtain ⟨u, rfl⟩ : ∃ u, α = t + u := ⟨α - t, by ring⟩
    have hu : 0 ≤ u := by linarith
    have h1 := sinh_le_self_mul_cosh hu
    have h2 : 0 ≤ u * (Real.cosh t * Real.sinh u) :=
      mul_nonneg hu (mul_nonneg (Real.cosh_pos t).le (Real.sinh_nonneg_iff.2 hu))
    have h3 := mul_le_mul_of_nonneg_left h1 hst.le
    rw [show t - (t + u) = -u by ring, Real.sinh_neg, Real.sinh_add]
    linarith

/-- The objective of the disk in the variable `t = arsinh (X/s)`. -/
def diskObj (α t : ℝ) : ℝ := (t - α) / Real.sinh t ^ 2 + 2 / (Real.exp (2 * t) - 1)

/-- `2/(e^{2t} - 1) = e^{-t}/sinh t` -/
theorem two_div_exp_sub_one {t : ℝ} (ht : 0 < t) : 2 / (Real.exp (2 * t) - 1) = Real.exp (-t) / Real.sinh t := by
  have hs := Real.sinh_pos_iff.2 ht
  have h1 : Real.exp (2 * t) - 1 = 2 * Real.exp t * Real.sinh t := by
    have h : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [two_mul t, Real.exp_add, Real.sinh_eq]
    linear_combination h
  rw [h1, Real.exp_neg]
  have := Real.exp_pos t
  field_simp

/-- The objective of the disk is largest at `t = α`. -/
theorem diskObj_le {α t : ℝ} (hα : 0 < α) (ht : 0 < t) : diskObj α t ≤ diskObj α α := by
  have hsα := Real.sinh_pos_iff.2 hα
  have hst := Real.sinh_pos_iff.2 ht
  have h := sub_mul_sinh_le ht hα
  have e : ∀ x : ℝ, Real.exp (-x) = Real.cosh x - Real.sinh x := fun x => (Real.cosh_sub_sinh x).symm
  rw [diskObj, diskObj, sub_self, zero_div, zero_add, two_div_exp_sub_one hα, two_div_exp_sub_one ht, e, e]
  have h1 : (Real.cosh α - Real.sinh α) / Real.sinh α - ((t - α) / Real.sinh t ^ 2 +
      (Real.cosh t - Real.sinh t) / Real.sinh t) =
        (Real.sinh (t - α) * Real.sinh t - (t - α) * Real.sinh α) / (Real.sinh α * Real.sinh t ^ 2) := by
    rw [Real.sinh_sub]
    field_simp
    ring
  rw [← sub_nonneg, h1]
  exact div_nonneg (sub_nonneg.2 h) (by positivity)

/-- The bound on the disk at `s = X/sinh t` with `X = C Λ²/D`. -/
theorem disk_value {n1 C D Λ m t : ℝ} (hn : 0 < n1) (hC : 0 < C) (hD : 0 < D) (hΛ : 0 < Λ) (hm : 0 < m)
    (ht : 0 < t) :
    n1 * D * (C * Λ ^ 2 / D / Real.sinh t) ^ 2 *
      (1 / (2 * Real.pi) ^ 2 * (∫ k in {k : Fin 2 → ℝ | sq k ≤ Λ ^ 2}, wf (C * sq k / D) (C * Λ ^ 2 / D / Real.sinh t)) -
        (1 - m ^ 2) / (n1 * m ^ 2)) = n1 * C * Λ ^ 4 / (4 * Real.pi) * diskObj (alphaW n1 C D m) t := by
  have hpi := Real.pi_pos
  have hst := Real.sinh_pos_iff.2 ht
  have hX : 0 < C * Λ ^ 2 / D := by positivity
  rw [ClosedTwo.integral_disk_two (fun u => wf (C * u / D) _) _ (by positivity)]
  have h1 : ∀ s, ∫ u in (0 : ℝ)..Λ ^ 2, wf (C * u / D) s = D / C * ∫ x in (0 : ℝ)..C * Λ ^ 2 / D, wf x s := by
    intro s
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := Λ ^ 2) (fun x => wf x s) (div_pos hC hD).ne'
    simp only [mul_zero, smul_eq_mul, inv_div] at this
    rw [← div_mul_eq_mul_div C D (Λ ^ 2), ← this]
    simp only [div_mul_eq_mul_div]
  rw [h1, ClosedTwo.integral_wf_sinh hX ht, diskObj, alphaW]
  generalize 2 / (Real.exp (2 * t) - 1) = Q
  field_simp
  ring

/-- **Corollary 3.4, optimum of the disk.** The disk bound is the maximum over `s > 0` of the inequality for one `s`, and
it is attained at `x_* = (C_F Λ²/D)/sinh α`. -/
theorem disk_optimum {n1 C D Λ m : ℝ} (hn : 0 < n1) (hC : 0 < C) (hD : 0 < D) (hΛ : 0 < Λ) (hm : 0 < m) (hm1 : m < 1) :
    let f : ℝ → ℝ := fun s => n1 * D * s ^ 2 *
      (1 / (2 * Real.pi) ^ 2 * (∫ k in {k : Fin 2 → ℝ | sq k ≤ Λ ^ 2}, wf (C * sq k / D) s) - (1 - m ^ 2) / (n1 * m ^ 2))
    f (C * Λ ^ 2 / D / Real.sinh (alphaW n1 C D m)) = sigDisk n1 C D Λ m ∧ ∀ s, 0 < s → f s ≤ sigDisk n1 C D Λ m := by
  intro f
  have hpi := Real.pi_pos
  have hα := alphaW_pos hn hC hD hm hm1
  have hX : 0 < C * Λ ^ 2 / D := by positivity
  have h0 : n1 * C * Λ ^ 4 / (4 * Real.pi) * diskObj (alphaW n1 C D m) (alphaW n1 C D m) = sigDisk n1 C D Λ m := by
    rw [diskObj, sub_self, zero_div, zero_add, sigDisk, two_alphaW]
    generalize Real.exp (2 * alphaW n1 C D m) - 1 = q
    field_simp
    ring
  refine ⟨(disk_value hn hC hD hΛ hm hα).trans h0, fun s hs => ?_⟩
  have ht : 0 < Real.arsinh (C * Λ ^ 2 / D / s) := Real.arsinh_pos_iff.2 (by positivity)
  have hst : C * Λ ^ 2 / D / Real.sinh (Real.arsinh (C * Λ ^ 2 / D / s)) = s := by
    rw [Real.sinh_arsinh]; field_simp
  have h1 := disk_value (m := m) hn hC hD hΛ hm ht
  rw [hst] at h1
  rw [← h0]
  exact h1.trans_le (mul_le_mul_of_nonneg_left (diskObj_le hα ht) (by positivity))

/-- **Corollary 3.4, equal area.** The disk of radius `2 √π` has the area of the Brillouin zone and is not inscribed. -/
theorem equal_area : volume {k : Fin 2 → ℝ | sq k ≤ (2 * √Real.pi) ^ 2} = volume zone ∧ Real.pi < 2 * √Real.pi := by
  have hpi := Real.pi_pos
  have hsq : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
  constructor
  · have h1 := ClosedTwo.integral_disk_two (fun _ => (1 : ℝ)) ((2 * √Real.pi) ^ 2) (by positivity)
    rw [setIntegral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
      mul_pow, hsq] at h1
    have h2 : volume.real {k : Fin 2 → ℝ | sq k ≤ (2 * √Real.pi) ^ 2} = volume.real zone := by
      rw [Watson.volume_real_zone, mul_pow, hsq, h1]; ring
    have h3 : volume.real {k : Fin 2 → ℝ | sq k ≤ (2 * √Real.pi) ^ 2} ≠ 0 := by
      rw [h2, Watson.volume_real_zone]; positivity
    exact (ENNReal.toReal_eq_toReal_iff' (fun h => h3 (by rw [Measure.real, h, ENNReal.toReal_top]))
      Watson.volume_zone_lt_top.ne).1 h2
  · have h1 : 0 < √Real.pi := Real.sqrt_pos.2 hpi
    have h2 : √Real.pi < 2 := by
      rw [Real.sqrt_lt' two_pos]; linarith [Real.pi_lt_four]
    calc Real.pi = √Real.pi * √Real.pi := (Real.mul_self_sqrt hpi.le).symm
      _ < 2 * √Real.pi := mul_lt_mul_of_pos_right h2 h1

namespace Model

variable {L : ℝ} [Fact (0 < L)] {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Theorem 3.6(2), marginal current.** The marginal positional current has divergence zero. -/
theorem marginal_divergence {X : Model 0 d ι (Tor L d ι)} {Ω : Set (Tor L d ι)}
    {Jr : ι → Fin d → Conf 0 ι × Tor L d ι → ℝ} (hΩ : IsOpen Ω) (hS : X.StationaryFluid Ω Jr) {r : Tor L d ι}
    (hr : r ∈ Ω) : ∑ i, ∑ c, dR i c (Jbar Jr i c) r = 0 :=
  hS.div_Jbar hΩ hr

end Model

end NoneqMW
