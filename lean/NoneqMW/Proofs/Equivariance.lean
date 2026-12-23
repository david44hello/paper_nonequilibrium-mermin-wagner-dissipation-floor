-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Proofs.Fourier

/-!
# Equivariance of the drift: the Killing derivatives of `e_{i,α} · F_i` add up to zero
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace NoneqMW

variable {p : ℕ}

/-- The matrix of the rotation by `t` in the plane `(1, α)`. -/
def rotMat (a : Fin (p + 1)) (t : ℝ) : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ :=
  Matrix.of fun i j => rotFun a t (EuclideanSpace.single j 1) i

theorem rotMat_apply (a : Fin (p + 1)) (t : ℝ) (x : E p) : Matrix.toEuclideanLin (rotMat a t) x = rotFun a t x := by
  have hx : x = ∑ j, x j • (EuclideanSpace.single j (1 : ℝ) : E p) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have h : rotFun a t x = ∑ j, x j • rotFun a t (EuclideanSpace.single j (1 : ℝ)) := by
    conv_lhs => rw [hx]
    change rot a t _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
  rw [h]
  ext i
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, rotMat, Finset.sum_apply, mul_comm]

theorem rotMat_mul (a : Fin (p + 1)) (t u : ℝ) : rotMat a t * rotMat a u = rotMat a (t + u) := by
  ext i j
  have h := congrArg (fun x : E p => x i) (rotMat_apply a t (rotFun a u (EuclideanSpace.single j 1)))
  simp only [rotFun_add] at h
  change _ = (rotFun a (t + u) (EuclideanSpace.single j 1)) i
  rw [← h]
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, rotMat, Matrix.mul_apply]

theorem rotMat_orth (a : Fin (p + 1)) (t : ℝ) : rotMat a t ∈ Matrix.orthogonalGroup (Fin (p + 2)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  have h : ⟪rot a t (EuclideanSpace.single i (1 : ℝ)), rot a t (EuclideanSpace.single j (1 : ℝ))⟫ =
      ⟪(EuclideanSpace.single i (1 : ℝ) : E p), EuclideanSpace.single j (1 : ℝ)⟫ := (rot a t).inner_map_map _ _
  rw [PiLp.inner_apply] at h
  simp only [rot_apply, RCLike.inner_apply, conj_trivial, EuclideanSpace.inner_single_left, map_one, one_mul] at h
  rw [Matrix.mul_apply]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial, rotMat, Matrix.of_apply]
  rw [Matrix.one_apply]
  calc _ = _ := Finset.sum_congr rfl fun c _ => mul_comm _ _
    _ = _ := h
    _ = _ := by simp [Pi.single_apply, eq_comm]

theorem rotMat_mem (a : Fin (p + 1)) (t : ℝ) : rotMat a t ∈ Matrix.specialOrthogonalGroup (Fin (p + 2)) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨rotMat_orth a t, ?_⟩
  have h1 := (Matrix.mem_orthogonalGroup_iff' (Fin (p + 2)) ℝ).1 (rotMat_orth a (t / 2))
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul] at h2
  change (rotMat a (t / 2)).transpose.det * _ = _ at h2
  rw [Matrix.det_transpose, Matrix.det_one] at h2
  rw [show t = t / 2 + t / 2 by ring, ← rotMat_mul, Matrix.det_mul]
  exact h2

theorem kill_rotFun (a : Fin (p + 1)) (t : ℝ) (s : E p) : kill a (rotFun a t s) = rotFun a t (kill a s) := by
  ext i
  by_cases h0 : i = 0
  · subst h0; rw [kill_zero, rotFun_zero_coord, rotFun_succ_coord, kill_zero, kill_succ]; ring
  by_cases ha : i = a.succ
  · subst ha; rw [kill_succ, rotFun_zero_coord, rotFun_succ_coord, kill_zero, kill_succ]; ring
  · rw [rotFun_other a t _ h0 ha]; simp [kill, h0, ha]

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- The derivative along the simultaneous rotation of all spins is the sum of the Killing derivatives. -/
theorem hasDerivAt_rotAll {f : Conf p ι → ℝ} (hf : SphC 1 f) {s : Conf p ι} (hs : OnSph s) (a : Fin (p + 1)) :
    HasDerivAt (fun t => f fun i => rotFun a t (s i)) (∑ j, Lk j a f s) 0 := by
  have hd : DifferentiableAt ℝ (rad f) s := (hf s hs).differentiableAt (by simp)
  have h0 : (fun i => rotFun a 0 (s i)) = s := by ext1 i; exact rotFun_zero a _
  have hc : HasDerivAt (fun t => fun i => rotFun a t (s i)) (fun i => kill a (s i)) 0 := by
    rw [hasDerivAt_pi]
    intro i
    simpa only [rotFun_zero] using hasDerivAt_rotFun a 0 (s i)
  have hd' : HasFDerivAt (rad f) (fderiv ℝ (rad f) s) (fun i => rotFun a 0 (s i)) := by rw [h0]; exact hd.hasFDerivAt
  have h := hd'.comp_hasDerivAt (0 : ℝ) hc
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · exact (rad_eq fun i => by rw [norm_rotFun, hs i]).symm
  · rw [Finset.sum_congr rfl fun j _ => Lk_eq_fderiv hf hs j a, ← map_sum, Finset.univ_sum_single]

namespace Model

variable {d : ℕ} {W : Type} [MeasurableSpace W] {X : Model p d ι W}

theorem sphC_drift (hX : X.Admissible) (a : Fin (p + 1)) (i : ι) (w : W) : SphC 1 fun s => X.drift a i (s, w) := by
  simp only [drift, inner_kill]
  exact ((sphC_coord 1 i 0).mul (hX.F_smooth i w a.succ)).sub ((sphC_coord 1 i a.succ).mul (hX.F_smooth i w 0))

/-- `∑_j ℒ_{j,α} (e_{i,α} · F_i) = 0` by equivariance. -/
theorem sum_dF (hX : X.Admissible) (a : Fin (p + 1)) (i : ι) (q : Conf p ι × W) (hq : OnSph q.1) :
    ∑ j, X.dF a i j q = 0 := by
  have h := hasDerivAt_rotAll (sphC_drift hX a i q.2) hq a
  refine h.unique ?_
  refine (hasDerivAt_const (0 : ℝ) (X.drift a i q)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change ⟪kill a (rotFun a t (q.1 i)), X.F i (fun i => rotFun a t (q.1 i)) q.2⟫ = ⟪kill a (q.1 i), X.F i q.1 q.2⟫
  have hF := hX.F_equivariant (rotMat a t) (rotMat_mem a t) i q.1 q.2 hq
  simp only [rotMat_apply] at hF
  rw [hF, kill_rotFun]
  exact (rot a t).inner_map_map _ _

theorem disp_zero (L : ℝ) : disp L 0 = 0 := by
  have : ⌈(0 : ℝ) / L - 1 / 2⌉ = 0 := by rw [Int.ceil_eq_iff]; norm_num
  rw [disp, this]; simp

/-- At a wavevector of the box the minimum-image displacement can be replaced by the difference of positions. -/
theorem cos_dvec (hX : X.Admissible) {k : Fin d → ℝ} (hk : IsMode X.Len k) (w : W) (i j : ι) :
    Real.cos (∑ c, k c * X.dvec w i j c) = Real.cos (X.ph k w i - X.ph k w j) := by
  obtain ⟨z, hz⟩ := hk
  have hL := hX.Len_pos.ne'
  have : ∑ c, k c * X.dvec w i j c = X.ph k w i - X.ph k w j -
      ((∑ c, z c * ⌈(X.pos w i c - X.pos w j c) / X.Len - 1 / 2⌉ : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    rw [ph, ph, ← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [dvec, disp, hz c]
    field_simp
  rw [this, Real.cos_sub_int_mul_two_pi]

/-- `Re 𝔼 [F^{(h)}_{k,α} S_{-k,α}] = K_α(k) + h m` -/
theorem re_ex_Fh_S (hX : X.Admissible) (a : Fin (p + 1)) (k : Fin d → ℝ) (hk : IsMode X.Len k) :
    (X.ex fun q => X.Fh a k q * X.S a (-k) q).re = X.K a k + X.h * X.mag := by
  set co : ι → ι → Conf p ι × W → ℝ := fun i j q => Real.cos (X.ph k q.2 i - X.ph k q.2 j) with hco
  have hint : ∀ i j, Integrable (fun q : Conf p ι × W => (X.drift a i q - X.h * q.1 i a.succ) * X.score a j q) X.law := by
    intro i j
    have h1 := (hX.drift_score_integrable a i j).sub
      (((memLp_coord hX i a.succ).integrable_mul (memLp_score hX a j)).const_mul X.h)
    refine h1.congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.sub_apply, Pi.mul_apply]; ring
  have hdFc : ∀ i j, Integrable (fun q => co i j q * X.dF a i j q) X.law :=
    fun i j => integrable_cos_mul hX k i j (hX.dF_integrable a i j)
  have hij : ∀ i j, X.ex (fun q => co i j q * ((X.drift a i q - X.h * q.1 i a.succ) * X.score a j q)) =
      -X.ex (fun q => co i j q * X.dF a i j q) + if i = j then X.h * X.ex (fun q => q.1 j 0) else 0 := by
    intro i j
    have hsm : ∀ w, SphC 1 fun s : Conf p ι => X.drift a i (s, w) - X.h * s i a.succ :=
      fun w => (sphC_drift hX a i w).sub ((sphC_coord 1 i a.succ).const_mul X.h)
    have hLae : (fun q : Conf p ι × W => Lk j a (fun s : Conf p ι =>
        co i j (s, q.2) * (X.drift a i (s, q.2) - X.h * s i a.succ)) q.1) =ᵐ[X.law]
        fun q => co i j q * X.dF a i j q - if i = j then X.h * q.1 j 0 else 0 := by
      filter_upwards [ae_onSph_law hX] with q hq
      change Lk j a (fun s : Conf p ι => co i j q * (X.drift a i (s, q.2) - X.h * s i a.succ)) q.1 = _
      rw [Lk_const_mul (hsm q.2) _ hq, Lk_sub (sphC_drift hX a i q.2) ((sphC_coord 1 i a.succ).const_mul X.h) hq,
        Lk_const_mul (sphC_coord 1 i a.succ) _ hq, Lk_coord i a.succ hq]
      by_cases h : i = j
      · subst h
        have h1 : co i i q = 1 := by simp [hco]
        simp [kill_succ, h1, dF]
      · simp [h, dF]
    have hd0 : Integrable (fun q : Conf p ι × W => if i = j then X.h * q.1 j 0 else 0) X.law := by
      by_cases h : i = j
      · simpa [h] using (integrable_coord hX j 0).const_mul X.h
      · simp [h]
    have h := ex_mul_score hX (g := fun q => co i j q * (X.drift a i q - X.h * q.1 i a.succ))
      (fun w => (hsm w).const_mul (Real.cos (X.ph k w i - X.ph k w j))) j a
      (by simpa only [mul_assoc] using integrable_cos_mul hX k i j (hint i j))
      ((integrable_congr hLae).2 ((hdFc i j).sub hd0))
    simp only [mul_assoc] at h
    rw [h, ex, integral_congr_ae hLae, integral_sub (hdFc i j) hd0]
    by_cases h : i = j
    · simp only [h, ite_true, integral_const_mul, ex]; ring
    · simp [h, ex]
  have h := re_ex_four_mul hX (g := fun j q => X.drift a j q - X.h * q.1 j a.succ) (g' := X.score a) hint k
  have hK : X.K a k = -(1 / X.N * ∑ i, ∑ j, X.ex fun q => co i j q * X.dF a i j q) := by
    have h1 : ∀ i j, X.ex (fun q => (1 - Real.cos (∑ c, k c * X.dvec q.2 i j c)) * X.dF a i j q) =
        X.ex (X.dF a i j) - X.ex fun q => co i j q * X.dF a i j q := by
      intro i j
      rw [ex, ex, ex, ← integral_sub (hX.dF_integrable a i j) (hdFc i j)]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only [cos_dvec hX hk, hco]; ring
    have h2 : ∀ i, ∑ j, X.ex (X.dF a i j) = 0 := by
      intro i
      simp only [ex]
      rw [← integral_finsetSum _ fun j _ => hX.dF_integrable a i j]
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [ae_onSph_law hX] with q hq using sum_dF hX a i q hq
    rw [K]
    simp only [h1, Finset.sum_sub_distrib, h2, zero_sub]
    rw [Finset.sum_neg_distrib, mul_neg]
  rw [show (fun q => X.Fh a k q * X.S a (-k) q) = fun q => X.four (fun j q => X.drift a j q - X.h * q.1 j a.succ) k q *
    X.four (X.score a) (-k) q from rfl, h, hK]
  simp only [hco] at hij ⊢
  simp only [hij, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.mul_sum, mag]
  ring

/-- The sphere gradient is tangent. -/
theorem inner_sGrad (j : ι) {f : Conf p ι → ℝ} (hf : SphC 1 f) {s : Conf p ι} (hs : OnSph s) : ⟪s j, sGrad j f s⟫ = 0 := by
  have hd : DifferentiableAt ℝ (rad f) (Function.update s j (s j)) := by
    simpa using (hf s hs).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun x => rad f (Function.update s j x)) _ (s j) :=
    hd.hasFDerivAt.comp (s j) (hasFDerivAt_update s (s j))
  have h2 : HasDerivAt (fun t : ℝ => (1 + t) • s j) (s j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const (s j)
  have h1' : HasFDerivAt (fun x => rad f (Function.update s j x))
      (fderiv ℝ (fun x => rad f (Function.update s j x)) (s j)) ((1 + (0 : ℝ)) • s j) := by
    rw [h1.fderiv]; simpa using h1
  have h3 := h1'.comp_hasDerivAt (0 : ℝ) h2
  have h4 : (fun t : ℝ => rad f (Function.update s j ((1 + t) • s j))) =ᶠ[𝓝 0] fun _ => rad f s := by
    filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    unfold rad
    congr 1
    ext1 i
    by_cases h : i = j
    · subst h
      simp [NormedSpace.normalize_smul_of_pos (show (0 : ℝ) < 1 + t by linarith)]
    · simp [h]
  rw [sGrad, real_inner_comm, inner_gradient_left]
  exact h3.unique ((hasDerivAt_const (0 : ℝ) (rad f s)).congr_of_eventuallyEq h4)

/-- The local mean velocity is tangent. -/
theorem inner_v (hX : X.Admissible) (j : ι) (q : Conf p ι × W) (hq : OnSph q.1) : ⟪q.1 j, X.v j q⟫ = 0 := by
  have h1 : ⟪q.1 j, proj (q.1 j) (e1 p)⟫ = 0 := by
    rw [proj, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hq j]; ring
  rw [v, J, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right, inner_add_right, inner_smul_right,
    hX.F_tangent j q.1 q.2 hq, h1, inner_sGrad j (hX.dens_smooth q.2) hq]
  ring

theorem chi_nonneg (a : Fin (p + 1)) (k : Fin d → ℝ) : 0 ≤ X.chi a k := integral_nonneg fun _ => by positivity
theorem I_nonneg (a : Fin (p + 1)) (k : Fin d → ℝ) : 0 ≤ X.I a k := integral_nonneg fun _ => by positivity
theorem Sv_nonneg (a : Fin (p + 1)) (k : Fin d → ℝ) : 0 ≤ X.Sv a k := integral_nonneg fun _ => by positivity

/-- **`D I_α(k) = K_α(k) + h m + P_α(k)`.** -/
theorem fisher_identity_aux (hX : X.Admissible) (a : Fin (p + 1)) (k : Fin d → ℝ) (hk : IsMode X.Len k) :
    X.D * X.I a k = X.K a k + X.h * X.mag + X.P a k := by
  have hS := fun i j => (memLp_score hX a i).integrable_mul (memLp_score hX a j)
  have hVS := fun i j => (memLp_vel hX a i).integrable_mul (memLp_score hX a j)
  have i1 : Integrable (fun q => X.S a k q * X.S a (-k) q) X.law := integrable_four_mul hX hS k
  have i2 : Integrable (fun q => X.V a k q * X.S a (-k) q) X.law := integrable_four_mul hX hVS k
  have h1 : X.I a k = (X.ex fun q => X.S a k q * X.S a (-k) q).re := ex_norm_four_sq hX hS k
  have hae : (fun q => X.Fh a k q * X.S a (-k) q) =ᵐ[X.law]
      fun q => (X.D : ℂ) * (X.S a k q * X.S a (-k) q) + X.V a k q * X.S a (-k) q := by
    filter_upwards [ae_onSph_law hX] with q hq
    rw [← mul_assoc, score_drift_current_aux hX a k q hq]; ring
  have h2 := re_ex_Fh_S hX a k hk
  rw [ex, integral_congr_ae hae, integral_add (i1.const_mul _) i2, integral_const_mul, Complex.add_re,
    Complex.re_ofReal_mul] at h2
  rw [P, h1, ← h2]
  simp only [ex]; ring

theorem P_sq_le (hX : X.Admissible) (a : Fin (p + 1)) (k : Fin d → ℝ) : X.P a k ^ 2 ≤ X.Sv a k * X.I a k := by
  have h := sq_re_ex_le hX (fun j => memLp_vel hX a j) (fun j => memLp_score hX a j) k
  rw [P, neg_sq]; exact h

/-- **The quadratic bound for the Fisher information.** -/
theorem quad_I_aux (hX : X.Admissible) (a : Fin (p + 1)) (k : Fin d → ℝ) (hk : IsMode X.Len k) (Kbar : ℝ)
    (hK : X.K a k ≤ Kbar) :
    0 ≤ X.Sv a k / (4 * X.D ^ 2) + (Kbar + X.h * X.mag) / X.D ∧
      X.I a k ≤ (√(X.Sv a k) / (2 * X.D) + √(X.Sv a k / (4 * X.D ^ 2) + (Kbar + X.h * X.mag) / X.D)) ^ 2 := by
  have hD := hX.D_pos
  have h1 := fisher_identity_aux hX a k hk
  have h2 := P_sq_le hX a k
  have hI := I_nonneg (X := X) a k
  have hS := Sv_nonneg (X := X) a k
  obtain ⟨x, hx, hxI⟩ : ∃ x, 0 ≤ x ∧ x ^ 2 = X.I a k := ⟨√(X.I a k), Real.sqrt_nonneg _, Real.sq_sqrt hI⟩
  obtain ⟨y, hy, hyS⟩ : ∃ y, 0 ≤ y ∧ y ^ 2 = X.Sv a k := ⟨√(X.Sv a k), Real.sqrt_nonneg _, Real.sq_sqrt hS⟩
  have hP : X.P a k ≤ y * x := by
    refine le_of_sq_le_sq ?_ (by positivity) |> fun h => h
    rw [mul_pow, hyS, hxI]; exact h2
  have hsq : (x - y / (2 * X.D)) ^ 2 ≤ y ^ 2 / (4 * X.D ^ 2) + (Kbar + X.h * X.mag) / X.D := by
    have e : y ^ 2 / (4 * X.D ^ 2) + (Kbar + X.h * X.mag) / X.D - (x - y / (2 * X.D)) ^ 2 =
        (Kbar + X.h * X.mag + y * x - X.D * x ^ 2) / X.D := by field_simp; ring
    have : 0 ≤ (Kbar + X.h * X.mag + y * x - X.D * x ^ 2) / X.D := by
      refine div_nonneg ?_ hD.le
      rw [hxI]; linarith
    linarith
  rw [← hyS, ← hxI, Real.sqrt_sq hy]
  refine ⟨(sq_nonneg _).trans hsq, ?_⟩
  have h3 : x - y / (2 * X.D) ≤ √(y ^ 2 / (4 * X.D ^ 2) + (Kbar + X.h * X.mag) / X.D) := Real.le_sqrt_of_sq_le hsq
  exact pow_le_pow_left₀ hx (by linarith) 2

end Model

end NoneqMW
