-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Defs
public import NoneqMW.Proofs.Parseval

/-!
# Lemmas for the zero-sum balance of the stabilization power

* The Killing derivative of a `C^{r+1}` function on the product of spheres is `C^r`, hence the projected orientational
  current of a `C²` density is `C¹`.
* For a divergence-free current, `∑_j 𝔼 [v_j ℒ_j ln π] = 0`, by one integration by parts against `ln π`.
* Parseval on the lattice for a product of two different Fourier sums.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

namespace NoneqMW

/-! ## Smoothness of Killing derivatives -/

section Smooth

variable {p : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι]

/-- The map that divides every spin by its length. -/
def nrm (s : Conf p ι) : Conf p ι := fun i => NormedSpace.normalize (s i)

theorem OnSph.ne_zero {s : Conf p ι} (hs : OnSph s) (i : ι) : s i ≠ 0 := fun h => by
  have := hs i; simp [h] at this

theorem nrm_eq {s : Conf p ι} (hs : OnSph s) : nrm s = s := onSph_normalize hs

theorem contDiffAt_nrm (r : ℕ) {s : Conf p ι} (hs : OnSph s) : ContDiffAt ℝ r (nrm : Conf p ι → Conf p ι) s := by
  rw [contDiffAt_pi]
  intro i
  have h1 : ContDiffAt ℝ r (fun s : Conf p ι => s i) s :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E p) i).contDiff.contDiffAt
  have hne : s i ≠ 0 := hs.ne_zero i
  exact ((h1.norm ℝ hne).inv (by simpa using hne)).smul h1

/-- Smoothness on the product of spheres depends only on the values on the spheres. -/
theorem SphC.congr {r : ℕ} {f g : Conf p ι → ℝ} (hf : SphC r f) (h : ∀ s, OnSph s → f s = g s) : SphC r g := by
  intro s hs
  refine (hf s hs).congr_of_eventuallyEq ?_
  have hne : ∀ᶠ x : Conf p ι in 𝓝 s, ∀ i, x i ≠ 0 :=
    eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually_ne (hs.ne_zero i)
  filter_upwards [hne] with x hx
  exact (h _ fun i => NormedSpace.norm_normalize (hx i)).symm

theorem contDiff_single_kill (r : ℕ) (j : ι) (a : Fin (p + 1)) :
    ContDiff ℝ r fun x : Conf p ι => (Pi.single j (kill a (x j)) : Conf p ι) := by
  have hc : ∀ c : Fin (p + 2), ContDiff ℝ r fun x : Conf p ι => x j c := fun c =>
    ((EuclideanSpace.proj c : E p →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E p) j)).contDiff
  have hk : ContDiff ℝ r fun x : Conf p ι => kill a (x j) :=
    ((hc 0).smul contDiff_const).sub ((hc a.succ).smul contDiff_const)
  exact (ContinuousLinearMap.single ℝ (fun _ : ι => E p) j).contDiff.comp hk

/-- The Killing derivative of a `C^{r+1}` function is `C^r`. -/
theorem sphC_Lk {r : ℕ} {f : Conf p ι → ℝ} (hf : SphC (r + 1) f) (j : ι) (a : Fin (p + 1)) : SphC r (Lk j a f) := by
  have hf1 : SphC 1 f := hf.of_le (by omega)
  refine SphC.congr (f := fun s => fderiv ℝ (rad f) s (Pi.single j (kill a (s j)))) ?_
    fun s hs => (Lk_eq_fderiv hf1 hs j a).symm
  intro s hs
  have hn := contDiffAt_nrm r hs
  have h1 : ContDiffAt ℝ r (fderiv ℝ (rad f)) (nrm s) := by
    rw [nrm_eq hs]; exact (hf s hs).fderiv_right (by norm_cast)
  exact (h1.comp s hn).clm_apply ((contDiff_single_kill r j a).contDiffAt.comp s hn)

theorem integrable_sphC {f : Conf p ι → ℝ} (hf : SphC 1 f) : Integrable f (sphPi p ι) :=
  integrable_of_continuousOn (continuousOn_of_sphC hf)

/-- Integration by parts for two functions: `∫ (ℒ f) g = -∫ f ℒ g`. -/
theorem integral_Lk_mul {f g : Conf p ι → ℝ} (hf : SphC 1 f) (hg : SphC 1 g) (j : ι) (a : Fin (p + 1)) :
    ∫ s, Lk j a f s * g s ∂(sphPi p ι) = -∫ s, f s * Lk j a g s ∂(sphPi p ι) := by
  have i1 : Integrable (fun s => Lk j a f s * g s) (sphPi p ι) :=
    integrable_of_continuousOn ((continuousOn_Lk hf j a).mul (continuousOn_of_sphC hg))
  have i2 : Integrable (fun s => f s * Lk j a g s) (sphPi p ι) :=
    integrable_of_continuousOn ((continuousOn_of_sphC hf).mul (continuousOn_Lk hg j a))
  rw [eq_neg_iff_add_eq_zero, ← integral_add i1 i2, ← integral_Lk (hf.mul hg) j a]
  refine integral_congr_ae ?_
  filter_upwards [ae_onSph] with s hs
  rw [Lk_mul hf hg hs]

/-- A divergence-free family `g_j` is orthogonal to every gradient: `∑_j ∫ (ℒ_j f) g_j = 0`. -/
theorem sum_integral_Lk_mul {f : Conf p ι → ℝ} (hf : SphC 1 f) {g : ι → Conf p ι → ℝ} (hg : ∀ j, SphC 1 (g j))
    (a : Fin (p + 1)) (hdiv : ∀ s, OnSph s → ∑ j, Lk j a (g j) s = 0) :
    ∑ j, ∫ s, Lk j a f s * g j s ∂(sphPi p ι) = 0 := by
  have i2 : ∀ j, Integrable (fun s => f s * Lk j a (g j) s) (sphPi p ι) := fun j =>
    integrable_of_continuousOn ((continuousOn_of_sphC hf).mul (continuousOn_Lk (hg j) j a))
  simp only [fun j => integral_Lk_mul hf (hg j) j a]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun j _ => i2 j, neg_eq_zero]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [ae_onSph] with s hs
  rw [← Finset.mul_sum, hdiv s hs, mul_zero]

end Smooth

namespace Model

/-! ## The current against the score -/

section Current

variable {p d : ℕ} {ι W : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace W] {X : Model p d ι W}

/-- The projected current is `(e · F - h s_α) π - D ℒ π`. -/
theorem inner_kill_J (a : Fin (p + 1)) (j : ι) (s : Conf p ι) (w : W) :
    ⟪kill a (s j), X.J j (s, w)⟫ =
      X.dens s w * (s j 0 * X.F j s w a.succ - s j a.succ * X.F j s w 0 - X.h * s j a.succ) -
        X.D * Lk j a (fun s => X.dens s w) s := by
  rw [J, inner_sub_right, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, inner_kill_proj,
    inner_kill, Lk]
  ring

/-- The projected current of a `C²` density is `C¹`. -/
theorem sphC_inner_kill_J (hX : X.Admissible) {w : W} (hsm : SphC 2 fun s => X.dens s w) (a : Fin (p + 1)) (j : ι) :
    SphC 1 fun s => ⟪kill a (s j), X.J j (s, w)⟫ := by
  simp only [inner_kill_J]
  exact ((hX.dens_smooth w).mul ((((sphC_coord 1 j 0).mul (hX.F_smooth j w a.succ)).sub
    ((sphC_coord 1 j a.succ).mul (hX.F_smooth j w 0))).sub ((sphC_coord 1 j a.succ).const_mul X.h))).sub
      ((sphC_Lk hsm j a).const_mul X.D)

theorem dens_mul_vel (hX : X.Admissible) (a : Fin (p + 1)) (j : ι) (q : Conf p ι × W) (hq : OnSph q.1) :
    X.dens q.1 q.2 * X.vel a j q = ⟪kill a (q.1 j), X.J j q⟫ := by
  rw [vel, v, inner_smul_right, mul_inv_cancel_left₀ (hX.dens_pos _ _ hq).ne']

theorem integrable_vel_score (hX : X.Admissible) (a : Fin (p + 1)) (i j : ι) :
    Integrable (fun q => X.vel a i q * X.score a j q) X.law :=
  (memLp_vel hX a i).integrable_mul (memLp_score hX a j)

/-- For a divergence-free current the velocity is orthogonal to the score: `∑_j 𝔼 [v_j ℒ_j ln π] = 0`. -/
theorem sum_ex_vel_score (hX : X.Admissible) (hsm : ∀ w, SphC 2 fun s => X.dens s w) (a : Fin (p + 1))
    (hst : ∀ w s, OnSph s → ∑ j, Lk j a (fun s' => ⟪kill a (s' j), X.J j (s', w)⟫) s = 0) :
    ∑ j, X.ex (fun q => X.vel a j q * X.score a j q) = 0 := by
  have := hX.sigmaFinite
  have hsum : ∑ j, X.ex (fun q => X.vel a j q * X.score a j q) =
      X.ex fun q => ∑ j, X.vel a j q * X.score a j q :=
    (integral_finsetSum _ fun j _ => integrable_vel_score hX a j j).symm
  have hint := (integrable_law_iff hX _).1 (integrable_finsetSum Finset.univ fun j _ => integrable_vel_score hX a j j)
  rw [hsum, ex_eq_ref hX]
  rw [ref] at hint ⊢
  refine (integral_prod_symm _ hint).trans ?_
  refine (integral_congr_ae (Eventually.of_forall fun w => ?_)).trans (integral_zero _ _)
  have hlog : SphC 1 fun s => Real.log (X.dens s w) := (hX.dens_smooth w).log fun s hs => hX.dens_pos s w hs
  have hJ := fun j => sphC_inner_kill_J hX (hsm w) a j
  have h0 := sum_integral_Lk_mul hlog hJ a (hst w)
  have hi : ∀ j, Integrable (fun s => Lk j a (fun s => Real.log (X.dens s w)) s * ⟪kill a (s j), X.J j (s, w)⟫)
      (sphPi p ι) := fun j =>
    integrable_of_continuousOn ((continuousOn_Lk hlog j a).mul (continuousOn_of_sphC (hJ j)))
  rw [← integral_finsetSum _ fun j _ => hi j] at h0
  refine Eq.trans (integral_congr_ae ?_) h0
  filter_upwards [ae_onSph] with s hs
  simp only [smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, dens_mul_vel hX a j (s, w) hs, mul_comm]
  rfl

end Current

end Model

/-! ## Parseval for two functions -/

section Parseval

variable {d L M : ℕ} [NeZero L]

/-- Parseval on `(ℤ/Lℤ)ᵈ` for two functions. -/
theorem parseval_lattice_two (G G' : (Fin d → ZMod L) → ℝ) :
    ∑ z, (∑ x, chr z x * (G x : ℂ)) * conj (∑ x, chr z x * (G' x : ℂ)) = (((L : ℝ) ^ d * ∑ x, G x * G' x : ℝ) : ℂ) := by
  have h : ∀ z : Fin d → ZMod L, (∑ x, chr z x * (G x : ℂ)) * conj (∑ x, chr z x * (G' x : ℂ)) =
      ∑ x, ∑ y, chr z (x - y) * ((G x * G' y : ℝ) : ℂ) := by
    intro z
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, conj_chr, Complex.conj_ofReal, mul_mul_mul_comm, chr_mul, sub_eq_add_neg, Complex.ofReal_mul]
  have h3 : ∀ x : Fin d → ZMod L, ∑ z, ∑ y, chr z (x - y) * ((G x * G' y : ℝ) : ℂ) =
      (L : ℂ) ^ d * ((G x : ℂ) * (G' x : ℂ)) := by
    intro x
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, sum_chr, sub_eq_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    push_cast; ring
  simp only [h]
  rw [Finset.sum_comm]
  simp only [h3]
  push_cast
  rw [Finset.mul_sum]

namespace Model

variable {p : ℕ} {ι W : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace W] {Y : Model p d ι W}

theorem memLp_chr_sum {G : (Fin d → ZMod L) → Conf p ι × W → ℝ} (hG : ∀ x, MemLp (G x) 2 Y.law)
    (z : Fin d → ZMod L) : MemLp (fun q => ∑ x, chr z x * (G x q : ℂ)) 2 Y.law :=
  memLp_finsetSum Finset.univ fun x _ => (hG x).ofReal.const_mul (chr z x)

theorem integrable_chr_mul {G G' : (Fin d → ZMod L) → Conf p ι × W → ℝ} (hG : ∀ x, MemLp (G x) 2 Y.law)
    (hG' : ∀ x, MemLp (G' x) 2 Y.law) (z : Fin d → ZMod L) :
    Integrable (fun q => (∑ x, chr z x * (G x q : ℂ)) * conj (∑ x, chr z x * (G' x q : ℂ))) Y.law := by
  have h : MemLp (fun q => conj (∑ x, chr z x * (G' x q : ℂ))) 2 Y.law := (memLp_chr_sum hG' z).star
  exact (memLp_chr_sum hG z).integrable_mul h

/-- Parseval under the expectation, for two families of observables on the sites. -/
theorem sum_ex_chr_mul {G G' : (Fin d → ZMod L) → Conf p ι × W → ℝ} (hG : ∀ x, MemLp (G x) 2 Y.law)
    (hG' : ∀ x, MemLp (G' x) 2 Y.law) :
    ∑ z, (Y.ex fun q => (∑ x, chr z x * (G x q : ℂ)) * conj (∑ x, chr z x * (G' x q : ℂ))).re =
      (L : ℝ) ^ d * ∑ x, Y.ex fun q => G x q * G' x q := by
  have hi : ∀ x, Integrable (fun q => G x q * G' x q) Y.law := fun x => (hG x).integrable_mul (hG' x)
  rw [← Complex.re_sum]
  simp only [ex]
  rw [← integral_finsetSum _ fun z _ => integrable_chr_mul hG hG' z, ← integral_finsetSum _ fun x _ => hi x,
    ← integral_const_mul]
  simp only [parseval_lattice_two fun x => G x _]
  rw [integral_complex_ofReal, Complex.ofReal_re]

/-- A product of two sums with a common real prefactor `c`. -/
theorem ex_prefactor (c : ℝ) (f g : Conf p ι × W → ℂ) :
    (Y.ex fun q => (c : ℂ) * f q * conj ((c : ℂ) * g q)).re = c * c * (Y.ex fun q => f q * conj (g q)).re := by
  have h : ∀ q, (c : ℂ) * f q * conj ((c : ℂ) * g q) = ((c * c : ℝ) : ℂ) * (f q * conj (g q)) := by
    intro q
    rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
  simp only [h, ex]
  rw [integral_const_mul, Complex.re_ofReal_mul]

/-! ## The sum of the stabilization powers over the Brillouin zone -/

variable {X : Model p d (Site d L M) W}

theorem ex_sum_mul_sum {g g' : Site d L M → Conf p (Site d L M) × W → ℝ} (hg : ∀ j, MemLp (g j) 2 X.law)
    (hg' : ∀ j, MemLp (g' j) 2 X.law) (x : Fin d → ZMod L) :
    X.ex (fun q => (∑ b, g (x, b) q) * ∑ b, g' (x, b) q) =
      ∑ b, ∑ b', X.ex fun q => g (x, b) q * g' (x, b') q := by
  have hi : ∀ b b', Integrable (fun q => g (x, b) q * g' (x, b') q) X.law :=
    fun b b' => (hg _).integrable_mul (hg' _)
  simp only [ex, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun b' _ => hi b b']
  exact Finset.sum_congr rfl fun b _ => integral_finsetSum _ fun b' _ => hi b b'

/-- The sum of `Re 𝔼 [ĝ(k) ĝ'(-k)]` over the Brillouin zone, for the Fourier sums over all spins. -/
theorem sum_re_ex_four_mul (hL : X.IsLattice) {g g' : Site d L M → Conf p (Site d L M) × W → ℝ}
    (hg : ∀ j, MemLp (g j) 2 X.law) (hg' : ∀ j, MemLp (g' j) 2 X.law) :
    ∑ z, (X.ex fun q => X.four g (kBZ L z) q * X.four g' (-kBZ L z) q).re =
      1 / X.N * ((L : ℝ) ^ d * ∑ x, ∑ b, ∑ b', X.ex fun q => g (x, b) q * g' (x, b') q) := by
  simp only [four_neg, four_lattice hL, ex_prefactor]
  rw [← Finset.mul_sum, invN_sq, sum_ex_chr_mul (G := fun x q => ∑ b, g (x, b) q) (G' := fun x q => ∑ b, g' (x, b) q)
    (fun x => memLp_finsetSum _ fun b _ => hg (x, b)) fun x => memLp_finsetSum _ fun b _ => hg' (x, b)]
  simp only [ex_sum_mul_sum hg hg']

theorem fourLayer_lattice (hL : X.IsLattice) (b : Fin M) (g : Site d L M → Conf p (Site d L M) × W → ℝ)
    (z : Fin d → ZMod L) (q : Conf p (Site d L M) × W) :
    X.fourLayer b g (kBZ L z) q = ((√((L : ℝ) ^ d))⁻¹ : ℝ) * ∑ x, chr z x * (g (x, b) q : ℂ) := by
  rw [fourLayer]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [hL.2]
  rw [exp_kBZ]

theorem fourLayer_neg (b : Fin M) (g : Site d L M → Conf p (Site d L M) × W → ℝ) (k : Fin d → ℝ)
    (q : Conf p (Site d L M) × W) : X.fourLayer b g (-k) q = conj (X.fourLayer b g k q) := by
  simp only [fourLayer, map_mul, map_sum, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib, Complex.ofReal_neg, mul_neg]

/-- The sum of `Re 𝔼 [ĝ(k) ĝ'(-k)]` over the Brillouin zone, for the Fourier sums over one layer. -/
theorem sum_re_ex_fourLayer_mul (hL : X.IsLattice) (b : Fin M) {g g' : Site d L M → Conf p (Site d L M) × W → ℝ}
    (hg : ∀ j, MemLp (g j) 2 X.law) (hg' : ∀ j, MemLp (g' j) 2 X.law) :
    ∑ z, (X.ex fun q => X.fourLayer b g (kBZ L z) q * X.fourLayer b g' (-kBZ L z) q).re =
      ∑ x, X.ex fun q => g (x, b) q * g' (x, b) q := by
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := by have := NeZero.pos L; positivity
  simp only [fourLayer_neg, fourLayer_lattice hL, ex_prefactor]
  rw [← Finset.mul_sum, sum_ex_chr_mul (G := fun x => g (x, b)) (G' := fun x => g' (x, b)) (fun x => hg (x, b))
    fun x => hg' (x, b), ← mul_inv, Real.mul_self_sqrt hLd.le, inv_mul_cancel_left₀ hLd.ne']

end Model

end Parseval

end NoneqMW
