-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Defs
public import NoneqMW.Proofs.Equivariance
public import NoneqMW.Analysis.LatticeSums
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Auxiliary results for the directional force stiffness

Quadratic forms, the minimum-image displacement and the averaged stiffness matrix.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace NoneqMW

namespace StiffAux

open Model (lamMax)

/-! ## Quadratic forms and the largest eigenvalue -/

section Quad

variable {d : ℕ}

theorem zero_le_sq (k : Fin d → ℝ) : 0 ≤ sq k := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem qf_le_abs (B : Matrix (Fin d) (Fin d) ℝ) {u : Fin d → ℝ} (hu : sq u = 1) :
    ∑ c, ∑ c', u c * B c c' * u c' ≤ ∑ c, ∑ c', |B c c'| := by
  have h1 : ∀ c, |u c| ≤ 1 := fun c => by
    rw [← sq_le_one_iff_abs_le_one, ← hu]
    exact Finset.single_le_sum (f := fun c => u c ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
  refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun c' _ => ?_
  calc u c * B c c' * u c' ≤ |u c * B c c' * u c'| := le_abs_self _
    _ = |u c| * |B c c'| * |u c'| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |B c c'| * 1 := by gcongr <;> exact h1 _
    _ = _ := by ring

/-- The quadratic form of a matrix is bounded above on the unit sphere. -/
theorem bddAbove_qf (B : Matrix (Fin d) (Fin d) ℝ) :
    BddAbove (Set.range fun u : {u : Fin d → ℝ // sq u = 1} => ∑ c, ∑ c', u.1 c * B c c' * u.1 c') :=
  ⟨_, by rintro _ ⟨u, rfl⟩; exact qf_le_abs B u.2⟩

theorem qf_le_lamMax_of_unit (B : Matrix (Fin d) (Fin d) ℝ) {u : Fin d → ℝ} (hu : sq u = 1) :
    ∑ c, ∑ c', u c * B c c' * u c' ≤ lamMax B :=
  le_ciSup (bddAbove_qf B) ⟨u, hu⟩

/-- `kᵀ B k ≤ λ_max(B) |k|²` -/
theorem qf_le_lamMax (B : Matrix (Fin d) (Fin d) ℝ) (k : Fin d → ℝ) :
    ∑ c, ∑ c', k c * B c c' * k c' ≤ lamMax B * sq k := by
  rcases (zero_le_sq k).eq_or_lt with h | h
  · have hk : ∀ c, k c = 0 := fun c => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h.symm c (Finset.mem_univ c)
      simpa using this
    simp [hk, ← h]
  · obtain ⟨r, hr, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = sq k := ⟨√(sq k), Real.sqrt_pos.2 h, Real.sq_sqrt h.le⟩
    have hu : sq (fun c => r⁻¹ * k c) = 1 := by
      have : sq (fun c => r⁻¹ * k c) = r⁻¹ ^ 2 * sq k := by simp only [sq, mul_pow, ← Finset.mul_sum]
      rw [this, ← hr2]; field_simp
    have h2 : ∑ c, ∑ c', k c * B c c' * k c' =
        (∑ c, ∑ c', (r⁻¹ * k c) * B c c' * (r⁻¹ * k c')) * sq k := by
      rw [← hr2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c' _ => ?_
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_right (qf_le_lamMax_of_unit B hu) h.le

theorem lamMax_le {B : Matrix (Fin d) (Fin d) ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ u : Fin d → ℝ, sq u = 1 → ∑ c, ∑ c', u c * B c c' * u c' ≤ b) : lamMax B ≤ b :=
  Real.iSup_le (fun u => h u.1 u.2) hb

/-- The quadratic form of a sum of weighted rank one matrices. -/
theorem qf_rankOne {β : Type} (t : Finset β) (g : β → ℝ) (v : β → Fin d → ℝ) (k : Fin d → ℝ) :
    ∑ c, ∑ c', k c * (∑ j ∈ t, g j * (v j c * v j c')) * k c' = ∑ j ∈ t, g j * (∑ c, k c * v j c) ^ 2 := by
  have h : ∀ j, (∑ c, k c * v j c) ^ 2 = ∑ c, ∑ c', k c * (v j c * v j c') * k c' := by
    intro j
    rw [pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => by ring
  simp only [h, Finset.mul_sum, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun j _ => by ring

end Quad

/-! ## The minimum-image displacement -/

theorem abs_disp_le {L : ℝ} (hL : 0 < L) (x : ℝ) : |disp L x| ≤ L / 2 := by
  have h1 := Int.le_ceil (x / L - 1 / 2)
  have h2 := Int.ceil_lt_add_one (x / L - 1 / 2)
  have h3 : disp L x = L * (x / L - ⌈x / L - 1 / 2⌉) := by rw [disp]; field_simp
  have h4 : |x / L - ⌈x / L - 1 / 2⌉| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  rw [h3, abs_mul, abs_of_pos hL]
  linarith [mul_le_mul_of_nonneg_left h4 hL.le]

theorem measurable_disp (L : ℝ) : Measurable (disp L) := by
  unfold disp
  exact measurable_id.sub (measurable_const.mul
    ((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp ((measurable_id.div_const L).sub_const _).ceil))

section Law

variable {p d : ℕ} {ι W : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace W] {X : Model p d ι W}

theorem measurable_dvec (hX : X.Admissible) (i j : ι) (c : Fin d) :
    Measurable fun q : Conf p ι × W => X.dvec q.2 i j c :=
  (measurable_disp X.Len).comp (((hX.pos_meas i c).comp measurable_snd).sub ((hX.pos_meas j c).comp measurable_snd))

theorem dvec_self (w : W) (i : ι) (c : Fin d) : X.dvec w i i c = 0 := by
  rw [Model.dvec, sub_self, Model.disp_zero]

theorem abs_dF_mul_integrable (hX : X.Admissible) (a : Fin (p + 1)) (i j : ι) (c c' : Fin d) :
    Integrable (fun q => |X.dF a i j q| * (X.dvec q.2 i j c * X.dvec q.2 i j c')) X.law := by
  have h := (hX.dF_integrable a i j).abs.bdd_mul (c := X.Len / 2 * (X.Len / 2))
    ((measurable_dvec hX i j c).mul (measurable_dvec hX i j c')).aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  · exact h.congr (Eventually.of_forall fun q => mul_comm _ _)
  · have h1 := abs_disp_le hX.Len_pos (X.pos q.2 i c - X.pos q.2 j c)
    have h2 := abs_disp_le hX.Len_pos (X.pos q.2 i c' - X.pos q.2 j c')
    have := hX.Len_pos
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)

theorem sq_expand (k v : Fin d → ℝ) (g : ℝ) :
    g * (∑ c, k c * v c) ^ 2 = ∑ c, ∑ c', k c * (g * (v c * v c')) * k c' := by
  have := qf_rankOne (Finset.univ : Finset Unit) (fun _ => g) (fun _ => v) k
  simpa using this.symm

theorem abs_dF_mul_sq_integrable (hX : X.Admissible) (a : Fin (p + 1)) (i j : ι) (k : Fin d → ℝ) :
    Integrable (fun q => |X.dF a i j q| * (∑ c, k c * X.dvec q.2 i j c) ^ 2) X.law := by
  simp only [sq_expand]
  exact integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun c' _ =>
    ((abs_dF_mul_integrable hX a i j c c').const_mul _).mul_const _

theorem ex_sq_expand (hX : X.Admissible) (a : Fin (p + 1)) (i j : ι) (k : Fin d → ℝ) :
    X.ex (fun q => |X.dF a i j q| * (∑ c, k c * X.dvec q.2 i j c) ^ 2) =
      ∑ c, ∑ c', k c * X.ex (fun q => |X.dF a i j q| * (X.dvec q.2 i j c * X.dvec q.2 i j c')) * k c' := by
  have hint := fun c c' => ((abs_dF_mul_integrable hX a i j c c').const_mul (k c)).mul_const (k c')
  simp only [Model.ex, sq_expand]
  rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun c' _ => hint c c']
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum _ fun c' _ => hint c c']
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [integral_mul_const, integral_const_mul]

/-- The ensemble average of the stiffness matrix. -/
def avgMat (X : Model p d ι W) (a : Fin (p + 1)) : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun c c' =>
  1 / X.N * ∑ i, ∑ j with j ≠ i, X.ex fun q => |X.dF a i j q| * (X.dvec q.2 i j c * X.dvec q.2 i j c')

theorem qf_avgMat (hX : X.Admissible) (a : Fin (p + 1)) (k : Fin d → ℝ) :
    ∑ c, ∑ c', k c * avgMat X a c c' * k c' =
      1 / X.N * ∑ i, ∑ j with j ≠ i, X.ex fun q => |X.dF a i j q| * (∑ c, k c * X.dvec q.2 i j c) ^ 2 := by
  simp only [ex_sq_expand hX, avgMat, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  symm
  calc _ = ∑ i, ∑ c, ∑ j with j ≠ i, ∑ c', 1 / X.N *
          (k c * X.ex (fun q => |X.dF a i j q| * (X.dvec q.2 i j c * X.dvec q.2 i j c')) * k c') :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ c, ∑ i, ∑ j with j ≠ i, ∑ c', 1 / X.N *
          (k c * X.ex (fun q => |X.dF a i j q| * (X.dvec q.2 i j c * X.dvec q.2 i j c')) * k c') :=
        Finset.sum_comm
    _ = ∑ c, ∑ i, ∑ c', ∑ j with j ≠ i, 1 / X.N *
          (k c * X.ex (fun q => |X.dF a i j q| * (X.dvec q.2 i j c * X.dvec q.2 i j c')) * k c') :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring

theorem CFavg_eq : X.CFavg = 1 / 2 * ⨆ a : Fin (p + 1), lamMax (avgMat X a) := rfl

theorem abs_ex_le (hX : X.Admissible) (a : Fin (p + 1)) (i j : ι) (k : Fin d → ℝ) :
    |X.ex fun q => (1 - Real.cos (∑ c, k c * X.dvec q.2 i j c)) * X.dF a i j q| ≤
      1 / 2 * X.ex fun q => |X.dF a i j q| * (∑ c, k c * X.dvec q.2 i j c) ^ 2 := by
  rw [Model.ex, Model.ex, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((abs_dF_mul_sq_integrable hX a i j k).const_mul _)
    (Eventually.of_forall fun q => ?_)
  set t := ∑ c, k c * X.dvec q.2 i j c
  have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
  have h2 := Real.cos_le_one t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith)]
  have h3 := mul_le_mul_of_nonneg_right (show 1 - Real.cos t ≤ t ^ 2 / 2 by linarith) (abs_nonneg (X.dF a i j q))
  linarith

theorem one_div_N_nonneg : 0 ≤ 1 / X.N := by unfold Model.N; positivity

/-- `|K_α(k)| ≤ ½ kᵀ B k` with the averaged stiffness matrix `B`. -/
theorem abs_K_le (hX : X.Admissible) (a : Fin (p + 1)) (k : Fin d → ℝ) :
    |X.K a k| ≤ 1 / 2 * ∑ c, ∑ c', k c * avgMat X a c c' * k c' := by
  rw [qf_avgMat hX, Model.K, abs_mul, abs_of_nonneg one_div_N_nonneg, mul_left_comm (1 / 2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ one_div_N_nonneg
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ≠ i)]
  have h0 : ∑ j with ¬ j ≠ i, X.ex (fun q => (1 - Real.cos (∑ c, k c * X.dvec q.2 i j c)) * X.dF a i j q) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j = i := by simpa using hj
    subst hj'
    simp [dvec_self, Model.ex]
  rw [h0, add_zero, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => abs_ex_le hX a i j k)

theorem CFavg_le_CFsharp (hX : X.Admissible) : ENNReal.ofReal X.CFavg ≤ X.CFsharp := by
  rw [CFavg_eq, Model.CFsharp, ENNReal.ofReal_mul (by norm_num)]
  have hhalf : ENNReal.ofReal (1 / 2) = 1 / 2 := by
    rw [ENNReal.ofReal_div_of_pos two_pos]; simp
  rw [hhalf]
  refine mul_le_mul_right ?_ _
  set f : W → ℝ≥0∞ := fun w => ⨆ s : {s : Conf p ι // OnSph s}, ⨆ i : ι, ⨆ a : Fin (p + 1),
    ENNReal.ofReal (lamMax (Matrix.of fun c c' =>
      ∑ j with j ≠ i, |X.dF a i j (s.1, w)| * (X.dvec w i j c * X.dvec w i j c'))) with hf
  by_cases htop : essSup f X.base = ∞
  · rw [htop]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal htop]
  set b := (essSup f X.base).toReal
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have := hX.total
  have := hX.sigmaFinite
  have hae : ∀ᵐ q ∂X.law, f q.2 ≤ essSup f X.base :=
    Model.law_ac (Measure.quasiMeasurePreserving_snd.ae (ENNReal.ae_le_essSup f))
  refine ciSup_le fun a => lamMax_le hb fun u hu => ?_
  rw [qf_avgMat hX]
  have hi : ∀ i, ∑ j with j ≠ i, X.ex (fun q => |X.dF a i j q| * (∑ c, u c * X.dvec q.2 i j c) ^ 2) ≤ b := by
    intro i
    simp only [Model.ex]
    rw [← integral_finsetSum _ fun j _ => abs_dF_mul_sq_integrable hX a i j u]
    have hle : ∫ q, ∑ j with j ≠ i, |X.dF a i j q| * (∑ c, u c * X.dvec q.2 i j c) ^ 2 ∂X.law ≤ ∫ _q, b ∂X.law := by
      refine integral_mono_ae (integrable_finsetSum _ fun j _ => abs_dF_mul_sq_integrable hX a i j u)
        (integrable_const b) ?_
      filter_upwards [hae, Model.ae_onSph_law hX] with q hq hs
      have h1 : ENNReal.ofReal (lamMax (Matrix.of fun c c' =>
          ∑ j with j ≠ i, |X.dF a i j (q.1, q.2)| * (X.dvec q.2 i j c * X.dvec q.2 i j c'))) ≤ f q.2 :=
        le_iSup_of_le (⟨q.1, hs⟩ : {s : Conf p ι // OnSph s}) (le_iSup_of_le i (le_iSup_of_le a le_rfl))
      have h2 := (ENNReal.ofReal_le_iff_le_toReal htop).1 (h1.trans hq)
      refine le_trans (le_of_eq ?_) ((qf_le_lamMax_of_unit _ hu).trans h2)
      simp only [Matrix.of_apply]
      exact (qf_rankOne _ (fun j => |X.dF a i j q|) (fun j => X.dvec q.2 i j) u).symm
    simpa using hle
  have hN : 1 / X.N * ∑ _i : ι, b ≤ b := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Model.N, ← mul_assoc]
    refine mul_le_of_le_one_left hb ?_
    rw [one_div]
    exact inv_mul_le_one
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hi i) one_div_N_nonneg).trans hN

end Law

end StiffAux

end NoneqMW
