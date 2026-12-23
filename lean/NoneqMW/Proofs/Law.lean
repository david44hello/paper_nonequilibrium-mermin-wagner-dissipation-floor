-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Proofs.SphereCalc
public import Mathlib.Tactic.FieldSimp

/-!
# The law `π` and integration by parts under it
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace NoneqMW.Model

variable {p d : ℕ} {ι W : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace W] {X : Model p d ι W}

theorem ae_onSph_ref (hX : X.Admissible) : ∀ᵐ q ∂X.ref, OnSph q.1 := by
  have := hX.sigmaFinite
  exact Measure.quasiMeasurePreserving_fst.ae ae_onSph

theorem law_ac : X.law ≪ X.ref := withDensity_absolutelyContinuous _ _

theorem ae_onSph_law (hX : X.Admissible) : ∀ᵐ q ∂X.law, OnSph q.1 := law_ac (ae_onSph_ref hX)

theorem ex_eq_ref (hX : X.Admissible) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : Conf p ι × W → G) :
    X.ex f = ∫ q, X.dens q.1 q.2 • f q ∂X.ref := by
  rw [ex, law, integral_withDensity_eq_integral_toReal_smul hX.dens_meas.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_onSph_ref hX] with q hq
  rw [ENNReal.toReal_ofReal (hX.dens_pos _ _ hq).le]

theorem integrable_law_iff (hX : X.Admissible) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : Conf p ι × W → G) : Integrable f X.law ↔ Integrable (fun q => X.dens q.1 q.2 • f q) X.ref := by
  rw [law, integrable_withDensity_iff_integrable_smul' hX.dens_meas.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [ae_onSph_ref hX] with q hq
  rw [ENNReal.toReal_ofReal (hX.dens_pos _ _ hq).le]

/-- `ℒ_{j,α} ln π = (ℒ_{j,α} π)/π` on the spheres. -/
theorem score_eq (hX : X.Admissible) (a : Fin (p + 1)) (j : ι) (q : Conf p ι × W) (hq : OnSph q.1) :
    X.score a j q = Lk j a (fun s => X.dens s q.2) q.1 / X.dens q.1 q.2 :=
  Lk_log (hX.dens_smooth q.2) (fun s hs => hX.dens_pos s q.2 hs) hq j a

/-- **Integration by parts under the law `π`.** -/
theorem ex_mul_score (hX : X.Admissible) {g : Conf p ι × W → ℝ} (hg : ∀ w, SphC 1 fun s => g (s, w)) (j : ι)
    (a : Fin (p + 1)) (h1 : Integrable (fun q => g q * X.score a j q) X.law)
    (h2 : Integrable (fun q => Lk j a (fun s => g (s, q.2)) q.1) X.law) :
    X.ex (fun q => g q * X.score a j q) = -X.ex fun q => Lk j a (fun s => g (s, q.2)) q.1 := by
  have := hX.sigmaFinite
  rw [eq_neg_iff_add_eq_zero, ex, ex, ← integral_add h1 h2]
  change X.ex (fun q => g q * X.score a j q + Lk j a (fun s => g (s, q.2)) q.1) = 0
  have h12 := (integrable_law_iff hX _).1 (h1.add h2)
  rw [ex_eq_ref hX]
  rw [ref] at h12 ⊢
  refine (integral_prod_symm _ h12).trans ?_
  refine (integral_congr_ae (Eventually.of_forall fun w => ?_)).trans (integral_zero _ _)
  change ∫ s, X.dens s w • (g (s, w) * X.score a j (s, w) + Lk j a (fun s => g (s, w)) s) ∂sphPi p ι = 0
  rw [← integral_Lk ((hX.dens_smooth w).mul (hg w)) j a]
  refine integral_congr_ae ?_
  filter_upwards [ae_onSph] with s hs
  rw [Lk_mul (hX.dens_smooth w) (hg w) hs, score_eq hX a j (s, w) hs, smul_eq_mul]
  have := (hX.dens_pos s w hs).ne'
  field_simp

end NoneqMW.Model
