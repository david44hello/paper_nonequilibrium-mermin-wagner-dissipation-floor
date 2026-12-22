-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Defs
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The Gaussian window on the torus: positivity, packing and the weighted Parseval inequality

The kernel is a product over the coordinates of one-dimensional sums. Poisson summation in one dimension writes it as a
sum of Gaussians over the periodic images, which gives positivity. The packing bound compares the sum over all images of
all particles with a Gaussian sum over a fixed grid: the cells of a fine grid contain at most one image each.
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace NoneqMW

/-! ## Sums of products over `ℤᵈ` -/

/-- An absolutely convergent sum over `ℤᵈ` of a product over the coordinates is the product of the sums. -/
theorem summable_and_tsum_prod {R : Type*} [NormedField R] [CompleteSpace R] :
    ∀ {d : ℕ} (f : Fin d → ℤ → R), (∀ c, Summable fun n => ‖f c n‖) →
      (Summable fun z : Fin d → ℤ => ‖∏ c, f c (z c)‖) ∧
        ∑' z : Fin d → ℤ, ∏ c, f c (z c) = ∏ c, ∑' n, f c n := by
  intro d
  induction d with
  | zero =>
    intro f _
    refine ⟨Summable.of_finite, ?_⟩
    simp
  | succ d ih =>
    intro f hf
    obtain ⟨h1, h2⟩ := ih (fun c => f c.succ) fun c => hf c.succ
    have e : ∀ q : ℤ × (Fin d → ℤ),
        ∏ c, f c (Fin.consEquiv (fun _ => ℤ) q c) = f 0 q.1 * ∏ c : Fin d, f c.succ (q.2 c) := by
      intro q
      rw [Fin.prod_univ_succ]
      simp [Fin.consEquiv]
    constructor
    · rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)).summable_iff]
      refine Summable.congr (Summable.mul_norm (hf 0) h1) fun q => ?_
      simp only [Function.comp_apply]
      rw [e]
    · rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)).tsum_eq]
      simp_rw [e]
      rw [← tsum_mul_tsum_of_summable_norm (hf 0) h1, h2, Fin.prod_univ_succ]

/-! ## One-dimensional Gaussian sums -/

theorem summable_gauss_int {a : ℝ} (ha : 0 < a) : Summable fun n : ℤ => Real.exp (-a * (n : ℝ) ^ 2) := by
  have key : Summable fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2) :=
    Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr ha) (f := fun n : ℕ => (n : ℝ) ^ 2) fun i => by
      exact_mod_cast Nat.le_self_pow two_ne_zero i
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using key
  · simpa using key

theorem summable_gauss_int_shift {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Summable fun n : ℤ => Real.exp (-a * ((n : ℝ) - x) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
    ((summable_gauss_int (half_pos ha)).mul_left (Real.exp (a * x ^ 2)))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg ha.le (sq_nonneg ((n : ℝ) - 2 * x))]

/-- The Gaussian weight of one coordinate. -/
def g1 (L Λ : ℝ) (n : ℤ) : ℝ := Real.exp (-(2 * Real.pi * n / L) ^ 2 / (2 * Λ ^ 2))

theorem g1_pos (L Λ : ℝ) (n : ℤ) : 0 < g1 L Λ n := Real.exp_pos _

theorem summable_g1 {L Λ : ℝ} (hL : 0 < L) (hΛ : 0 < Λ) : Summable (g1 L Λ) := by
  have ha : 0 < 2 * Real.pi ^ 2 / (L ^ 2 * Λ ^ 2) := by positivity
  refine (summable_gauss_int ha).congr fun n => ?_
  unfold g1
  congr 1
  field_simp

/-- The sum over the periodic images in one coordinate. -/
def im1 (L Λ x : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-Λ ^ 2 * (L * n - x) ^ 2 / 2)

theorem summable_im1 {L Λ : ℝ} (hL : 0 < L) (hΛ : 0 < Λ) (x : ℝ) :
    Summable fun n : ℤ => Real.exp (-Λ ^ 2 * (L * n - x) ^ 2 / 2) := by
  have ha : 0 < Λ ^ 2 * L ^ 2 / 2 := by positivity
  refine (summable_gauss_int_shift ha (x / L)).congr fun n => ?_
  congr 1
  field_simp

theorem im1_pos {L Λ : ℝ} (hL : 0 < L) (hΛ : 0 < Λ) (x : ℝ) : 0 < im1 L Λ x :=
  (summable_im1 hL hΛ x).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)

/-- Poisson summation in one coordinate. -/
theorem poisson1 {L Λ : ℝ} (hL : 0 < L) (hΛ : 0 < Λ) (x : ℝ) :
    ∑' n : ℤ, (g1 L Λ n : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * n / L * x : ℝ) : ℂ)) =
      ((L * (Λ / √(2 * Real.pi)) * im1 L Λ x : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hΛc : (Λ : ℂ) ≠ 0 := by exact_mod_cast hΛ.ne'
  have hpic : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have ha : 0 < 2 * Real.pi / (L ^ 2 * Λ ^ 2) := by positivity
  have hP := Complex.tsum_exp_neg_quadratic (a := ((2 * Real.pi / (L ^ 2 * Λ ^ 2) : ℝ) : ℂ))
    (by simpa only [Complex.ofReal_re] using ha) (Complex.I * ((x / L : ℝ) : ℂ))
  have hl : ∀ n : ℤ, (g1 L Λ n : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * n / L * x : ℝ) : ℂ)) =
      Complex.exp (-Real.pi * ((2 * Real.pi / (L ^ 2 * Λ ^ 2) : ℝ) : ℂ) * (n : ℂ) ^ 2 +
        2 * Real.pi * (Complex.I * ((x / L : ℝ) : ℂ)) * n) := by
    intro n
    unfold g1
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
  have hr : ∀ n : ℤ, Complex.exp (-Real.pi / ((2 * Real.pi / (L ^ 2 * Λ ^ 2) : ℝ) : ℂ) *
      ((n : ℂ) + Complex.I * (Complex.I * ((x / L : ℝ) : ℂ))) ^ 2) =
        ((Real.exp (-Λ ^ 2 * (L * n - x) ^ 2 / 2) : ℝ) : ℂ) := by
    intro n
    rw [Complex.ofReal_exp, ← mul_assoc, Complex.I_mul_I]
    congr 1
    push_cast
    field_simp
    ring
  have hc : (1 : ℂ) / ((2 * Real.pi / (L ^ 2 * Λ ^ 2) : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      ((L * (Λ / √(2 * Real.pi)) : ℝ) : ℂ) := by
    have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, ← Complex.ofReal_cpow ha.le, ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity),
      ← mul_pow, Real.sqrt_sq (by positivity)]
    push_cast
    have : ((√(2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne'
    field_simp
  simp_rw [hl]
  rw [hP, hc]
  simp_rw [hr]
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_mul]
  rfl

/-! ## The kernel -/

theorem wG_mode_eq {d : ℕ} (L Λ : ℝ) (z : Fin d → ℤ) : wG Λ (mode L z) = ∏ c, g1 L Λ (z c) := by
  unfold wG g1 sq mode
  rw [← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]

theorem wG_pos {d : ℕ} (Λ : ℝ) (k : Fin d → ℝ) : 0 < wG Λ k := Real.exp_pos _

theorem summable_wG {d : ℕ} {L Λ : ℝ} (hL : 0 < L) (hΛ : 0 < Λ) :
    Summable fun z : Fin d → ℤ => wG Λ (mode L z) := by
  have h := (summable_and_tsum_prod (fun _ : Fin d => g1 L Λ) fun _ => (summable_g1 hL hΛ).norm).1.of_norm
  exact h.congr fun z => (wG_mode_eq L Λ z).symm

/-- The kernel as a product of one-dimensional image sums. -/
theorem wHatC_eq_prod {d : ℕ} {L Λ : ℝ} (hL : 0 < L) (hΛ : 0 < Λ) (r : Fin d → ℝ) :
    wHatC L Λ r = ((∏ c, (Λ / √(2 * Real.pi) * im1 L Λ (r c)) : ℝ) : ℂ) := by
  have hs : ∀ c : Fin d, Summable fun n : ℤ =>
      ‖(g1 L Λ n : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * n / L * r c : ℝ) : ℂ))‖ := by
    intro c
    refine (summable_g1 hL hΛ).congr fun n => ?_
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (g1_pos _ _ _).le]
  have h := (summable_and_tsum_prod _ hs).2
  have ht : ∀ z : Fin d → ℤ, (wG Λ (mode L z) : ℂ) * Complex.exp (Complex.I * (∑ c, mode L z c * r c : ℝ)) =
      ∏ c, (g1 L Λ (z c) : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * z c / L * r c : ℝ) : ℂ)) := by
    intro z
    rw [wG_mode_eq, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum, Complex.ofReal_prod,
      Complex.ofReal_sum]
    rfl
  unfold wHatC
  simp_rw [ht]
  rw [h]
  simp_rw [poisson1 hL hΛ]
  rw [← Complex.ofReal_prod, ← Complex.ofReal_mul]
  congr 1
  simp_rw [mul_assoc]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc,
    one_div, inv_mul_cancel₀ (pow_ne_zero _ hL.ne'), one_mul]

theorem wHat_eq_prod {d : ℕ} {L Λ : ℝ} (hL : 0 < L) (hΛ : 0 < Λ) (r : Fin d → ℝ) :
    wHat L Λ r = ∏ c, (Λ / √(2 * Real.pi) * im1 L Λ (r c)) := by
  rw [wHat, wHatC_eq_prod hL hΛ, Complex.ofReal_re]

/-- The kernel is real. -/
theorem wHatC_eq {d : ℕ} {L Λ : ℝ} (hL : 0 < L) (hΛ : 0 < Λ) (r : Fin d → ℝ) : wHatC L Λ r = (wHat L Λ r : ℂ) := by
  rw [wHat, wHatC_eq_prod hL hΛ, Complex.ofReal_re]

/-- The kernel is strictly positive (Poisson summation). -/
theorem wHat_pos {d : ℕ} {L Λ : ℝ} (hL : 0 < L) (hΛ : 0 < Λ) (r : Fin d → ℝ) : 0 < wHat L Λ r := by
  rw [wHat_eq_prod hL hΛ]
  have := Real.pi_pos
  exact Finset.prod_pos fun c _ => mul_pos (by positivity) (im1_pos hL hΛ _)

/-- The kernel as a sum of Gaussians over the periodic images. -/
theorem wHat_eq_images {d : ℕ} {L Λ : ℝ} (hL : 0 < L) (hΛ : 0 < Λ) (r : Fin d → ℝ) :
    wHat L Λ r = (Λ / √(2 * Real.pi)) ^ d *
      ∑' z : Fin d → ℤ, ∏ c, Real.exp (-Λ ^ 2 * (L * z c - r c) ^ 2 / 2) := by
  rw [wHat_eq_prod hL hΛ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    (summable_and_tsum_prod (fun (c : Fin d) (n : ℤ) => Real.exp (-Λ ^ 2 * (L * n - r c) ^ 2 / 2))
      fun c => (summable_im1 hL hΛ (r c)).norm).2]
  rfl

/-! ## Packing -/

/-- The minimum-image displacement is the shortest one among all periodic images. -/
theorem disp_sq_le {L : ℝ} (hL : 0 < L) (x : ℝ) (n : ℤ) : disp L x ^ 2 ≤ (L * n - x) ^ 2 := by
  unfold disp
  obtain ⟨u, rfl⟩ : ∃ u, x = L * u := ⟨x / L, by field_simp⟩
  rw [mul_div_cancel_left₀ _ hL.ne']
  have h1 := Int.le_ceil (u - 1 / 2)
  have h2 := Int.ceil_lt_add_one (u - 1 / 2)
  set k : ℤ := ⌈u - 1 / 2⌉
  have key : (u - k) ^ 2 ≤ (n - u) ^ 2 := by
    rcases lt_trichotomy n k with h | h | h
    · have h' : (n : ℝ) + 1 ≤ k := by exact_mod_cast h
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k - n) (by linarith : (0 : ℝ) ≤ 2 * u - n - k)]
    · rw [h]
      apply le_of_eq
      ring
    · have h' : (k : ℝ) + 1 ≤ n := by exact_mod_cast h
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n - k) (by linarith : (0 : ℝ) ≤ n + k - 2 * u)]
  nlinarith [mul_le_mul_of_nonneg_left key (sq_nonneg L)]

/-- A Gaussian at a point is bounded by a wider Gaussian at the grid cell of the point. -/
theorem gauss_le_cell {Λ a : ℝ} (ha : 0 < a) (y : ℝ) :
    Real.exp (-Λ ^ 2 * y ^ 2 / 2) ≤
      Real.exp (Λ ^ 2 * a ^ 2 / 2) * Real.exp (-(Λ ^ 2 * a ^ 2 / 4) * (⌊y / a⌋ : ℝ) ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  obtain ⟨v, rfl⟩ : ∃ v, y = a * v := ⟨y / a, by field_simp⟩
  rw [mul_div_cancel_left₀ _ ha.ne']
  have h1 := Int.floor_le v
  have h2 := Int.lt_floor_add_one v
  set m : ℤ := ⌊v⌋
  have key : (m : ℝ) ^ 2 / 2 - 1 ≤ v ^ 2 := by
    nlinarith [sq_nonneg (2 * v - m), mul_nonneg (sub_nonneg.mpr h1) (by linarith : (0 : ℝ) ≤ m + 1 - v)]
  nlinarith [mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ Λ ^ 2 * a ^ 2)]

/-- A cell of the grid of side `a` contains at most one periodic image of one particle. -/
theorem cell_injective {d : ℕ} {rhc L a : ℝ} (hL : 0 < L) (ha : 0 < a) (haL : a ≤ L)
    (had : d * a ^ 2 < rhc ^ 2) {ι : Type} (r : ι → Fin d → ℝ)
    (hd : ∀ i j, i ≠ j → rhc ^ 2 ≤ ∑ c, disp L (r i c - r j c) ^ 2) (q : Fin d → ℝ) :
    Function.Injective fun (p : ι × (Fin d → ℤ)) (c : Fin d) => ⌊(L * p.2 c - (q c - r p.1 c)) / a⌋ := by
  rintro ⟨j, z⟩ ⟨j', z'⟩ h
  have hc : ∀ c, |L * (z c - z' c) + (r j c - r j' c)| < a := by
    intro c
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun h c)
    simp only at h1
    rw [← sub_div, abs_div, abs_of_pos ha, div_lt_one ha] at h1
    refine lt_of_eq_of_lt (congrArg _ ?_) h1
    ring
  by_cases hj : j = j'
  · subst hj
    refine Prod.ext rfl (funext fun c => ?_)
    by_contra hne
    have h1 := hc c
    rw [sub_self, add_zero, abs_mul, abs_of_pos hL] at h1
    have h2 : (1 : ℝ) ≤ |(z c : ℝ) - z' c| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
    nlinarith
  · exfalso
    have h1 := hd j j' hj
    have h2 : ∑ c, disp L (r j c - r j' c) ^ 2 ≤ ∑ _c : Fin d, a ^ 2 := by
      refine Finset.sum_le_sum fun c _ => (disp_sq_le hL _ (z' c - z c)).trans ?_
      have h3 : L * ((z' c - z c : ℤ) : ℝ) - (r j c - r j' c) = -(L * (z c - z' c) + (r j c - r j' c)) := by
        push_cast
        ring
      rw [h3, neg_sq]
      exact sq_le_sq' (abs_lt.mp (hc c)).1.le (abs_lt.mp (hc c)).2.le
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    linarith

/-- Hard-core exclusion bounds the local packing density, uniformly in the number of particles and in the box. -/
theorem packing {d : ℕ} {rhc Λ L0 : ℝ} (hr : 0 < rhc) (hΛ : 0 < Λ) (hL0 : 0 < L0) :
    ∃ MΛ : ℝ, 0 < MΛ ∧ ∀ L, L0 ≤ L → ∀ (ι : Type) [Fintype ι] (r : ι → Fin d → ℝ),
      (∀ i j, i ≠ j → rhc ^ 2 ≤ ∑ c, disp L (r i c - r j c) ^ 2) →
      ∀ i, ∑ j, wHat L Λ (fun c => r i c - r j c) ≤ MΛ := by
  have hpi := Real.pi_pos
  obtain ⟨a, ha, haL0, had⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ L0 ∧ d * a ^ 2 < rhc ^ 2 := by
    refine ⟨min L0 (rhc / (d + 1)), lt_min hL0 (by positivity), min_le_left _ _, ?_⟩
    have h1 : min L0 (rhc / (d + 1)) ^ 2 ≤ (rhc / (d + 1)) ^ 2 :=
      pow_le_pow_left₀ (lt_min hL0 (by positivity)).le (min_le_right _ _) 2
    refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)).trans_lt ?_
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have h2 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith [mul_pos hr hr, mul_nonneg (mul_pos hr hr).le h2, mul_nonneg (mul_pos hr hr).le (mul_nonneg h2 h2)]
  -- the Gaussian sum over the grid
  set G : (Fin d → ℤ) → ℝ := fun m =>
    ∏ c, (Real.exp (Λ ^ 2 * a ^ 2 / 2) * Real.exp (-(Λ ^ 2 * a ^ 2 / 4) * (m c : ℝ) ^ 2)) with hG
  have hG0 : ∀ m, 0 < G m := fun m => Finset.prod_pos fun c _ => by positivity
  have hGs : Summable G :=
    (summable_and_tsum_prod
      (fun (_ : Fin d) (n : ℤ) => Real.exp (Λ ^ 2 * a ^ 2 / 2) * Real.exp (-(Λ ^ 2 * a ^ 2 / 4) * (n : ℝ) ^ 2))
      fun _ => ((summable_gauss_int (by positivity)).mul_left _).norm).1.of_norm
  refine ⟨(Λ / √(2 * Real.pi)) ^ d * ∑' m, G m,
    mul_pos (by positivity) (hGs.tsum_pos (fun m => (hG0 m).le) 0 (hG0 0)), ?_⟩
  intro L hL ι _ r hd i
  have hLp : 0 < L := hL0.trans_le hL
  simp_rw [wHat_eq_images hLp hΛ]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set φ : ι × (Fin d → ℤ) → Fin d → ℤ := fun p c => ⌊(L * p.2 c - (r i c - r p.1 c)) / a⌋ with hφ
  have hinj : Function.Injective φ := cell_injective hLp ha (haL0.trans hL) had r hd (r i)
  set F : ι × (Fin d → ℤ) → ℝ := fun p =>
    ∏ c, Real.exp (-Λ ^ 2 * (L * p.2 c - (r i c - r p.1 c)) ^ 2 / 2) with hF
  have hF0 : ∀ p, 0 ≤ F p := fun p => Finset.prod_nonneg fun c _ => (Real.exp_pos _).le
  have hle : ∀ p, F p ≤ G (φ p) := fun p =>
    Finset.prod_le_prod₀ (fun c _ => (Real.exp_pos _).le) fun c _ => gauss_le_cell ha _
  have hGφ : Summable fun p => G (φ p) := hGs.comp_injective hinj
  have hFs : Summable F := Summable.of_nonneg_of_le hF0 hle hGφ
  calc ∑ j, ∑' z : Fin d → ℤ, F (j, z) = ∑' p, F p := by rw [hFs.tsum_prod, tsum_fintype]
    _ ≤ ∑' p, G (φ p) := hFs.tsum_le_tsum hle hGφ
    _ ≤ ∑' m, G m := tsum_comp_le_tsum_of_inj hGs (fun m => (hG0 m).le) hinj

/-! ## The weighted Parseval inequality -/

/-- The kernel as a cosine series. -/
theorem hasSum_wHat {d : ℕ} {L Λ : ℝ} (hL : 0 < L) (hΛ : 0 < Λ) (r : Fin d → ℝ) :
    HasSum (fun z : Fin d → ℤ => 1 / L ^ d * (wG Λ (mode L z) * Real.cos (∑ c, mode L z c * r c)))
      (wHat L Λ r) := by
  have hs : Summable fun z : Fin d → ℤ =>
      (wG Λ (mode L z) : ℂ) * Complex.exp (Complex.I * (∑ c, mode L z c * r c : ℝ)) := by
    refine Summable.of_norm ((summable_wG hL hΛ).congr fun z => ?_)
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (wG_pos _ _).le]
  have h := Complex.hasSum_re (hs.hasSum.mul_left ((1 / L ^ d : ℝ) : ℂ))
  refine h.congr_fun fun z => ?_
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]

theorem wHat_sub_comm {d : ℕ} {L Λ : ℝ} (hL : 0 < L) (hΛ : 0 < Λ) (r r' : Fin d → ℝ) :
    wHat L Λ (fun c => r c - r' c) = wHat L Λ (fun c => r' c - r c) := by
  refine (hasSum_wHat hL hΛ _).unique ((hasSum_wHat hL hΛ _).congr_fun fun z => ?_)
  rw [← Real.cos_neg, ← Finset.sum_neg_distrib]
  congr 3
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- The square of a trigonometric sum as a double sum of cosines. -/
theorem norm_sq_trig {ι : Type} [Fintype ι] (θ x : ι → ℝ) :
    ‖∑ j, Complex.exp (Complex.I * (θ j : ℝ)) * (x j : ℂ)‖ ^ 2 =
      ∑ i, ∑ j, x i * x j * Real.cos (θ i - θ j) := by
  have hre : (∑ j, Complex.exp (Complex.I * (θ j : ℝ)) * (x j : ℂ)).re = ∑ j, Real.cos (θ j) * x j := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.re_mul_ofReal, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have him : (∑ j, Complex.exp (Complex.I * (θ j : ℝ)) * (x j : ℂ)).im = ∑ j, Real.sin (θ j) * x j := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.im_mul_ofReal, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him, Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.cos_sub]
  ring

/-- The Parseval identity: the weighted sum over the modes is the quadratic form of the kernel. -/
theorem hasSum_parseval {d : ℕ} {L Λ : ℝ} (hL : 0 < L) (hΛ : 0 < Λ) {ι : Type} [Fintype ι] (r : ι → Fin d → ℝ)
    (x : ι → ℝ) :
    HasSum (fun z : Fin d → ℤ => 1 / L ^ d * (wG Λ (mode L z) *
      ‖∑ j, Complex.exp (Complex.I * (∑ c, mode L z c * r j c : ℝ)) * (x j : ℂ)‖ ^ 2))
      (∑ i, ∑ j, x i * x j * wHat L Λ (fun c => r i c - r j c)) := by
  have h := hasSum_sum (s := Finset.univ) fun (i : ι) _ => hasSum_sum (s := Finset.univ) fun (j : ι) _ =>
    (hasSum_wHat hL hΛ fun c => r i c - r j c).mul_left (x i * x j)
  refine h.congr_fun fun z => ?_
  rw [norm_sq_trig, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  simp_rw [mul_sub]
  ring

/-- The weighted Parseval inequality. -/
theorem weighted_parseval {d : ℕ} {L Λ : ℝ} (hL : 0 < L) (hΛ : 0 < Λ) {ι : Type} [Fintype ι] (r : ι → Fin d → ℝ)
    (x : ι → ℝ) :
    Summable (fun z : Fin d → ℤ => wG Λ (mode L z) *
      ‖∑ j, Complex.exp (Complex.I * (∑ c, mode L z c * r j c : ℝ)) * (x j : ℂ)‖ ^ 2) ∧
    1 / L ^ d * ∑' z : Fin d → ℤ, wG Λ (mode L z) *
      ‖∑ j, Complex.exp (Complex.I * (∑ c, mode L z c * r j c : ℝ)) * (x j : ℂ)‖ ^ 2 ≤
      ∑ i, (∑ j, wHat L Λ (fun c => r i c - r j c)) * x i ^ 2 := by
  have h := hasSum_parseval hL hΛ r x
  have hne : (1 : ℝ) / L ^ d ≠ 0 := by positivity
  refine ⟨(summable_mul_left_iff hne).mp h.summable, ?_⟩
  rw [← tsum_mul_left, h.tsum_eq]
  set W : ι → ι → ℝ := fun i j => wHat L Λ (fun c => r i c - r j c) with hW
  have hW0 : ∀ i j, 0 < W i j := fun i j => wHat_pos hL hΛ _
  have hWs : ∀ i j, W i j = W j i := fun i j => wHat_sub_comm hL hΛ _ _
  have h1 : ∑ i, ∑ j, x i * x j * W i j ≤ ∑ i, ∑ j, (W i j * x i ^ 2 / 2 + W i j * x j ^ 2 / 2) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    nlinarith [mul_nonneg (hW0 i j).le (sq_nonneg (x i - x j))]
  have h2 : ∑ i, ∑ j, W i j * x j ^ 2 / 2 = ∑ i, ∑ j, W i j * x i ^ 2 / 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hWs]
  refine h1.trans (le_of_eq ?_)
  simp_rw [Finset.sum_add_distrib]
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end NoneqMW
