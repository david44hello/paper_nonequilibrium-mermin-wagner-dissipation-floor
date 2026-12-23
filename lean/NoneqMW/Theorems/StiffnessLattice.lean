-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoneqMW.Theorems.StiffnessAux

/-!
# Auxiliary results for the stiffness of lattice systems

The minimum-image displacement on the lattice, nearest-neighbour exchange, and drifts with a decaying Jacobian.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace NoneqMW

namespace StiffAux

open Model (lamMax)

/-! ## Displacements on the lattice -/

/-- On the lattice the minimum-image displacement is the representative of least absolute value. -/
theorem disp_val_sub {L : ℕ} [NeZero L] (x y : ZMod L) :
    disp L ((x.val : ℝ) - y.val) = ((x - y).valMinAbs : ℝ) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  set m := (x - y).valMinAbs with hm
  have h1 : (((x.val : ℤ) - (y.val : ℤ) - m : ℤ) : ZMod L) = 0 := by
    push_cast
    rw [hm, ZMod.coe_valMinAbs, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).1 h1
  have h2 : (x.val : ℝ) - y.val = m + L * n := by
    have : ((x.val : ℤ) - (y.val : ℤ) : ℤ) = m + L * n := by omega
    exact_mod_cast this
  have h3 := ZMod.valMinAbs_mem_Ioc (x - y)
  rw [← hm] at h3
  have h4 : -(L : ℝ) < m * 2 := by exact_mod_cast h3.1
  have h5 : (m : ℝ) * 2 ≤ L := by exact_mod_cast h3.2
  have h6 : ((m : ℝ) + L * n) / L = m / L + n := by field_simp
  have h7 : ⌈((m : ℝ) + L * n) / L - 1 / 2⌉ = n := by
    rw [Int.ceil_eq_iff, h6]
    have h8 : (m : ℝ) / L ≤ 1 / 2 := by rw [div_le_iff₀ hL]; linarith
    have h9 : -(1 / 2) < (m : ℝ) / L := by rw [lt_div_iff₀ hL]; linarith
    constructor <;> linarith
  rw [h2, disp, h7]; ring

section Lattice

variable {p d L M : ℕ} [NeZero L] {W : Type} [MeasurableSpace W] {X : Model p d (Site d L M) W}

theorem dvec_lattice (hL : X.IsLattice) (w : W) (i j : Site d L M) (c : Fin d) :
    X.dvec w i j c = ((i.1 c - j.1 c).valMinAbs : ℝ) := by
  rw [Model.dvec, hL.1, hL.2, hL.2, disp_val_sub]

theorem dvec_same_site (hL : X.IsLattice) (w : W) {i j : Site d L M} (h : j.1 = i.1) (c : Fin d) :
    X.dvec w i j c = 0 := by
  rw [dvec_lattice hL, h, sub_self, ZMod.valMinAbs_zero, Int.cast_zero]

/-! ## Nearest-neighbour exchange -/

/-- The unit steps of the lattice, in direction `b.1` and with the sign given by `b.2`. -/
def step (L : ℕ) (b : Fin d × Bool) : Fin d → ZMod L := if b.2 then Pi.single b.1 1 else -Pi.single b.1 1

/-- The neighbour of the site `i` in the direction `b`, in the same layer. -/
def nb (i : Site d L M) (b : Fin d × Bool) : Site d L M := (i.1 + step L b, i.2)

theorem valMinAbs_one_sq (hL2 : 2 ≤ L) : (((1 : ZMod L).valMinAbs : ℤ) : ℝ) ^ 2 = 1 := by
  have : (1 : ZMod L).valMinAbs = 1 := by
    have := ZMod.valMinAbs_natCast_of_le_half (n := L) (a := 1) (by omega)
    simpa using this
  rw [this]; norm_num

theorem valMinAbs_neg_one_sq (hL2 : 2 ≤ L) : (((-1 : ZMod L).valMinAbs : ℤ) : ℝ) ^ 2 = 1 := by
  rw [cast_valMinAbs_sq, ZMod.natAbs_valMinAbs_neg, ← cast_valMinAbs_sq, valMinAbs_one_sq hL2]

theorem nb_ne (hL2 : 2 ≤ L) (i : Site d L M) (b : Fin d × Bool) : (nb i b).1 ≠ i.1 := by
  have : Fact (1 < L) := ⟨hL2⟩
  intro h
  have h1 : step L b = 0 := by simpa [nb] using h
  have h2 := congrFun h1 b.1
  rcases b with ⟨c, _ | _⟩ <;> simp [step] at h2

theorem inner_dvec_nb (hL : X.IsLattice) (hL2 : 2 ≤ L) (w : W) (i : Site d L M) (b : Fin d × Bool) (u : Fin d → ℝ) :
    (∑ c, u c * X.dvec w i (nb i b) c) ^ 2 = u b.1 ^ 2 := by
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
  simp only [h, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_pow]
  have h3 : (((-step L b b.1).valMinAbs : ℤ) : ℝ) ^ 2 = 1 := by
    rcases b with ⟨c0, _ | _⟩
    · simpa [step] using valMinAbs_one_sq hL2
    · simpa [step] using valMinAbs_neg_one_sq hL2
  rw [h3, mul_one]

/-- The product of two Killing fields `e_α(s) · e_α(t)`. -/
def kap (a : Fin (p + 1)) (s t : E p) : ℝ := s 0 * t 0 + s a.succ * t a.succ

theorem abs_kap_le (a : Fin (p + 1)) {s t : E p} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) : |kap a s t| ≤ 1 := by
  have h : ∀ {x : E p}, ‖x‖ = 1 → x 0 ^ 2 + x a.succ ^ 2 ≤ 1 := by
    intro x hx
    have h1 := EuclideanSpace.real_norm_sq_eq x
    rw [hx, Fin.sum_univ_succ] at h1
    have h2 := Finset.single_le_sum (f := fun a : Fin (p + 1) => x a.succ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ a)
    simp only at h2
    linarith
  have h1 := h hs
  have h2 := h ht
  rw [kap, abs_le]
  constructor
  · nlinarith [sq_nonneg (s 0 + t 0), sq_nonneg (s a.succ + t a.succ)]
  · nlinarith [sq_nonneg (s 0 - t 0), sq_nonneg (s a.succ - t a.succ)]

/-- The projected exchange drift `e_{i,α} · (J ∑_{y ∼ x} P_{s_x} s_y)`. -/
def exDrift (J : ℝ) (a : Fin (p + 1)) (i : Site d L M) (s : Conf p (Site d L M)) : ℝ :=
  J * ∑ b, (s i 0 * s (nb i b) a.succ - s i a.succ * s (nb i b) 0)

theorem inner_kill_exchange (J : ℝ) (a : Fin (p + 1)) (i : Site d L M) (s : Conf p (Site d L M)) :
    ⟪kill a (s i), exchange J i s⟫ = exDrift J a i s := by
  have h0 : ⟪kill a (s i), s i⟫ = 0 := by rw [inner_kill]; ring
  have h1 : ∑ c, (s (i.1 + Pi.single c 1, i.2) + s (i.1 - Pi.single c 1, i.2)) = ∑ b, s (nb i b) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [nb, step, sub_eq_add_neg]
  rw [exchange, h1, inner_smul_right, proj, inner_sub_right, inner_smul_right, h0, mul_zero, sub_zero, inner_sum, exDrift]
  simp only [inner_kill]

theorem sphC_exDrift (J : ℝ) (a : Fin (p + 1)) (i : Site d L M) : SphC 1 (exDrift J a i) := by
  unfold exDrift
  exact (SphC.sum _ fun b _ => ((sphC_coord 1 i 0).mul (sphC_coord 1 (nb i b) a.succ)).sub
    ((sphC_coord 1 i a.succ).mul (sphC_coord 1 (nb i b) 0))).const_mul J

/-- The Killing derivative of the exchange drift in a spin on another site. -/
theorem Lk_exDrift (J : ℝ) (a : Fin (p + 1)) {i j : Site d L M} (hij : j.1 ≠ i.1) {s : Conf p (Site d L M)}
    (hs : OnSph s) : Lk j a (exDrift J a i) s = J * ∑ b, if nb i b = j then kap a (s i) (s j) else 0 := by
  have hne : i ≠ j := fun h => hij (by rw [h])
  refine Lk_unique (sphC_exDrift J a i) hs j a ?_
  have hi : ∀ u, rotAt j a u s i = s i := fun u => by simp [rotAt, hne]
  simp only [exDrift, hi]
  refine HasDerivAt.const_mul J (HasDerivAt.fun_sum fun b _ => ?_)
  have hc : ∀ c, HasDerivAt (fun u => rotAt j a u s (nb i b) c) (if nb i b = j then kill a (s j) c else 0) 0 := by
    intro c
    have h := hasDerivAt_rotAt_zero (sphC_coord 1 (nb i b) c) hs j a
    rwa [Lk_coord _ _ hs] at h
  refine (((hc a.succ).const_mul (s i 0)).sub ((hc 0).const_mul (s i a.succ))).congr_deriv ?_
  split_ifs
  · rw [kill_succ, kill_zero, kap]; ring
  · ring

/-- An on-site coupling drops out of the Jacobian between different sites. -/
theorem dF_exchange (hX : X.Admissible) {J : ℝ} {G : Site d L M → Conf p (Site d L M) → W → E p}
    (hG : X.IsExchange J G) (a : Fin (p + 1)) {i j : Site d L M} (hij : j.1 ≠ i.1) {s : Conf p (Site d L M)}
    (hs : OnSph s) (w : W) : X.dF a i j (s, w) = Lk j a (exDrift J a i) s := by
  have hne : i ≠ j := fun h => hij (by rw [h])
  have h1 : ∀ s', X.drift a i (s', w) = exDrift J a i s' + ⟪kill a (s' i), G i s' w⟫ := by
    intro s'
    rw [Model.drift, hG.1, inner_add_right, inner_kill_exchange]
  refine Lk_unique (Model.sphC_drift hX a i w) hs j a ?_
  have h2 := (hasDerivAt_rotAt_zero (sphC_exDrift J a i) hs j a).add_const ⟪kill a (s i), G i s w⟫
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  have hi : rotAt j a u s i = s i := by simp [rotAt, hne]
  have hGi : G i (rotAt j a u s) w = G i s w := by
    refine hG.2 i _ _ w fun b => ?_
    have : (i.1, b) ≠ j := fun h => hij (by rw [← h])
    simp [rotAt, this]
  change X.drift a i (rotAt j a u s, w) = _
  rw [h1, hi, hGi]

/-- The quadratic form of the exchange stiffness matrix at the spin `i`. -/
theorem sum_exchange (hX : X.Admissible) (hL : X.IsLattice) (hL2 : 2 ≤ L) {J : ℝ}
    {G : Site d L M → Conf p (Site d L M) → W → E p} (hG : X.IsExchange J G) (a : Fin (p + 1)) (i : Site d L M)
    {s : Conf p (Site d L M)} (hs : OnSph s) (w : W) (u : Fin d → ℝ) :
    ∑ j with j ≠ i, |X.dF a i j (s, w)| * (∑ c, u c * X.dvec w i j c) ^ 2 =
      ∑ b, |J| * |kap a (s i) (s (nb i b))| * u b.1 ^ 2 := by
  have hterm : ∀ j, |X.dF a i j (s, w)| * (∑ c, u c * X.dvec w i j c) ^ 2 =
      ∑ b, if nb i b = j then |J| * |kap a (s i) (s (nb i b))| * u b.1 ^ 2 else 0 := by
    intro j
    by_cases hj : j.1 = i.1
    · have h0 : ∀ b, nb i b ≠ j := fun b h => nb_ne hL2 i b (by rw [h, hj])
      simp [dvec_same_site hL w hj, h0]
    · rw [dF_exchange hX hG a hj hs, Lk_exDrift J a hj hs, abs_mul]
      have h1 : |∑ b, if nb i b = j then kap a (s i) (s j) else 0| =
          ∑ b, if nb i b = j then |kap a (s i) (s j)| else 0 := by
        rw [Finset.sum_ite, Finset.sum_ite]
        simp [abs_mul]
      rw [h1, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs with hb
      · subst hb
        rw [inner_dvec_nb hL hL2]
      · simp
  have hfull : ∑ j with j ≠ i, |X.dF a i j (s, w)| * (∑ c, u c * X.dvec w i j c) ^ 2 =
      ∑ j, |X.dF a i j (s, w)| * (∑ c, u c * X.dvec w i j c) ^ 2 := by
    refine Finset.sum_filter_of_ne fun j _ h hji => h ?_
    subst hji
    simp [dvec_self]
  rw [hfull]
  simp only [hterm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => by simp

theorem sum_dir_sq (u : Fin d → ℝ) : ∑ b : Fin d × Bool, u b.1 ^ 2 = 2 * sq u := by
  rw [Fintype.sum_prod_type, sq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by simp [two_mul]

/-- The stiffness matrix of the drift at the spin `i`. -/
def locMat (X : Model p d (Site d L M) W) (a : Fin (p + 1)) (i : Site d L M) (s : Conf p (Site d L M)) (w : W) :
    Matrix (Fin d) (Fin d) ℝ := Matrix.of fun c c' =>
  ∑ j with j ≠ i, |X.dF a i j (s, w)| * (X.dvec w i j c * X.dvec w i j c')

theorem qf_locMat (hX : X.Admissible) (hL : X.IsLattice) (hL2 : 2 ≤ L) {J : ℝ}
    {G : Site d L M → Conf p (Site d L M) → W → E p} (hG : X.IsExchange J G) (a : Fin (p + 1)) (i : Site d L M)
    {s : Conf p (Site d L M)} (hs : OnSph s) (w : W) (u : Fin d → ℝ) :
    ∑ c, ∑ c', u c * locMat X a i s w c c' * u c' = ∑ b, |J| * |kap a (s i) (s (nb i b))| * u b.1 ^ 2 := by
  rw [← sum_exchange hX hL hL2 hG a i hs w u]
  exact qf_rankOne _ (fun j => |X.dF a i j (s, w)|) (fun j => X.dvec w i j) u

theorem lamMax_locMat_le (hX : X.Admissible) (hL : X.IsLattice) (hL2 : 2 ≤ L) {J : ℝ}
    {G : Site d L M → Conf p (Site d L M) → W → E p} (hG : X.IsExchange J G) (a : Fin (p + 1)) (i : Site d L M)
    {s : Conf p (Site d L M)} (hs : OnSph s) (w : W) : lamMax (locMat X a i s w) ≤ 2 * |J| := by
  refine lamMax_le (by positivity) fun u hu => ?_
  rw [qf_locMat hX hL hL2 hG a i hs]
  calc _ ≤ ∑ b : Fin d × Bool, |J| * 1 * u b.1 ^ 2 := by
        refine Finset.sum_le_sum fun b _ => ?_
        have := abs_kap_le a (hs i) (hs (nb i b))
        gcongr
    _ = |J| * (2 * sq u) := by rw [← sum_dir_sq, Finset.mul_sum]; simp
    _ = 2 * |J| := by rw [hu]; ring

theorem onSph_e1 : OnSph fun _ : Site d L M => e1 p := fun _ => by simp [e1]

theorem le_lamMax_locMat (hX : X.Admissible) (hL : X.IsLattice) (hL2 : 2 ≤ L) (hd : 0 < d) {J : ℝ}
    {G : Site d L M → Conf p (Site d L M) → W → E p} (hG : X.IsExchange J G) (a : Fin (p + 1)) (i : Site d L M)
    (w : W) : 2 * |J| ≤ lamMax (locMat X a i (fun _ => e1 p) w) := by
  have hu : sq (Pi.single (⟨0, hd⟩ : Fin d) (1 : ℝ)) = 1 := by simp [sq, Pi.single_apply]
  refine le_trans (le_of_eq ?_) (qf_le_lamMax_of_unit _ hu)
  rw [qf_locMat hX hL hL2 hG a i onSph_e1]
  have h1 : kap a (e1 p) (e1 p) = 1 := by simp [kap, e1, Fin.succ_ne_zero a]
  simp only [h1, abs_one, mul_one]
  rw [← Finset.mul_sum, sum_dir_sq, hu]; ring

theorem base_ne_zero (hX : X.Admissible) : X.base ≠ 0 := by
  intro h
  have h1 := hX.total.measure_univ
  rw [Model.law, Model.ref, h, Measure.prod_zero, withDensity_zero_left] at h1
  simp at h1

/-- **The uniform stiffness of nearest-neighbour exchange is `|J|`.** -/
theorem CFsharp_exchange (hX : X.Admissible) (hL : X.IsLattice) (hL2 : 2 ≤ L) (hd : 0 < d) (hM : 0 < M) {J : ℝ}
    {G : Site d L M → Conf p (Site d L M) → W → E p} (hG : X.IsExchange J G) : X.CFsharp = ENNReal.ofReal |J| := by
  have hf : (fun w => ⨆ s : {s : Conf p (Site d L M) // OnSph s}, ⨆ i : Site d L M, ⨆ a : Fin (p + 1),
      ENNReal.ofReal (lamMax (locMat X a i s.1 w))) = fun _ => ENNReal.ofReal (2 * |J|) := by
    funext w
    refine le_antisymm ?_ ?_
    · exact iSup_le fun s => iSup_le fun i => iSup_le fun a =>
        ENNReal.ofReal_le_ofReal (lamMax_locMat_le hX hL hL2 hG a i s.2 w)
    · exact le_iSup_of_le ⟨fun _ => e1 p, onSph_e1⟩ (le_iSup_of_le ((0 : Fin d → ZMod L), (⟨0, hM⟩ : Fin M))
        (le_iSup_of_le 0 (ENNReal.ofReal_le_ofReal (le_lamMax_locMat hX hL hL2 hd hG 0 _ w))))
  have h1 : X.CFsharp = 1 / 2 * essSup (fun w => ⨆ s : {s : Conf p (Site d L M) // OnSph s}, ⨆ i : Site d L M,
      ⨆ a : Fin (p + 1), ENNReal.ofReal (lamMax (locMat X a i s.1 w))) X.base := rfl
  rw [h1, hf, essSup_const _ (base_ne_zero hX), ENNReal.ofReal_mul two_pos.le, ← mul_assoc, ENNReal.ofReal_ofNat,
    ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

theorem K_exchange (hX : X.Admissible) (hL : X.IsLattice) {J : ℝ}
    {G : Site d L M → Conf p (Site d L M) → W → E p} (hG : X.IsExchange J G) (a : Fin (p + 1)) (k : Fin d → ℝ) :
    X.K a k = ({ X with F := fun i s _ => exchange J i s } : Model p d (Site d L M) W).K a k := by
  set Y : Model p d (Site d L M) W := { X with F := fun i s _ => exchange J i s } with hY
  have hYdF : ∀ i j q, Y.dF a i j q = Lk j a (exDrift J a i) q.1 := by
    intro i j q
    have : (fun s => Y.drift a i (s, q.2)) = exDrift J a i := funext fun s => inner_kill_exchange J a i s
    rw [Model.dF, this]
  unfold Model.K
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine integral_congr_ae (μ := X.law) ?_
  filter_upwards [Model.ae_onSph_law hX] with q hq
  change (1 - Real.cos (∑ c, k c * X.dvec q.2 i j c)) * X.dF a i j q =
    (1 - Real.cos (∑ c, k c * X.dvec q.2 i j c)) * Y.dF a i j q
  by_cases hj : j.1 = i.1
  · simp [dvec_same_site hL q.2 hj]
  · rw [hYdF, ← dF_exchange hX hG a hj hq q.2]

end Lattice

/-! ## Drifts with a decaying Jacobian -/

section Decay

variable {p d L : ℕ} [NeZero L] {W : Type} [MeasurableSpace W] {X : Model p d (Site d L 1) W}

/-- The summand of the lattice sum with power-law weight. -/
def decayTerm (k : Fin d → ℝ) (ν : ℝ) (r : Fin d → ZMod L) : ℝ :=
  (1 - Real.cos (∑ c, k c * ((r c).valMinAbs : ℝ))) * √(∑ c, ((r c).valMinAbs : ℝ) ^ 2) ^ (-ν)

/-- `K_α(k) ≤ c₀ ∑_{r ≠ 0} (1 - cos(k · r)) |r|^{-ν}` if the Jacobian decays like `c₀ |r|^{-ν}`. -/
theorem K_le_of_decay (hX : X.Admissible) (hL : X.IsLattice) {ν c0 : ℝ} (a : Fin (p + 1))
    (hdec : ∀ i j q, OnSph q.1 → i ≠ j → |X.dF a i j q| ≤ c0 * √(sq (X.dvec q.2 i j)) ^ (-ν)) (k : Fin d → ℝ) :
    X.K a k ≤ c0 * ∑ r : Fin d → ZMod L with r ≠ 0, decayTerm k ν r := by
  have := hX.total
  set S := ∑ r : Fin d → ZMod L with r ≠ 0, decayTerm k ν r with hS
  have hij : ∀ i j : Site d L 1, X.ex (fun q => (1 - Real.cos (∑ c, k c * X.dvec q.2 i j c)) * X.dF a i j q) ≤
      if i.1 - j.1 ≠ 0 then c0 * decayTerm k ν (i.1 - j.1) else 0 := by
    intro i j
    by_cases h : i.1 - j.1 = 0
    · have h' : j.1 = i.1 := (sub_eq_zero.1 h).symm
      simp [dvec_same_site hL _ h', h, Model.ex]
    · rw [ite_eq_left h]
      have hne : i ≠ j := fun h' => h (by rw [h', sub_self])
      refine (le_abs_self _).trans ?_
      have hb := norm_integral_le_of_norm_le_const (μ := X.law) (C := c0 * decayTerm k ν (i.1 - j.1))
        (f := fun q => (1 - Real.cos (∑ c, k c * X.dvec q.2 i j c)) * X.dF a i j q) (by
          filter_upwards [Model.ae_onSph_law hX] with q hq
          have h1 := hdec i j q hq hne
          have h2 := Real.cos_le_one (∑ c, k c * X.dvec q.2 i j c)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith)]
          refine (mul_le_mul_of_nonneg_left h1 (by linarith)).trans (le_of_eq ?_)
          simp only [decayTerm, dvec_lattice hL, sq, Pi.sub_apply]
          ring)
      simpa [Model.ex] using hb
  have hi : ∀ i : Site d L 1, ∑ j, X.ex (fun q => (1 - Real.cos (∑ c, k c * X.dvec q.2 i j c)) * X.dF a i j q) ≤
      c0 * S := by
    intro i
    refine (Finset.sum_le_sum fun j _ => hij i j).trans (le_of_eq ?_)
    rw [Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    refine ((Equiv.subLeft i.1).sum_comp fun r => if r ≠ 0 then c0 * decayTerm k ν r else 0).trans ?_
    rw [hS, Finset.mul_sum, Finset.sum_filter]
  have hN : 0 < X.N := by
    have : Nonempty (Site d L 1) := ⟨(0, 0)⟩
    unfold Model.N
    exact_mod_cast Fintype.card_pos
  calc X.K a k ≤ 1 / X.N * ∑ _i : Site d L 1, c0 * S :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hi i) one_div_N_nonneg
    _ = c0 * S := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        change 1 / X.N * X.N * (c0 * S) = c0 * S
        rw [one_div, inv_mul_cancel₀ hN.ne', one_mul]

end Decay

end StiffAux

end NoneqMW
