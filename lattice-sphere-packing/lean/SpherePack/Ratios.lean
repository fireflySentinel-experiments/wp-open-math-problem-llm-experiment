module

public import SpherePack.PrimesXAuxFacts
public import SpherePack.EntXHyp2

@[expose] public section

open Finset Real Filter

noncomputable section
namespace SpherePack.X.PX

open EntXAux

variable {P : PX}

def prefixWeight (P : PX) (b : ℕ) (hb : b ≤ P.c.n) (I : Finset (Fin b)) : ℝ :=
  wI (P.c.pre b hb) (fun J => (P.u (J.map (Fin.castLEEmb hb)) : ℝ)) I

lemma prefix_tails (hR : P.RecHyp) (hS : Sz P) (b : ℕ) (hb : b ≤ P.c.n) :
    (∑ I ∈ (univ : Finset (Fin b)).powerset, if I.card = 1 then P.prefixWeight b hb I else 0) ≤
      P.c.n * Real.exp P.E * P.Q⁻¹ * P.prefixWeight b hb ∅ ∧
    (∑ I ∈ (univ : Finset (Fin b)).powerset,
      if 2 ≤ I.card then (I.card : ℝ) * P.prefixWeight b hb I else 0) ≤
      (1 / P.L) * P.Q⁻¹ * P.prefixWeight b hb ∅ := by
  have hB := blkhyp hR hS (P.c.pre b hb) (Fin.castLEEmb hb) (fun _ => rfl) (fun _ => rfl)
    0 le_rfl (by simpa using (show 0 ≤ P.L ^ 4 by positivity)) (by norm_num)
  have hw : 0 ≤ P.prefixWeight b hb ∅ := (wI_pos hB ∅).le
  have hbn : (b : ℝ) ≤ P.c.n := by exact_mod_cast hb
  have hQ : 0 < P.Q := Real.exp_pos _
  constructor
  · refine (sum_card1 hB).trans ?_
    change b * P.prefixWeight b hb ∅ / Real.exp (P.D - P.E) ≤ _
    rw [Real.exp_sub, div_div_eq_mul_div, div_eq_mul_inv, ← show P.Q = Real.exp P.D from rfl]
    calc
      _ = b * Real.exp P.E * P.Q⁻¹ * P.prefixWeight b hb ∅ := by ring
      _ ≤ _ := by gcongr
  · refine (sum_card2 hB).trans ?_
    change 3 * (b : ℝ) ^ 2 * Real.exp (-(P.F 2 - P.K) * P.L) * P.prefixWeight b hb ∅ /
      Real.exp (P.D - P.E) ≤ _
    have hρ : Real.exp (-(P.F 2 - P.K) * P.L) / Real.exp (P.D - P.E) ≤
        Real.exp (-(4 * P.L)) * P.Q⁻¹ := by
      refine (div_le_div_of_nonneg_right (rho2_le_beta hR) (Real.exp_pos _).le).trans ?_
      rw [beta2_eq hR, ← Real.exp_sub, PX.Q, ← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]
      linarith [hR.E0]
    have hL := hR.L_pos
    have hsmall : 3 * ((P.c.n : ℝ) ^ 2 * Real.exp (-(4 * P.L))) ≤ 1 / P.L := by
      refine (mul_le_mul_of_nonneg_left (n2q hR hS) (by norm_num : (0 : ℝ) ≤ 3)).trans ?_
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hL]
      linarith [le_self_pow₀ (show 1 ≤ P.L by linarith [hR.L_big]) (by norm_num : (4 : ℕ) ≠ 0)]
    calc
      _ = 3 * (b : ℝ) ^ 2 * (Real.exp (-(P.F 2 - P.K) * P.L) / Real.exp (P.D - P.E)) *
          P.prefixWeight b hb ∅ := by ring
      _ ≤ 3 * (P.c.n : ℝ) ^ 2 * (Real.exp (-(4 * P.L)) * P.Q⁻¹) * P.prefixWeight b hb ∅ := by
        gcongr
      _ = 3 * ((P.c.n : ℝ) ^ 2 * Real.exp (-(4 * P.L))) * P.Q⁻¹ * P.prefixWeight b hb ∅ := by ring
      _ ≤ _ := by gcongr

lemma xI_lower (hR : P.RecHyp) (hS : Sz P) (I : Finset (Fin P.c.n)) (h2 : 2 ≤ I.card) :
    P.Q ^ (((I.card : ℝ) - 1) / 2) ≤ PrimesXAux.xI P I := by
  have hn : I.card ≤ P.c.n := by simpa using card_le_univ I
  have hF := mul_le_mul_of_nonneg_right (PrimesXAux.rF_le hR I.card (by omega) hn) hR.L_pos.le
  have hprod : Real.exp (P.D - P.E) ^ I.card ≤ ∏ j ∈ I, P.Aj j := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) (fun j _ => Aj_ge hS j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hprod (Real.exp_pos (-P.F I.card * P.L)).le)
  rw [PX.Q, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_nat_mul,
    ← Real.exp_add, Real.exp_le_exp, PX.D]
  have hc : (2 : ℝ) ≤ I.card := by exact_mod_cast h2
  have hD := mul_pos (K_pos hR) hR.L_pos
  linarith [mul_le_mul_of_nonneg_left hR.EK (Nat.cast_nonneg I.card),
    mul_le_mul_of_nonneg_right hc hD.le]

private lemma rounded_predecessor (hR : P.RecHyp) (hS : Sz P) (J : Finset (Fin P.c.n))
    (hJ : 1 ≤ J.card) :
    (P.u J : ℝ) * Real.exp (-P.E) ≤ P.U * PrimesXAux.xI P J ∧
      (P.U : ℝ) * PrimesXAux.xI P J ≤ 2 * P.u J := by
  rcases hJ.eq_or_lt with h | h
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h.symm
    rw [u_small (Pm := P) _ (by simp), PrimesXAux.xI, card_singleton, F_one,
      prod_singleton, neg_mul, ← show P.D = P.K * P.L from rfl]
    constructor
    · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg P.U)
      calc
        Real.exp (-P.E) = Real.exp (-P.D) * Real.exp (P.D - P.E) := by
          rw [← Real.exp_add]; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_left (hS.Aj_ge i) (Real.exp_pos _).le
    · calc
        _ ≤ P.U * (Real.exp (-P.D) * P.Q) := by gcongr; exact Aj_le hR i
        _ = (P.U : ℝ) := by rw [Q, ← Real.exp_add]; simp
        _ ≤ _ := by linarith [Nat.cast_nonneg (α := ℝ) P.U]
  · obtain ⟨hlo, hhi⟩ := u_big hR hS J h
    refine ⟨le_trans (mul_le_of_le_one_right (Nat.cast_nonneg _) ?_) hhi, ?_⟩
    · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hR.E0)
    · change (P.U : ℝ) * yI P J ≤ 2 * P.u J
      linarith

private lemma growth (hR : P.RecHyp) (hS : Sz P) (l : ℕ) (h2 : 2 ≤ l) (hn : l ≤ P.c.n)
    (j : Fin P.c.n) :
    2 * P.Q ^ ((1 : ℝ) / 2) ≤
      Real.exp (-P.E) * (Real.exp (-(P.aL l * P.L)) * P.Aj j) := by
  have hD : 100 ≤ P.D := by
    rw [D]
    nlinarith [hR.K_ge, hR.L_big]
  have hE : 1000 * P.E ≤ P.D := hR.EK
  have ha : P.aL l * P.L ≤ 0.34 * P.D := by
    rw [D, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hR.aL_bounds l h2 hn).2 hR.L_pos.le
  calc
    _ ≤ Real.exp 1 * P.Q ^ ((1 : ℝ) / 2) := by
      have hQ : 0 < P.Q := Real.exp_pos _
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (by positivity)
    _ ≤ Real.exp (-P.E) * (Real.exp (-(P.aL l * P.L)) * Real.exp (P.D - P.E)) := by
      rw [Q, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add,
        ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith
    _ ≤ _ := by gcongr; exact hS.Aj_ge j

lemma rounded_ratio (hR : P.RecHyp) (hS : Sz P) (I : Finset (Fin P.c.n)) (j : Fin P.c.n)
    (hj : j ∈ I) (h2 : 2 ≤ I.card) :
    P.Q ^ ((1 : ℝ) / 2) ≤ (P.u I : ℝ) / P.u (I.erase j) ∧
      (P.u I : ℝ) / P.u (I.erase j) ≤ 2 * P.Aj j * Real.exp (-(P.aL I.card * P.L)) := by
  have hn : I.card ≤ P.c.n := by simpa using card_le_univ I
  have hu := u_pos hR hS (I.erase j)
  obtain ⟨hlo, hhi⟩ := rounded_predecessor hR hS (I.erase j) (by rw [card_erase_of_mem hj]; omega)
  let g := Real.exp (-(P.aL I.card * P.L)) * P.Aj j
  have hg : 0 < g := mul_pos (Real.exp_pos _) (Aj_pos' hS j)
  have he : (P.U : ℝ) * PrimesXAux.xI P I = (P.U : ℝ) * PrimesXAux.xI P (I.erase j) * g := by
    rw [PrimesXAux.xI_erase I j hj, ← mul_assoc]
    rfl
  have hfloor : (P.U : ℝ) * PrimesXAux.xI P I / 2 ≤ P.u I ∧
      (P.u I : ℝ) ≤ P.U * PrimesXAux.xI P I := u_big hR hS I h2
  rw [he] at hfloor
  rw [le_div_iff₀ hu, div_le_iff₀ hu]
  constructor
  · have hg' : 2 * P.Q ^ ((1 : ℝ) / 2) ≤ Real.exp (-P.E) * g := growth hR hS I.card h2 hn j
    calc
      _ = (P.u (I.erase j) : ℝ) * (2 * P.Q ^ ((1 : ℝ) / 2)) / 2 := by ring
      _ ≤ (P.u (I.erase j) : ℝ) * (Real.exp (-P.E) * g) / 2 := by gcongr
      _ = (P.u (I.erase j) : ℝ) * Real.exp (-P.E) * g / 2 := by ring
      _ ≤ P.U * PrimesXAux.xI P (I.erase j) * g / 2 := by gcongr
      _ ≤ _ := hfloor.1
  · calc
      _ ≤ P.U * PrimesXAux.xI P (I.erase j) * g := hfloor.2
      _ ≤ 2 * P.u (I.erase j) * g := by gcongr
      _ = _ := by unfold g; ring

private lemma exp_step (hR : P.RecHyp) (l : ℕ) (h2 : 2 ≤ l) (hn : l ≤ P.c.n) (j : Fin P.c.n) :
    2 * Real.exp (-(P.aL l * P.L - P.s l j * P.Lj j)) ≤ P.beta l *
      (if l ≤ P.bstar then 1 / P.K else √(Real.log P.K / P.K)) := by
  have hK := K_pos hR
  split_ifs with hb
  · have hβ := beta_pos_front (Pm := P) l hb
    calc
      _ ≤ 2 * Real.exp (-Real.log (2 * P.K / P.beta l)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hR.front_ratio l h2 hb j)))
          (by norm_num)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]; field_simp
  · have hb' : P.bstar < l := Nat.lt_of_not_ge hb
    have hβ : 0 < P.beta l := by
      have := hR.eps0
      have := hR.bstar_ge'.1
      have := hR.n_pos
      have := hR.L_pos
      exact lt_of_lt_of_le (by positivity) (hR.beta_back_bounds l hb' (by omega)).1
    have hlam : Real.exp (-(P.lam * P.L)) = √(Real.log P.K / P.K) := by
      have hL := hR.L_pos
      have hlK := Real.log_pos (show 1 < P.K by linarith [hR.K_ge])
      have he : P.lam * P.L = Real.log (P.K / Real.log P.K) / 2 := by unfold lam; field_simp
      rw [he, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity),
        Real.log_div hK.ne' hlK.ne', Real.log_div hlK.ne' hK.ne']
      congr 1; ring
    calc
      _ ≤ 2 * Real.exp (-(P.lam * P.L + Real.log (4 / P.beta l))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hR.back_ratio l hb' hn j)))
          (by norm_num)
      _ = P.beta l * √(Real.log P.K / P.K) / 2 := by
        rw [neg_add, Real.exp_add, hlam, Real.exp_neg, Real.exp_log (by positivity), inv_div]
        ring
      _ ≤ _ := half_le_self (by positivity)

lemma ratio_step (hR : P.RecHyp) (l : ℕ) (h2 : 2 ≤ l) (hn : l ≤ P.c.n) (j : Fin P.c.n) :
    2 * P.Aj j * Real.exp (-(P.aL l * P.L)) ≤
      P.beta l * (P.c.p j : ℝ) ^ (P.c.k j - P.s l j) *
        (if l ≤ P.bstar then 1 / P.K else √(Real.log P.K / P.K)) := by
  have hp : (0 : ℝ) < P.c.p j := by exact_mod_cast (P.c.prime j).pos
  have hs : P.s l j ≤ P.c.k j := by have := (hR.room l h2 hn j).2.1; omega
  have hA : P.Aj j ≤ (P.c.p j : ℝ) ^ (P.c.k j - P.s l j) * (P.c.p j : ℝ) ^ P.s l j := by
    rw [← pow_add, Nat.sub_add_cancel hs]
    unfold Aj
    linarith
  have he : Real.exp (-(P.aL l * P.L - P.s l j * P.Lj j)) =
      (P.c.p j : ℝ) ^ P.s l j * Real.exp (-(P.aL l * P.L)) := by
    rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul, Lj, Real.exp_log hp]
  calc
    _ ≤ 2 * ((P.c.p j : ℝ) ^ (P.c.k j - P.s l j) * (P.c.p j : ℝ) ^ P.s l j) *
          Real.exp (-(P.aL l * P.L)) := by gcongr
    _ = (P.c.p j : ℝ) ^ (P.c.k j - P.s l j) *
          (2 * Real.exp (-(P.aL l * P.L - P.s l j * P.Lj j))) := by rw [he]; ring
    _ ≤ (P.c.p j : ℝ) ^ (P.c.k j - P.s l j) *
          (P.beta l * (if l ≤ P.bstar then 1 / P.K else √(Real.log P.K / P.K))) :=
        mul_le_mul_of_nonneg_left (exp_step hR l h2 hn j) (by positivity)
    _ = _ := by ring

end SpherePack.X.PX
