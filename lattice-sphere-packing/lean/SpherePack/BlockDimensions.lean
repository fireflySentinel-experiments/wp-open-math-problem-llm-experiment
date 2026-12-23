module

public import SpherePack.PrefixBounds

@[expose] public section

open Finset Real Filter

noncomputable section
namespace SpherePack.X.PX

open EntXAux

variable {P : PX}

theorem empty_weight (P : PX) (b : ℕ) (hb : b ≤ P.c.n) :
    P.prefixWeight b hb ∅ = P.U * ∏ j : Fin b, P.Aj (Fin.castLE hb j) := by
  simp only [prefixWeight, wI, map_empty, u, card_empty, Nat.zero_le, ↓reduceIte]
  rfl

theorem weight_pos (hR : P.RecHyp) (hS : Sz P) (b : ℕ) (hb : b ≤ P.c.n) (I : Finset (Fin b)) :
    0 < P.prefixWeight b hb I := by
  have hB := blkhyp hR hS (P.c.pre b hb) (Fin.castLEEmb hb) (fun _ => rfl) (fun _ => rfl)
    0 le_rfl (by simpa using (show 0 ≤ P.L ^ 4 by positivity)) (by norm_num)
  exact wI_pos hB I

theorem singleton_ratio (hR : P.RecHyp) (hS : Sz P) :
    P.c.n * Real.exp P.E * P.Q⁻¹ ≤ 1 / P.L := by
  have hL := L_pos hR
  have hK := K_big hR
  have h1 : 2 * P.L ≤ P.D - P.E := by
    unfold D
    nlinarith [hR.EK]
  have h2 : (P.c.n : ℝ) * P.L ≤ Real.exp (P.D - P.E) := by
    refine le_trans ?_ (hS.nKL.trans (Real.exp_le_exp.mpr h1))
    have hn : 0 ≤ (P.c.n : ℝ) := by positivity
    gcongr
    nlinarith
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h2
  rw [Q, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hL, one_mul]
  linarith

theorem dimension_ratio (hR : P.RecHyp) (hS : Sz P) (b : ℕ) (hb : b ≤ P.c.n) :
    1 ≤ (P.Cb b hb : ℝ) / P.prefixWeight b hb ∅ ∧
    (P.Cb b hb : ℝ) / P.prefixWeight b hb ∅ ≤ 1 + 2 / P.L := by
  have hL := L_pos hR
  have hK := K_pos hR
  have hQ1 : 1 ≤ P.Q := Real.one_le_exp (mul_pos hK hL).le
  have hw := weight_pos hR hS b hb
  have hw0 := hw ∅
  rw [P.cb_eq_weights]
  constructor
  · rw [one_le_div hw0]
    exact Finset.single_le_sum (f := P.prefixWeight b hb) (fun I _ => (hw I).le)
      (mem_powerset.mpr (empty_subset _))
  rw [div_le_iff₀ hw0]
  have hpt : ∀ I ∈ (univ : Finset (Fin b)).powerset, P.prefixWeight b hb I ≤
      (if I = ∅ then P.prefixWeight b hb I else 0) +
      (if I.card = 1 then P.prefixWeight b hb I else 0) +
      (if 2 ≤ I.card then (I.card : ℝ) * P.prefixWeight b hb I else 0) := by
    intro I _
    by_cases h0 : I = ∅
    · subst I; simp
    have hI := mt card_eq_zero.mp h0
    by_cases h1 : I.card = 1
    · simp [h0, h1]
    have h2 : 2 ≤ I.card := by omega
    simp only [h0, h1, h2, ↓reduceIte, zero_add]
    exact le_mul_of_one_le_left (hw I).le (by exact_mod_cast (by omega : 1 ≤ I.card))
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' _ _ (P.prefixWeight b hb),
    ite_eq_left (mem_powerset.mpr (empty_subset _))]
  obtain ⟨ht1, ht2⟩ := prefix_tails hR hS b hb
  have h1 := ht1.trans (mul_le_mul_of_nonneg_right (singleton_ratio hR hS) hw0.le)
  have h2 := ht2.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity : 0 ≤ 1 / P.L) (inv_le_one_of_one_le₀ hQ1)) hw0.le)
  refine (add_le_add (add_le_add le_rfl h1) h2).trans (le_of_eq ?_)
  ring

theorem full_rounding (hR : P.RecHyp) (hS : Sz P) :
    let X := PrimesXAux.xI P univ
    0 < (⌊X⌋₊ : ℝ) ∧ 1 ≤ X / ⌊X⌋₊ ∧ X / ⌊X⌋₊ ≤ 1 + 2 / P.L := by
  let X := PrimesXAux.xI P univ
  have hL := L_pos hR
  have hK := K_big hR
  have hcard : 2 ≤ (univ : Finset (Fin P.c.n)).card := by simpa using n_ge_two hR
  have hX : P.L ≤ X := by
    refine le_trans ?_ (xI_lower hR hS univ hcard)
    rw [Q, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    refine le_trans (show P.L ≤ Real.exp P.L by linarith [Real.add_one_le_exp P.L])
      (Real.exp_le_exp.mpr ?_)
    have h2 : (2 : ℝ) ≤ (univ : Finset (Fin P.c.n)).card := by exact_mod_cast hcard
    have hD : 2 * P.L ≤ P.D := by unfold D; nlinarith
    nlinarith
  have hX0 : 0 < X := hL.trans_le hX
  have hxf := Nat.lt_floor_add_one X
  have hfl : P.L / 2 ≤ (⌊X⌋₊ : ℝ) := by linarith [hR.L_big]
  have hf : 0 < (⌊X⌋₊ : ℝ) := by linarith
  refine ⟨hf, (one_le_div hf).mpr (Nat.floor_le hX0.le), (div_le_iff₀ hf).mpr ?_⟩
  have h1 : 1 ≤ (2 / P.L) * (⌊X⌋₊ : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    linarith
  change X ≤ (1 + 2 / P.L) * (⌊X⌋₊ : ℝ)
  linarith

theorem full_dimension_log (hR : P.RecHyp) (hS : Sz P) :
    |Real.log ((P.Cb P.c.n le_rfl : ℝ) / P.u univ) - P.F P.c.n * P.L| ≤ 4 / P.L := by
  let X := PrimesXAux.xI P univ
  let W : ℝ := P.Cb P.c.n le_rfl
  let Z := P.prefixWeight P.c.n le_rfl ∅
  let A := ∏ j, P.Aj j
  have hA : 0 < A := prod_pos fun j _ => (Real.exp_pos _).trans_le (hS.Aj_ge j)
  have hU : 0 < (P.U : ℝ) := by exact_mod_cast hS.U1
  have hz : 0 < Z := weight_pos hR hS _ _ _
  have hz' : Z = P.U * A := P.empty_weight P.c.n le_rfl
  have hx : X = Real.exp (-P.F P.c.n * P.L) * A := by
    simp only [X, PrimesXAux.xI, card_univ, Fintype.card_fin, A]
  have hx0 : 0 < X := by rw [hx]; positivity
  have hu : (P.u univ : ℝ) = P.U * (⌊X⌋₊ : ℝ) := by
    rw [PrimesXAux.u_big _ (by simpa using n_ge_two hR), Nat.cast_mul]
  obtain ⟨hf, h1, h2⟩ := full_rounding hR hS
  change 0 < (⌊X⌋₊ : ℝ) at hf
  change 1 ≤ X / ⌊X⌋₊ at h1
  change X / ⌊X⌋₊ ≤ 1 + 2 / P.L at h2
  obtain ⟨h3, h4⟩ := dimension_ratio hR hS P.c.n le_rfl
  change 1 ≤ W / Z at h3
  change W / Z ≤ 1 + 2 / P.L at h4
  have hw : 0 < W := hz.trans_le ((one_le_div hz).mp h3)
  have hr : Real.log (W / P.u univ) - P.F P.c.n * P.L =
      Real.log (W / Z) + Real.log (X / ⌊X⌋₊) := by
    rw [hu, Real.log_div hw.ne' (mul_pos hU hf).ne', Real.log_mul hU.ne' hf.ne',
      Real.log_div hw.ne' hz.ne', Real.log_div hx0.ne' hf.ne', hz', Real.log_mul hU.ne' hA.ne',
      hx, Real.log_mul (Real.exp_pos _).ne' hA.ne', Real.log_exp]
    ring
  change |Real.log (W / P.u univ) - P.F P.c.n * P.L| ≤ 4 / P.L
  rw [hr, abs_of_nonneg (add_nonneg (Real.log_nonneg h3) (Real.log_nonneg h1))]
  rw [show 4 / P.L = 2 / P.L + 2 / P.L by ring]
  exact add_le_add
    ((Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h3)).trans (by linarith))
    ((Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h1)).trans (by linarith))

end SpherePack.X.PX
