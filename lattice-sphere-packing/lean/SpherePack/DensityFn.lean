module

public import SpherePack.PrimesX6
public import SpherePack.PrimesX

@[expose] public section

open Module Real Filter
noncomputable section
namespace SpherePack.X
namespace PrimesX6Aux.PXc

variable {P : PX}

lemma initial_psi_lower (h : P.RecHyp) :
    π * P.K ^ 2 / 16 ≤ P.bstar * Psi P.lam (P.xiL P.bstar) := by
  have hb := h.two_le_bstar
  have hb' : (0 : ℝ) < P.bstar := by exact_mod_cast (show 0 < P.bstar by omega)
  have hK : 0 < P.K := by linarith [h.K_ge]
  have hL := h.L_pos
  have hP := PX.Pl_pos P.bstar
  let z := P.K * Pl P.bstar / P.bstar
  have hz : 0 ≤ z := by unfold z; positivity
  have ht : z + 16 ≤ P.xiL P.bstar := by
    have hF := PX.RecHyp.Fbar_front_eq (Pm := P) P.bstar hb le_rfl
    have h0 : z ≤ P.Kp * Pl P.bstar / P.bstar := by
      unfold z
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h.Kp_ge hP.le) hb'.le
    unfold PX.Fbar at hF
    unfold PX.xiL
    linarith [show (0 : ℝ) ≤ 10 / P.L by positivity]
  have hsq : (z / 2) ^ 2 ≤ Psi P.lam (P.xiL P.bstar) := by
    obtain ⟨h1, h2⟩ := ceil_half_spec (show 0 < P.xiL P.bstar by linarith)
    unfold Psi psiL
    rw [sq]
    exact mul_le_mul (by linarith [h.lam1]) (by linarith [h.lam1]) (by positivity)
      (by linarith [h.lam1])
  calc
    _ = P.K ^ 2 * (π * P.bstar / 4) / (4 * P.bstar) := by field_simp; norm_num
    _ ≤ P.K ^ 2 * Pl P.bstar ^ 2 / (4 * P.bstar) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (PX.Pl_sq P.bstar (by omega)).1 (sq_nonneg _)) (by positivity)
    _ = P.bstar * (z / 2) ^ 2 := by unfold z; field_simp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq hb'.le

lemma layer_psi_lower (h : P.RecHyp) (m : ℕ) (hm : P.bstar ≤ m) (hmn : m ≤ P.c.n) :
    π * P.K ^ 2 / 16 ≤ m * Psi P.lam (P.xiL m) := by
  induction m, hm using Nat.le_induction with
  | base => exact initial_psi_lower h
  | succ m hm ih =>
    have hlt : P.bstar < m + 1 := by omega
    have hrec := rec_back h (m + 1) hlt
    have hs := sS_eq (Pm := P) (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hrec hs
    have hpos := (backHyp h).hpos (m + 1) hlt.le hmn
    have hs2 : (2 : ℝ) ≤ sS P (m + 1) := by exact_mod_cast (backHyp h).hs2 _ hlt hmn
    have h0 := mul_nonneg (show 0 ≤ (sS P (m + 1) : ℝ) - 1 - P.lam by
        linarith [h.lam1]) (eps_nonneg h _ hlt hmn)
    have hid : ((m + 1 : ℕ) : ℝ) * psiL P.lam (sS P (m + 1)) (P.xiL (m + 1)) =
        (m : ℝ) * Psi P.lam (P.xiL m) +
          ((sS P (m + 1) : ℝ) - 1 - P.lam) * epsL P (m + 1) := by
      unfold Psi
      rw [← hs]
      unfold psiL
      push_cast at hrec ⊢
      linear_combination ((sS P (m + 1) : ℝ) - 1 - P.lam) * hrec
    refine (ih (by omega)).trans ?_
    exact (le_add_of_nonneg_right h0).trans (hid.symm.le.trans
      (mul_le_mul_of_nonneg_left (psiL_le_Psi _ hpos _) (Nat.cast_nonneg _)))

lemma final_psi_lower (h : P.RecHyp) (hK : P.K ^ 2 ≤ 16 * P.c.n) :
    π * P.K ^ 2 / 16 ≤ (P.c.n : ℝ) * ((2 - P.lam) * (P.xiL P.c.n - 3 - P.lam)) := by
  have hl := layer_psi_lower h P.c.n h.bn.le le_rfl
  have hn := h.n_pos
  have hx := xi_gt3 h _ h.n1 le_rfl
  have h4 : 4 < P.xiL P.c.n := by
    by_contra! hx4
    have hs : ⌈P.xiL P.c.n / 2⌉₊ = 2 := by
      apply le_antisymm (Nat.ceil_le.mpr (by push_cast; linarith))
      have hu := Nat.le_ceil (P.xiL P.c.n / 2)
      by_contra! hlt
      have hu1 : (⌈P.xiL P.c.n / 2⌉₊ : ℝ) ≤ 1 := by exact_mod_cast (show ⌈P.xiL P.c.n / 2⌉₊ ≤ 1 by omega)
      linarith
    have hu : Psi P.lam (P.xiL P.c.n) ≤ 2 := by
      unfold Psi psiL
      rw [hs]
      push_cast
      have ha := h.lam0
      have hb := h.lam1
      exact (mul_le_mul (show (2 : ℝ) - 1 - P.lam ≤ 1 by linarith)
        (show P.xiL P.c.n - 2 - P.lam ≤ 2 by linarith)
        (by linarith) (by norm_num)).trans_eq (one_mul _)
    have h1 := mul_le_mul_of_nonneg_left hu hn.le
    have h2 := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg P.K)
    linarith [h.nK1]
  rcases le_or_gt (P.xiL P.c.n) 6 with hx6 | hx6
  · have hs : ⌈P.xiL P.c.n / 2⌉₊ = 3 := by
      apply le_antisymm (Nat.ceil_le.mpr (by push_cast; linarith))
      have hu := Nat.le_ceil (P.xiL P.c.n / 2)
      by_contra! hlt
      have hu2 : (⌈P.xiL P.c.n / 2⌉₊ : ℝ) ≤ 2 := by exact_mod_cast (show ⌈P.xiL P.c.n / 2⌉₊ ≤ 2 by omega)
      linarith
    unfold Psi psiL at hl
    rw [hs] at hl
    push_cast at hl
    convert hl using 1
    ring
  · have hπ := mul_le_mul_of_nonneg_right Real.pi_le_four (sq_nonneg P.K)
    have ha := h.lam1
    have hmul := mul_le_mul (show (1.7 : ℝ) ≤ 2 - P.lam by linarith)
      (show 2.7 ≤ P.xiL P.c.n - 3 - P.lam by linarith) (by norm_num) (by linarith)
    linarith [mul_le_mul_of_nonneg_left hmul hn.le]

lemma PFacts.K_sq_le {eps₀ CXmax : ℝ} (hp : PFacts P eps₀ CXmax) (h : P.RecHyp) :
    P.K ^ 2 ≤ 16 * P.c.n := by
  have hl := mul_le_mul_of_nonneg_right xstar_cube_ge (sq_nonneg P.K)
  have h1 := hp.hn1
  nlinarith [h.K_ge]

theorem PFacts.F_n_abs {eps₀ CXmax : ℝ} (hp : PFacts P eps₀ CXmax) (h : NumHyp P eps₀) :
    |P.F P.c.n - ((3 + P.lam) * P.c.n + π * P.K ^ 2 / (16 * (2 - P.lam)))| ≤
      CF eps₀ * P.c.n / P.L := by
  have hr := h.hr
  have hn := hr.n_pos
  have hL := hr.L_pos
  have hden : 0 < 2 - P.lam := by linarith [hr.lam1]
  have hlo := final_psi_lower hr (hp.K_sq_le hr)
  have hdiv : π * P.K ^ 2 / (16 * (2 - P.lam)) ≤
      (P.c.n : ℝ) * (P.xiL P.c.n - 3 - P.lam) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hxi : (P.c.n : ℝ) * P.xiL P.c.n = P.F P.c.n + 10 * P.c.n / P.L := by
    unfold PX.xiL
    rw [mul_add, mul_div_cancel₀ _ hn.ne']
    ring
  have herr : 10 * (P.c.n : ℝ) / P.L ≤ CF eps₀ * P.c.n / P.L := by
    have hlog : 0 ≤ Real.log (4 / eps₀) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ h.heps₀]
      linarith [h.heps, hr.eps1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show 10 ≤ CF eps₀ by unfold CF; linarith) hn.le) hL.le
  rw [abs_le]
  refine ⟨by linarith, ?_⟩
  unfold CF
  linarith [h.F_n_final]

end PrimesX6Aux.PXc

namespace PX
open PrimesX6Aux PrimesX6Aux.PXc

theorem eventualParameters (e A : ℝ) (he : 0 < e) :
    ∀ᶠ d : ℕ in atTop, ∀ P : PX, P.Good d → e ≤ P.eps → P.CX ≤ A →
      P.RecHyp ∧ PFacts P e (max A 1) ∧ HBig P.H e (max A 1) ∧ NumHyp P e := by
  obtain ⟨d₁, h₁⟩ := rechyp_eventually e A he
  have hh := (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).eventually (ev_HBig e (max A 1) (le_max_right _ _))
  filter_upwards [hh, eventually_ge_atTop d₁] with d hd hd₁ P hg hep hA
  have hb : HBig P.H e (max A 1) := by
    rw [PX.H, (goodFacts hg).hT]
    exact hd
  have hp := pfacts (goodFacts hg) e (max A 1) (hA.trans (le_max_left _ _)) hb
  have hr := h₁ d hd₁ P hg hep hA
  exact ⟨hr, hp, hb, hp.numHyp (goodFacts hg) hb hr he hep⟩

theorem proposition8_1 (e A : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ P : PX, P.Good d → e ≤ P.eps → P.CX ≤ A →
      |P.F P.c.n - ((3 + P.lam) * P.c.n + π * P.K ^ 2 / (16 * (2 - P.lam)))| ≤
        C * P.c.n / P.L := by
  refine ⟨max (CF e) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  filter_upwards [eventualParameters e A he] with d hd P hg he' hA
  obtain ⟨hr, hp, _, hn⟩ := hd P hg he' hA
  exact (hp.F_n_abs hn).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) hr.L_pos.le)

end PX
end SpherePack.X
