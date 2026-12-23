module

public import SpherePack.RecXHyp
public import SpherePack.PrimesXAuxExist
public import SpherePack.PrimesX6Aux8

@[expose] public section

open Real Filter
noncomputable section
namespace SpherePack.X.PX

def RecurrenceData (P : PX) (d : ℕ) (C : ℝ) : Prop :=
  P.T = Real.log d ∧
  |P.L - (2 / 3 * P.H + 1 / 3 * Real.log P.H + Real.log (Real.log P.H))| ≤ C ∧
  (∀ j, P.L ≤ P.Lj j ∧ P.Lj j ≤ P.L + P.w ∧
    P.D - P.E ≤ (P.c.k j : ℝ) * P.Lj j ∧ (P.c.k j : ℝ) * P.Lj j ≤ P.D) ∧
  P.T - 11 * P.D ≤ ∑ j, (P.c.k j : ℝ) * P.Lj j ∧
  (∑ j, (P.c.k j : ℝ) * P.Lj j) ≤ P.T - 10 * P.D

theorem large_layers (C ε : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ P : PX, P.RecurrenceData d C →
      1 < P.T ∧ EntXAux.Reg 0 ε 1 P.H ∧
      2 / 3 * P.H - 1 ≤ P.L ∧ P.L ≤ 3 / 4 * P.H := by
  have hT : Tendsto (fun d : ℕ => Real.log d) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hH : Tendsto (fun d : ℕ => Real.log (Real.log d)) atTop atTop :=
    Real.tendsto_log_atTop.comp hT
  have hlog := Real.tendsto_log_atTop.comp hH
  filter_upwards [hT.eventually (eventually_gt_atTop 1),
    hH.eventually (EntXAux.ev_reg 0 ε 1),
    hlog.eventually_ge_atTop (3 * C), hH.eventually_ge_atTop (100 * C)] with
    d hT1 hr hlogC hC P hP
  have hPH : P.H = Real.log (Real.log d) := by rw [H, hP.1]
  change 3 * C ≤ Real.log (Real.log (Real.log d)) at hlogC
  rw [← hPH] at hlogC hC hr
  have hT1' : 1 < P.T := by rwa [hP.1]
  obtain ⟨_, hl1, _, _, _⟩ := EntXAux.t_facts P hT1' hr.1
  have hl : Real.log P.H ≤ 6 / 1000 * P.H := by
    rw [Real.log_le_iff_le_exp (by linarith [hr.1])]
    have h := hr.2.1
    rw [pow_one] at h
    linarith [hr.1]
  have hll0 := Real.log_nonneg (show 1 ≤ Real.log P.H from hl1)
  have hll := Real.log_le_sub_one_of_pos (show 0 < Real.log P.H by linarith [show 1 ≤ Real.log P.H from hl1])
  obtain ⟨hL, hU⟩ := abs_le.mp hP.2.1
  exact ⟨hT1', hr, by linarith, by linarith [hr.1]⟩

private theorem layer_count {P : PX} {d : ℕ} {C : ℝ} (hP : P.RecurrenceData d C)
    (hL : 0 < P.L) (hK : 0 < P.K) (hKsq : 400 ≤ P.K ^ 2)
    (hcube : P.T = xstar ^ 3 * P.K ^ 3 * P.L) (hEK : 1000 * P.E ≤ P.K * P.L) :
    14 * (P.c.n : ℝ) ≤ P.K ^ 2 ∧ P.K ^ 2 ≤ 30 * (P.c.n : ℝ) := by
  have hD : 0 < P.D := mul_pos hK hL
  have hTD : P.T = xstar ^ 3 * P.K ^ 2 * P.D := by rw [hcube, D]; ring
  have h1 : (P.c.n : ℝ) * (P.D - P.E) ≤ ∑ j, (P.c.k j : ℝ) * P.Lj j := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using (Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => (hP.2.2.1 j).2.2.1))
  have h2 : ∑ j, (P.c.k j : ℝ) * P.Lj j ≤ (P.c.n : ℝ) * P.D := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using (Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => (hP.2.2.1 j).2.2.2))
  have h3 : 999 / 1000 * P.c.n * P.D ≤ (P.c.n : ℝ) * (P.D - P.E) := by
    rw [mul_comm (999 / 1000 : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by unfold D; linarith) (Nat.cast_nonneg _)
  have h4 : 999 / 1000 * P.c.n ≤ xstar ^ 3 * P.K ^ 2 :=
    le_of_mul_le_mul_right (by linarith [hP.2.2.2.2]) hD
  have h5 : xstar ^ 3 * P.K ^ 2 - 11 ≤ P.c.n :=
    le_of_mul_le_mul_right (by linarith [hP.2.2.2.1]) hD
  obtain ⟨hx, hy⟩ := EntXAux.xstar_cube_bounds
  have h6 := mul_le_mul_of_nonneg_right hx (sq_nonneg P.K)
  have h7 := mul_le_mul_of_nonneg_right hy (sq_nonneg P.K)
  constructor <;> linarith

private theorem lambda_range {P : PX} (ht : 200000 ≤ P.H)
    (hL1 : 2 / 3 * P.H - 1 ≤ P.L) (hL2 : P.L ≤ 3 / 4 * P.H)
    (hK : 0 < P.K) (hKu : P.K ≤ 3 * Real.exp (P.H / 3))
    (hcube : P.T = xstar ^ 3 * P.K ^ 3 * P.L)
    (hlog : Real.log P.H ≤ 6 / 1000 * P.H) :
    1 / 5 ≤ P.lam ∧ P.lam ≤ 3 / 10 ∧ Real.log (2 * P.K) ≤ P.L := by
  have hL : 0 < P.L := by linarith
  have hxs := EntXAux.xstar_pos
  have hlx : Real.log (xstar ^ 3) ≤ 0 :=
    Real.log_nonpos (by positivity) (by linarith [EntXAux.xstar_cube_bounds.2])
  have hlL : Real.log P.L ≤ 6 / 1000 * P.H :=
    (Real.log_le_log hL (by linarith : P.L ≤ P.H)).trans hlog
  have heq := congrArg Real.log hcube
  rw [Real.log_mul (by positivity) hL.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow P.K 3, ← show P.H = Real.log P.T from rfl] at heq
  push_cast at heq
  have hku := Real.log_le_log hK hKu
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hku
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  have hlk : 1 ≤ Real.log P.K := by linarith
  have hll := (Real.log_le_log (by linarith : 0 < Real.log P.K)
    (by linarith : Real.log P.K ≤ P.H)).trans hlog
  have hll0 := Real.log_nonneg hlk
  rw [lam, Real.log_div hK.ne' (by linarith), le_div_iff₀ (by positivity),
    div_le_iff₀ (by positivity), Real.log_mul two_ne_zero hK.ne']
  exact ⟨by linarith, by linarith, by linarith [Real.log_two_lt_d9]⟩

private theorem log_control {P : PX} {ε c : ℝ} (he : 0 < ε) (heP : ε ≤ P.eps)
    (hL : 0 < P.L) (hLt : P.L ≤ P.H) (hK : 0 < P.K)
    (hh : (0 : ℝ) < P.hstar) (hht : (P.hstar : ℝ) ≤ P.H)
    (hn : (0 : ℝ) < P.c.n) (hnK : 14 * (P.c.n : ℝ) ≤ P.K ^ 2)
    (hx : 1 / ε * (P.H + 1) ^ 3 ≤ Real.exp (c * P.H)) :
    Real.log (8 * P.c.n * P.L / (P.eps * P.bstar)) ≤ c * P.H := by
  have hb : P.K ^ 2 / (P.hstar : ℝ) ^ 2 ≤ P.bstar := Nat.le_ceil _
  have hb0 := lt_of_lt_of_le (div_pos (pow_pos hK 2) (pow_pos hh 2)) hb
  have he0 := he.trans_le heP
  rw [Real.log_le_iff_le_exp (by positivity)]
  exact (logn_aux hL hLt hh hht he heP hb hnK hK).trans hx

theorem recurrence_parameters (ε C : ℝ) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ P : PX, P.RecurrenceData d C →
      ε ≤ P.eps → P.eps ≤ 1 / 4 → P.RecHyp := by
  have hH : Tendsto (fun d : ℕ => Real.log (Real.log d)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [large_layers C ε, hH.eventually (ev_reg2 1 ε)] with d hlarge hr P hP heP he1
  obtain ⟨hT, hR, hL1, hL2⟩ := hlarge P hP
  have hPH : P.H = Real.log (Real.log d) := by rw [H, hP.1]
  rw [← hPH] at hr
  have ht := hR.1
  have hL : 0 < P.L := by linarith
  have hLt : P.L ≤ P.H := by linarith
  obtain ⟨_, _, _, hw, hw1⟩ := EntXAux.t_facts P hT ht
  obtain ⟨hcube, hK, hKl, hKu⟩ := EntXAux.K_bounds P hT ht hR.2.2.2.1 hL1 hLt
  obtain ⟨hhl, hhu⟩ := EntXAux.h_bounds P hL1 hLt ht
  obtain ⟨hEl, hEu⟩ := EntXAux.E_bounds P hT ht hR.2.1 hL1 hLt hhu
  change P.H / 200 - 1 ≤ (P.hstar : ℝ) at hhl
  change (P.hstar : ℝ) ≤ P.H / 100 at hhu
  change Real.exp (P.H / 4) ≤ P.K at hKl
  change P.E ≤ Real.exp (6 / 100 * P.H) at hEu
  have h40 : (40 : ℝ) ≤ P.hstar := by linarith
  have h3 : (P.H + 1) ^ 3 ≤ P.K := by
    have h := hR.2.2.2.1
    rw [one_mul, show 1 / 4 * P.H = P.H / 4 by ring] at h
    exact h.trans hKl
  have hKL := (pow_le_pow_left₀ hL.le (by linarith : P.L ≤ P.H + 1) 3).trans h3
  have hK1 : P.H + 1 ≤ P.K := (le_self_pow₀ (by linarith) (by norm_num)).trans h3
  have hKsq : 400 ≤ P.K ^ 2 := by nlinarith
  have hEK : 1000 * P.E ≤ P.K * P.L := by
    have h : (1000 : ℝ) ≤ Real.exp (19 / 100 * P.H) := by
      linarith [Real.add_one_le_exp (19 / 100 * P.H)]
    calc
      _ ≤ Real.exp (19 / 100 * P.H) * Real.exp (6 / 100 * P.H) :=
        mul_le_mul h hEu (by linarith) (by positivity)
      _ = Real.exp (P.H / 4) := by rw [← Real.exp_add]; ring_nf
      _ ≤ P.K * P.L := hKl.trans (le_mul_of_one_le_right hK.le (by linarith))
  obtain ⟨hnK, hKn⟩ := layer_count hP hL hK hKsq hcube hEK
  have hn : (0 : ℝ) < P.c.n := by linarith
  have hlog : Real.log P.H ≤ 6 / 1000 * P.H := by
    rw [Real.log_le_iff_le_exp (by linarith)]
    have h := hR.2.1
    rw [pow_one] at h
    linarith
  obtain ⟨hlam0, hlam1, hlogK⟩ := lambda_range ht hL1 hL2 hK hKu hcube hlog
  have hlogn := log_control he heP hL hLt hK (by linarith) (by linarith) hn hnK hr.2
  have hf : P.L / 100 < P.hstar + 1 := Nat.lt_floor_add_one _
  exact
    { n1 := by exact_mod_cast (show (1 : ℝ) ≤ P.c.n by linarith)
      L_big := by linarith
      w0 := hw
      w1 := hw1
      Lj := fun j => ⟨(hP.2.2.1 j).1, (hP.2.2.1 j).2.1⟩
      kL := fun j => (hP.2.2.1 j).2.2
      E0 := by linarith
      EK := hEK
      h40 := by exact_mod_cast h40
      hL := by linarith
      hK := by linarith
      KL3 := hKL
      bn := bn_bound P h40 hKsq hKn
      nK1 := hnK
      nK2 := hKn
      lam0 := hlam0
      lam1 := hlam1
      eps0 := he.trans_le heP
      eps1 := he1
      logn := by linarith
      logK := hlogK }

private theorem increment_bound {P : PX} (h : P.RecHyp) (l : ℕ) (hl : 2 ≤ l) (hn : l ≤ P.c.n) :
    P.aL l ≤ P.K / 3 + 4 * (P.E / P.L) + 32 := by
  have he := h.E_div_nonneg
  rcases le_or_gt l P.bstar with hb | hb
  · have hs := h.slack l hl hb
    have hF := h.Fbar_front_anti (l := 2) le_rfl hl hb
    rw [RecHyp.Fbar_front_eq 2 le_rfl (hl.trans hb), Pl_two, Kp, mul_div_assoc 3] at hF
    push_cast at hF
    split_ifs at hs
    · rw [mul_div_assoc 3] at hs
      linarith
    · linarith
  · obtain ⟨_, _, _, hsh, _, ha, _, _⟩ := h.back l hb hn
    have hs : (P.sB l (P.F (l - 1)) : ℝ) ≤ P.hstar := by exact_mod_cast hsh
    linarith [h.lam1, h.hK, h.K_ge]

private theorem mean_upper {P : PX} (h : P.RecHyp) (l : ℕ) (hl : 2 ≤ l) (hn : l ≤ P.c.n) :
    P.Fbar l ≤ 20 * P.K / √(l : ℝ) := by
  have h1 : 1 ≤ l := by omega
  have hlr : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  have hln : (l : ℝ) ≤ P.c.n := by exact_mod_cast hn
  have hK : 0 < P.K := by linarith [h.K_ge]
  have hsq := Real.sq_sqrt hl0.le
  have hrt := Real.sqrt_pos.mpr hl0
  have hsl : √(l : ℝ) ≤ P.K :=
    le_of_pow_le_pow_left₀ two_ne_zero hK.le (by linarith [h.nK1])
  have hpl : Pl l ≤ 2 * √(l : ℝ) := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    have hπ := mul_le_mul_of_nonneg_right Real.pi_lt_four.le
      (by positivity : (0 : ℝ) ≤ 2 * l + 1)
    nlinarith [(Pl_sq l h1).2]
  have hup : P.F l ≤ 20 * P.K * √(l : ℝ) := by
    have hp := mul_le_mul (by linarith [h.Kp_le] : P.Kp ≤ 2 * P.K) hpl
      (Pl_pos l).le (by positivity)
    nlinarith [h.F_upper l h1 hn, mul_le_mul_of_nonneg_right hsl hrt.le]
  rw [Fbar, div_le_div_iff₀ hl0 hrt]
  calc
    _ ≤ 20 * P.K * √(l : ℝ) * √(l : ℝ) := mul_le_mul_of_nonneg_right hup hrt.le
    _ = _ := by rw [mul_assoc, Real.mul_self_sqrt hl0.le]

private theorem late_error {P : PX} (h : P.RecHyp) (l : ℕ) (hb : P.bstar < l) (hn : l ≤ P.c.n) :
    |P.aL l - (P.sB l (P.F (l - 1)) + P.lam)| ≤
      P.w / 100 + Real.log (8 * P.c.n * P.L / (P.eps * P.bstar)) / P.L := by
  have hL := h.L_pos
  have hβ := (h.beta_back_bounds l hb (by omega)).1
  have he := h.eps0
  have hn0 := h.n_pos
  have hb0 := h.bstar_ge'.1
  have hβl : 0 < P.eps * P.bstar / (2 * P.c.n * P.L) := by positivity
  have h4 : 4 / P.beta l ≤ 8 * P.c.n * P.L / (P.eps * P.bstar) := by
    calc
      _ ≤ 4 / (P.eps * P.bstar / (2 * P.c.n * P.L)) :=
          div_le_div_of_nonneg_left (by norm_num) hβl hβ
      _ = _ := by field_simp; ring
  have hlog := Real.log_le_log (div_pos (by norm_num) (hβl.trans_le hβ)) h4
  have h2 := h.two_le_bstar.trans hb.le
  obtain ⟨_, _, _, hs, ha, _, _, _⟩ := h.back l hb hn
  have hsr : (P.sB l (P.F (l - 1)) : ℝ) ≤ P.L / 100 :=
    le_trans (by exact_mod_cast hs) h.h_le
  have ht : (P.sB l (P.F (l - 1)) : ℝ) * P.Lp / P.L ≤
      P.sB l (P.F (l - 1)) + P.w / 100 := by
    rw [div_le_iff₀ hL, Lp]
    linarith [mul_le_mul_of_nonneg_right hsr h.w0.le]
  rw [abs_of_nonneg (sub_nonneg.mpr ha), aL, (P.F_back l h2 hb).1, aB, ← P.beta_back l hb]
  linarith [div_le_div_of_nonneg_right hlog hL.le]

private theorem recurrence_errors (ε C η : ℝ) (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∀ P : PX, P.RecurrenceData d C → ε ≤ P.eps → P.eps ≤ 1 / 4 →
      P.RecHyp ∧ 4 * (P.E / P.L) + 32 ≤ η * P.K ∧
      P.w / 100 + Real.log (8 * P.c.n * P.L / (P.eps * P.bstar)) / P.L ≤ η := by
  have hH : Tendsto (fun d : ℕ => Real.log (Real.log d)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [large_layers C ε, recurrence_parameters ε C he,
    hH.eventually (EntXAux.ev_poly_exp (η / 4) (1 / ε) (by positivity) 3),
    hH.eventually_ge_atTop (200 / η),
    (Real.tendsto_log_atTop.comp hH).eventually_ge_atTop (1 / η)] with
    d hlarge hrec hpoly h200 hw P hP heP he1
  have h := hrec P hP heP he1
  obtain ⟨hT, hR, hL1, hL2⟩ := hlarge P hP
  have hPH : P.H = Real.log (Real.log d) := by rw [H, hP.1]
  change 1 / η ≤ Real.log (Real.log (Real.log d)) at hw
  rw [← hPH] at hw h200 hpoly
  have ht := hR.1
  have hL := h.L_pos
  have hLt : P.L ≤ P.H := by linarith
  obtain ⟨_, hK, hKl, _⟩ := EntXAux.K_bounds P hT ht hR.2.2.2.1 hL1 hLt
  obtain ⟨_, hhu⟩ := EntXAux.h_bounds P hL1 hLt ht
  obtain ⟨_, hEu⟩ := EntXAux.E_bounds P hT ht hR.2.1 hL1 hLt hhu
  change (P.hstar : ℝ) ≤ P.H / 100 at hhu
  change Real.exp (P.H / 4) ≤ P.K at hKl
  change P.E ≤ Real.exp (6 / 100 * P.H) at hEu
  refine ⟨h, ?_, ?_⟩
  · have h36 : 36 ≤ η * Real.exp (19 / 100 * P.H) := by
      rw [div_le_iff₀ hη] at h200
      linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (19 / 100 * P.H)) hη.le]
    have h1 : P.E / P.L ≤ P.E :=
      div_le_self h.E0 (by linarith [h.L_big])
    have h2 : 1 ≤ Real.exp (6 / 100 * P.H) := Real.one_le_exp_iff.mpr (by linarith)
    calc
      _ ≤ 36 * Real.exp (6 / 100 * P.H) := by linarith
      _ ≤ η * Real.exp (19 / 100 * P.H) * Real.exp (6 / 100 * P.H) :=
        mul_le_mul_of_nonneg_right h36 (Real.exp_pos _).le
      _ = η * Real.exp (P.H / 4) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left hKl hη.le
  · have hw' : P.w ≤ η := by
      rw [w, div_le_iff₀ (by linarith [one_div_pos.mpr hη])]
      rw [div_le_iff₀ hη] at hw
      linarith
    have hlog := log_control he heP hL hLt hK (by linarith [h.h_ge]) (by linarith)
      h.n_pos h.nK1 hpoly
    have hlog' : Real.log (8 * P.c.n * P.L / (P.eps * P.bstar)) / P.L ≤ η / 2 := by
      rw [div_le_iff₀ hL]
      linarith [mul_le_mul_of_nonneg_left (by linarith : P.H ≤ 2 * P.L) hη.le]
    linarith

theorem recurrence_family :
    ∃ P : ℕ → PX, ∀ᶠ d : ℕ in atTop, (P d).Good d ∧ (P d).CX = 1 ∧ (P d).RecurrenceData d 3 := by
  obtain ⟨d₀, hd₀⟩ := PrimesXAux.exists_good (1 / 16) (by norm_num) le_rfl
  choose P hε hC hG using (fun d : ℕ => hd₀ (max d₀ d) (le_max_left _ _))
  refine ⟨P, ?_⟩
  have hT : Tendsto (fun d : ℕ => Real.log d) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hH : Tendsto (fun d : ℕ => Real.log (Real.log d)) atTop atTop :=
    Real.tendsto_log_atTop.comp hT
  filter_upwards [eventually_ge_atTop d₀, hT.eventually (eventually_gt_atTop 1),
    hH.eventually (EntXAux.ev_reg 0 1 1)] with d hd ht hR
  have hg : (P d).Good d := by simpa only [max_eq_right hd] using hG d
  have ht' : 1 < (P d).T := by rwa [hg.1]
  rw [← hg.1] at hR
  have h := EntXAux.basic_of_good (P d) d hg (hC d).le ht' hR
  have hf := PrimesX6Aux.PXc.goodFacts hg
  obtain ⟨h1, h2⟩ := PrimesX6Aux.PXc.L_window hf 1 (hC d).le ht'
    (by unfold H; linarith [h.ht]) h.hw1 h.hw0
  have h16 : Real.log 16 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [PrimesXAux.exp_three_ge]
  rw [Real.log_one] at h2
  refine ⟨hg, hC d, hg.1, abs_le.mpr ⟨by linarith, by linarith⟩, ?_, hf.hsum1, hf.hsum2⟩
  intro j
  exact ⟨h.hLj1 j, h.hLj2 j, by linarith [h.hkL2 j, h.hE1, h.hL1, h.ht], h.hkL1 j⟩

theorem recurrence :
    ∃ P : ℕ → PX, ∀ C : ℝ, 3 ≤ C → ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 4),
      ∀ η : ℝ, 0 < η → ∀ᶠ d : ℕ in atTop,
        let A := {p : PX | p.T = Real.log d ∧ p.eps = ε ∧
          |p.L - (2 / 3 * p.H + 1 / 3 * Real.log p.H + Real.log (Real.log p.H))| ≤ C ∧
          (∀ j, p.L ≤ p.Lj j ∧ p.Lj j ≤ p.L + p.w ∧
            p.D - p.E ≤ (p.c.k j : ℝ) * p.Lj j ∧ (p.c.k j : ℝ) * p.Lj j ≤ p.D) ∧
          p.T - 11 * p.D ≤ Real.log p.c.M ∧ Real.log p.c.M ≤ p.T - 10 * p.D}
        let q := { P d with eps := ε }
        q ∈ A ∧ q.CX = 1 ∧ (∀ j, q.Xw ≤ q.c.p j ∧ (q.c.p j : ℝ) ≤ 16 * q.Xw ∧
          q.c.k j = q.Dh * ⌊q.D / q.Lj j / q.Dh⌋₊) ∧
        ∀ p ∈ A, 2 ≤ p.bstar ∧ p.bstar < p.c.n ∧
        (∀ l : ℕ, l ∈ Finset.Icc 2 p.c.n → ∀ j,
          2 ≤ p.s l j ∧ 2 * p.s l j ≤ p.c.k j ∧
          1 / (2 * p.L) ≤ p.delta l ∧ p.delta l ≤ 1 / 8 ∧
          p.Fbar l + 5 * p.delta l ≤ 2 * (p.s l j : ℝ) * p.Lj j / p.L ∧
          p.aL l ≤ (1 / 3 + η) * p.K) ∧
        (∀ l : ℕ, l ∈ Finset.Ioc p.bstar p.c.n →
          let s : ℕ := p.sB l (p.F (l - 1))
          (∀ j, p.s l j = s) ∧ s ≤ p.hstar ∧ |p.aL l - ((s : ℝ) + p.lam)| ≤ η ∧
          3 < p.Fbar l ∧ √π / 2 * p.K / √(l : ℝ) ≤ p.Fbar l ∧
          p.Fbar l ≤ 20 * p.K / √(l : ℝ) ∧
          (s : ℝ) / 5 ≤ l * (p.xiL (l - 1) - p.xiL l) ∧
          (l : ℝ) * (p.xiL (l - 1) - p.xiL l) ≤ 2 * (s : ℝ)) := by
  obtain ⟨P, hP⟩ := recurrence_family
  refine ⟨P, ?_⟩
  intro C hC ε hε η hη
  filter_upwards [hP, recurrence_errors ε C η hε.1 hη] with d hd hrec
  obtain ⟨hg, hc, ht, hl, hj, hM⟩ := hd
  have hf := PrimesX6Aux.PXc.goodFacts hg
  rw [← PrimesX6Aux.PXc.log_M (P d)] at hM
  refine ⟨⟨ht, rfl, hl.trans hC, hj, hM⟩, hc,
    fun j => ⟨(hf.hp j).1, (hf.hp j).2.1, hf.hk j⟩, ?_⟩
  intro p hp
  obtain ⟨ht', he, hl', hj', hM'⟩ := hp
  rw [PrimesX6Aux.PXc.log_M p] at hM'
  obtain ⟨h, hfront, hback⟩ := hrec p ⟨ht', hl', hj', hM'⟩ he.ge (he.le.trans hε.2)
  refine ⟨h.two_le_bstar, h.bn, ?_, ?_⟩
  · intro l hl j
    obtain ⟨h2, hn⟩ := Finset.mem_Icc.mp hl
    obtain ⟨hs, hk, hδ, hd', hm, _⟩ := h.room l h2 hn j
    exact ⟨hs, hk, hδ, hd', hm, by
      linarith [increment_bound h l h2 hn]⟩
  · intro l hl
    obtain ⟨hb, hn⟩ := Finset.mem_Ioc.mp hl
    have h2 := h.two_le_bstar.trans hb.le
    obtain ⟨_, _, _, hs, _, _, hlow, hup⟩ := h.back l hb hn
    exact ⟨p.s_back l hb, hs, (late_error h l hb hn).trans hback, h.Fbar_gt3 l (by omega) hn,
      h.Fbar_lower l h2 hn, mean_upper h l h2 hn, hlow, hup⟩

end SpherePack.X.PX
