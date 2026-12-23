module

public import SpherePack.Ratios
public import SpherePack.Recurrence
public import SpherePack.EntXSz

@[expose] public section

open Finset Real Filter Topology

noncomputable section
namespace SpherePack.X.PX

open EntXAux

private lemma ratio_sizes {P : PX} {ε : ℝ} (hR : P.RecHyp)
    (hT : 1 < P.T) (hr : Reg 0 ε 1 P.H) (hL : 2 / 3 * P.H - 1 ≤ P.L)
    (hLu : P.L ≤ 3 / 4 * P.H) (hA : ∀ j, P.D - P.E ≤ Real.log (P.Aj j)) :
    Sz P := by
  have hL0 := hR.L_pos
  have hK := K_pos hR
  have hH := hr.1
  have hcube := (K_bounds P hT hr.1 hr.2.2.2.1 hL (by change P.L ≤ P.H; linarith)).1
  have hD : P.D = P.K * P.L := rfl
  have hT' : P.T = Real.exp P.H := (Real.exp_log (by linarith : 0 < P.T)).symm
  have hnKL : 16 * (P.c.n : ℝ) * P.K * P.L ≤ Real.exp (2 * P.L) := by
    have h1 : 16 * (P.c.n : ℝ) * P.K * P.L ≤ 32 * P.T := by
      have h1 := mul_le_mul_of_nonneg_right hR.nK1 (mul_pos hK hL0).le
      have h2 := mul_le_mul_of_nonneg_right xstar_cube_bounds.1 (by positivity : 0 ≤ P.K ^ 3 * P.L)
      linarith [show 0 ≤ P.K ^ 3 * P.L by positivity]
    have h2 : 32 * Real.exp 2 ≤ Real.exp (1 / 3 * P.H) := by simpa using hr.2.2.2.2.2.2.2.1
    have h3 : 32 * P.T * Real.exp 2 ≤ Real.exp (2 * P.L) * Real.exp 2 := by
      rw [hT', mul_right_comm, ← Real.exp_add]
      exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans
        (by rw [← Real.exp_add, Real.exp_le_exp]; linarith)
    exact h1.trans (le_of_mul_le_mul_right h3 (Real.exp_pos 2))
  refine ⟨?_, hnKL, ?_, U_ge P hT⟩
  · intro j
    have hj : 0 < P.Aj j := Aj_pos P.c j
    exact (Real.exp_le_exp.mpr (hA j)).trans_eq (Real.exp_log hj)
  · have hKL : 1 ≤ P.K * P.L := by nlinarith [hR.K_ge, hR.L_big]
    have he : 2 * P.L ≤ P.D - P.E := by
      rw [hD]; nlinarith [hR.EK, hR.K_ge]
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left hKL (Nat.cast_nonneg P.c.n)] :
        4 * (P.c.n : ℝ) ≤ 16 * P.c.n * P.K * P.L) (hnKL.trans (Real.exp_le_exp.mpr he))

theorem integral_multiplicities :
    ∃ (r : ℕ → ℝ) (C₀ : ℝ), Tendsto r atTop (𝓝 0) ∧
    ∀ C ≥ C₀, ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ᶠ d : ℕ in atTop,
      let A := {p : PX | p.T = Real.log d ∧ p.eps = ε ∧
        |p.L - (2 / 3 * p.H + 1 / 3 * Real.log p.H + Real.log (Real.log p.H))| ≤ C ∧
        (∀ j, p.L ≤ p.Lj j ∧ p.Lj j ≤ p.L + p.w ∧ p.Dh ∣ p.c.k j ∧
          p.D - p.E ≤ Real.log (p.Aj j) ∧ Real.log (p.Aj j) ≤ (p.c.k j : ℝ) * p.Lj j ∧
          (p.c.k j : ℝ) * p.Lj j ≤ p.D) ∧
        p.T - 11 * p.D ≤ Real.log p.c.M ∧ Real.log p.c.M ≤ p.T - 10 * p.D}
      A.Nonempty ∧ ∀ p ∈ A,
        (∀ (I : Finset (Fin p.c.n)) (j : Fin p.c.n), j ∈ I → 2 ≤ I.card →
          let l := I.card
          let J := I.erase j
          p.Q ^ (((l : ℝ) - 1) / 2) ≤ PrimesXAux.xI p I ∧
          p.Q ^ ((1 : ℝ) / 2) ≤ (p.u I : ℝ) / p.u J ∧
          (p.u I : ℝ) / p.u J ≤ 2 * p.Aj j * Real.exp (-(p.aL l * p.L)) ∧
          2 * p.Aj j * Real.exp (-(p.aL l * p.L)) ≤
            p.beta l * (p.c.p j : ℝ) ^ (p.c.k j - p.s l j) *
              (if l ≤ p.bstar then 1 / p.K else √(Real.log p.K / p.K))) ∧
        (∀ (b : ℕ) (hb : b ≤ p.c.n),
          (∑ I ∈ (univ : Finset (Fin b)).powerset, if I.card = 1 then p.prefixWeight b hb I else 0) ≤
            p.c.n * Real.exp p.E * p.Q⁻¹ * p.prefixWeight b hb ∅ ∧
          ∃ t ∈ Set.Icc (0 : ℝ) (r d),
            (∑ I ∈ (univ : Finset (Fin b)).powerset,
              if 2 ≤ I.card then (I.card : ℝ) * p.prefixWeight b hb I else 0) =
              t * p.Q⁻¹ * p.prefixWeight b hb ∅) := by
  have hH : Tendsto (fun d : ℕ => Real.log (Real.log d)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨fun d => 2 / Real.log (Real.log d), 3, tendsto_const_nhds.div_atTop hH, ?_⟩
  intro C hC ε hε
  obtain ⟨P, hP⟩ := recurrence_family
  filter_upwards [hP, large_layers C ε, recurrence_parameters ε C hε.1] with d hd hsize hrec
  dsimp only
  constructor
  · obtain ⟨hg, hc, hD⟩ := hd
    obtain ⟨ht, hl, hj, hs, hs'⟩ := hD
    have hD' : (P d).RecurrenceData d C := ⟨ht, hl.trans hC, hj, hs, hs'⟩
    obtain ⟨hT, hr, _, _⟩ := hsize (P d) hD'
    have hsizes := sz_of (basic_of_good (P d) d hg hc.le hT hr) hr
    have hf := PrimesX6Aux.PXc.goodFacts hg
    rw [← PrimesX6Aux.PXc.log_M (P d)] at hs hs'
    refine ⟨{P d with eps := ε}, ht, rfl, hl.trans hC, ?_, hs, hs'⟩
    intro j
    have hA : 0 < (P d).Aj j := Aj_pos (P d).c j
    have hpow : (P d).Aj j ≤ ((P d).c.p j : ℝ) ^ (P d).c.k j := by unfold PX.Aj; linarith
    have hlog := Real.log_le_log hA hpow
    rw [Real.log_pow] at hlog
    have hdvd : (P d).Dh ∣ (P d).c.k j := by rw [hf.hk]; exact dvd_mul_right _ _
    exact ⟨(hj j).1, (hj j).2.1, hdvd,
      (Real.le_log_iff_exp_le hA).mpr (hsizes.Aj_ge j), hlog, (hj j).2.2.2⟩
  · intro p hp
    obtain ⟨ht, he, hl, hj, hs, hs'⟩ := hp
    rw [PrimesX6Aux.PXc.log_M p] at hs hs'
    have hD : p.RecurrenceData d C := by
      refine ⟨ht, hl, ?_, hs, hs'⟩
      intro j
      obtain ⟨h1, h2, _, h3, h4, h5⟩ := hj j
      exact ⟨h1, h2, h3.trans h4, h5⟩
    obtain ⟨hT, hr, hL, hLu⟩ := hsize p hD
    have hR := hrec p hD he.ge (he.le.trans hε.2)
    have hS := ratio_sizes hR hT hr hL hLu (fun j => (hj j).2.2.2.1)
    constructor
    · intro I j hjI h2
      obtain ⟨hlo, hhi⟩ := rounded_ratio hR hS I j hjI h2
      exact ⟨xI_lower hR hS I h2, hlo, hhi, ratio_step hR I.card h2
        (by simpa using card_le_univ I) j⟩
    · intro b hb
      obtain ⟨h1, h2⟩ := prefix_tails hR hS b hb
      have hw : ∀ I, 0 < p.prefixWeight b hb I := fun I =>
        mul_pos (u_pos hR hS _) (prodA_pos (p.c.pre b hb) I)
      have hQ : 0 < p.Q := Real.exp_pos _
      have hW : 0 < p.Q⁻¹ * p.prefixWeight b hb ∅ := mul_pos (inv_pos.mpr hQ) (hw ∅)
      let S := ∑ I ∈ (univ : Finset (Fin b)).powerset,
        if 2 ≤ I.card then (I.card : ℝ) * p.prefixWeight b hb I else 0
      have hS0 : 0 ≤ S := by
        refine sum_nonneg (fun I _ => ?_)
        split_ifs
        · exact mul_nonneg (Nat.cast_nonneg _) (hw I).le
        · exact le_rfl
      refine ⟨h1, S / (p.Q⁻¹ * p.prefixWeight b hb ∅),
        ⟨div_nonneg hS0 hW.le, (div_le_iff₀ hW).mpr ?_⟩, ?_⟩
      · rw [← ht, ← show p.H = Real.log p.T from rfl]
        have hrate : 1 / p.L ≤ 2 / p.H := by
          rw [div_le_div_iff₀ hR.L_pos (by linarith [hr.1] : 0 < p.H)]
          linarith [hr.1]
        rw [mul_assoc] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right hrate hW.le)
      · rw [mul_assoc, div_mul_cancel₀ _ hW.ne']

end SpherePack.X.PX
