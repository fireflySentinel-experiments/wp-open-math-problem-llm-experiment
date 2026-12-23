module

public import SpherePack.DensityMultiplicity
public import SpherePack.AvgBasisX

@[expose] public section

open Module Real Filter
noncomputable section
namespace SpherePack.X.PX
open AsyAux AsyXAux

private lemma section_log_bound {J D : ℕ} (hJ : 2 ≤ J) (hJD : J ≤ D) (x : ℝ)
    (hterm : vball J / (((D : ℝ) * vball D) ^ ((J : ℝ) / D) * Real.exp (x / 2)) ≤ 1) :
    (J : ℝ) * Real.log ((D : ℝ) / J) ≤ x + 7 * Real.log D + 4 := by
  have hD2 : 2 ≤ D := le_trans hJ hJD
  have F1 := log_vball_ge J hJ
  have F2 := log_vball_le D hD2
  set j : ℝ := (J : ℝ) with hj
  set δ : ℝ := (D : ℝ) with hδ
  have hj2 : (2 : ℝ) ≤ j := by rw [hj]; exact_mod_cast hJ
  have hjδ : j ≤ δ := by rw [hj, hδ]; exact_mod_cast hJD
  have hjpos : 0 < j := by linarith
  have hδpos : 0 < δ := by linarith
  have hlogδ : 0 ≤ Real.log δ := Real.log_nonneg (by linarith)
  have hdv : 0 < δ * vball D := mul_pos hδpos (vball_pos D)
  have hwt : 0 < (δ * vball D) ^ (j / δ) := Real.rpow_pos_of_pos hdv _
  have ht := Real.log_le_log (vball_pos J)
    ((div_le_one (mul_pos hwt (Real.exp_pos (x / 2)))).mp hterm)
  rw [Real.log_mul hwt.ne' (Real.exp_pos _).ne', Real.log_rpow hdv, Real.log_exp,
    Real.log_mul hδpos.ne' (vball_pos D).ne'] at ht
  have hq0 : 0 ≤ j / δ := div_nonneg hjpos.le hδpos.le
  have hq1 : j / δ ≤ 1 := (div_le_one hδpos).mpr hjδ
  have hDD : j / δ * δ = j := div_mul_cancel₀ j hδpos.ne'
  have h1 := mul_le_mul_of_nonneg_left F2 hq0
  have h2 : j / δ * (δ / 2 * Real.log π - δ / 2 * Real.log (δ / 2) + δ / 2 + 1 / 2 * Real.log (δ / 2)) =
      j / 2 * Real.log π - j / 2 * Real.log (δ / 2) + j / 2 + j / δ * (1 / 2 * Real.log (δ / 2)) := by
    calc _ = (j / δ * δ) / 2 * Real.log π - (j / δ * δ) / 2 * Real.log (δ / 2) +
            (j / δ * δ) / 2 + j / δ * (1 / 2 * Real.log (δ / 2)) := by ring
      _ = _ := by rw [hDD]
  have h3 := mul_le_of_le_one_left hlogδ hq1
  have h4 := mul_le_mul_of_nonneg_left
    (Real.log_le_log (show 0 < δ / 2 by positivity) (show δ / 2 ≤ δ by linarith)) hq0
  have h5 : Real.log (δ / j) = Real.log (δ / 2) - Real.log (j / 2) := by
    rw [Real.log_div hδpos.ne' hjpos.ne', Real.log_div hδpos.ne' two_ne_zero,
      Real.log_div hjpos.ne' two_ne_zero]
    ring
  have h6 : Real.log (j / 2 + 1) ≤ Real.log δ := Real.log_le_log (by linarith) (by linarith)
  rw [h5]
  linarith

private lemma section_extra (T Q L R c q : ℝ)
    (hT : 3 ≤ T) (hQ : T ^ 4 ≤ Q) (hR : Q ^ 8 / 6 ≤ R) (hL : 36 ≤ c * L) (hq : 1 ≤ q) :
    Q ^ 7 * q + (7 * T + 4) ≤ R * (c / 2 * L / Q * q) := by
  have hT1 : 1 ≤ T := by linarith
  have hQ1 : 1 ≤ Q := (one_le_pow₀ hT1).trans hQ
  have hQ0 : 0 < Q := by linarith
  have h1 : 7 * T + 4 ≤ 2 * Q ^ 7 := by
    have h2 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT1 (by norm_num)
    have h3 : Q ≤ Q ^ 7 := le_self_pow₀ hQ1 (by norm_num)
    have h4 : T ^ 2 * 3 ≤ T ^ 4 := by
      have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hT 2
      nlinarith [mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ T ^ 2 by linarith) (sq_nonneg T)]
    nlinarith
  have h2 : 3 * Q ^ 7 ≤ R * (c / 2 * L / Q) := by
    rw [← mul_div_assoc, le_div_iff₀ hQ0]
    have hR0 : 0 ≤ R := le_trans (by positivity) hR
    linarith [mul_le_mul_of_nonneg_left hL hR0]
  have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ q)
  have h4 := mul_le_mul_of_nonneg_left hq (show 0 ≤ Q ^ 7 by positivity)
  linarith

variable (P : PX)

private def sectionSize (b : ℕ) (hb : b ≤ P.c.n) (S : Finset (P.c.pre b hb).Comp) : ℝ :=
  ((P.c.pre b hb).dS (P.multPre b hb) S : ℝ)

private def sectionMin (b : ℕ) (hb : b ≤ P.c.n) (S : Finset (P.c.pre b hb).Comp) : ℝ :=
  min (P.sectionSize b hb S) (P.Cb b hb - P.sectionSize b hb S)

private lemma sectionMin_nonneg (b : ℕ) (hb : b ≤ P.c.n) (S : Finset (P.c.pre b hb).Comp) :
    0 ≤ P.sectionMin b hb S := by
  refine le_min (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
  unfold sectionSize
  exact_mod_cast (show (P.c.pre b hb).dS (P.multPre b hb) S ≤ P.Cb b hb from
    Finset.sum_le_sum_of_subset (Finset.subset_univ S))

private lemma sectionMin_final (hu : ∀ I, 1 ≤ P.u I) (S : Finset P.c.Comp) :
    min (S.card : ℝ) (Sᶜ.card : ℝ) ≤
      P.sectionMin P.c.n le_rfl (P.c.secPre P.c.n le_rfl S) := by
  have h1 (A : Finset P.c.Comp) : A.card ≤ ∑ i ∈ A, Dw P.c P.u P.c.n i := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun i _ => one_le_Dw_n P.c P.u hu i
  have h2 : (P.c.pre P.c.n le_rfl).dS (P.multPre P.c.n le_rfl) (P.c.secPre P.c.n le_rfl S) =
      ∑ i ∈ S, Dw P.c P.u P.c.n i := secPre_dS P.c P.u _ _ _
  have h3 : P.Cb P.c.n le_rfl = ∑ i, Dw P.c P.u P.c.n i := dimL_eq P.c P.u _ _
  unfold sectionMin sectionSize
  rw [h2, h3]
  apply min_le_min
  · exact_mod_cast h1 S
  · rw [← Finset.sum_compl_add_sum S (fun i => Dw P.c P.u P.c.n i), Nat.cast_add, add_sub_cancel_right]
    exact_mod_cast h1 Sᶜ

def densitySum (H : (b : ℕ) → (hb : b ≤ P.c.n) → Finset (P.c.pre b hb).Comp → ℝ)
    (S : Finset P.c.Comp) : ℝ :=
  ∑ b ∈ (Finset.Icc 1 P.c.n).attach,
    (P.R b : ℝ) * H b (Finset.mem_Icc.mp b.2).2 (P.c.secPre b (Finset.mem_Icc.mp b.2).2 S)

private def reducedSection
    (H : (b : ℕ) → (hb : b ≤ P.c.n) → Finset (P.c.pre b hb).Comp → ℝ)
    (c : ℝ) (b : ℕ) (hb : b ≤ P.c.n) (S : Finset (P.c.pre b hb).Comp) : ℝ :=
  H b hb S - c / 2 * P.L / P.Q * P.sectionMin b hb S

private lemma density_difference
    (H : (b : ℕ) → (hb : b ≤ P.c.n) → Finset (P.c.pre b hb).Comp → ℝ)
    (c : ℝ) (hT : 3 ≤ P.T) (hQ : P.T ^ 4 ≤ P.Q) (hR : P.Q ^ 8 / 6 ≤ P.R P.c.n)
    (hL : 36 ≤ c * P.L) (hn : 1 ≤ P.c.n) (hu : ∀ I, 1 ≤ P.u I)
    (S : Finset P.c.Comp) (hne : S.Nonempty) (hnu : S ≠ Finset.univ) :
    P.Q ^ 7 * min (S.card : ℝ) (Sᶜ.card : ℝ) + (7 * P.T + 4) ≤
      P.densitySum H S - P.densitySum (P.reducedSection H c) S := by
  let q := min (S.card : ℝ) (Sᶜ.card : ℝ)
  have hq : 1 ≤ q := by
    apply le_min
    · exact_mod_cast Nat.succ_le_of_lt hne.card_pos
    · have hs : Sᶜ.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
        exact hnu
      exact_mod_cast Nat.succ_le_of_lt hs.card_pos
  have hcoef : 0 ≤ c / 2 * P.L / P.Q :=
    div_nonneg (by linarith) (Real.exp_pos _).le
  let A := (Finset.Icc 1 P.c.n).attach
  let n : ↥(Finset.Icc 1 P.c.n) := ⟨P.c.n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
  let f := fun b : ↥(Finset.Icc 1 P.c.n) => (P.R b : ℝ) *
    (c / 2 * P.L / P.Q * P.sectionMin b (Finset.mem_Icc.mp b.2).2
      (P.c.secPre b (Finset.mem_Icc.mp b.2).2 S))
  apply (section_extra P.T P.Q P.L (P.R P.c.n) c q hT hQ hR hL hq).trans
  calc (P.R P.c.n : ℝ) * (c / 2 * P.L / P.Q * q)
      ≤ f n := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (P.sectionMin_final hu S) hcoef) (Nat.cast_nonneg _)
    _ ≤ ∑ b ∈ A, f b := Finset.single_le_sum (f := f) (fun b _ =>
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hcoef (P.sectionMin_nonneg _ _ _)))
      (Finset.mem_attach _ n)
    _ = _ := by
      unfold densitySum reducedSection
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun b _ => by unfold f; ring)

private lemma density_log {d : ℕ} (hd : 0 < d) (hf : finrank ℝ (P.c.V P.mult) = d)
    (hm : ∀ i, 2 ≤ P.mult i)
    (H : (b : ℕ) → (hb : b ≤ P.c.n) → Finset (P.c.pre b hb).Comp → ℝ)
    (hsum : ∑ S ∈ Finset.univ.filter (fun S : Finset P.c.Comp => S.Nonempty ∧ S ≠ Finset.univ),
        vball (P.c.dS P.mult S) / (((d : ℝ) * vball d) ^ ((P.c.dS P.mult S : ℝ) / d) *
          Real.exp (P.densitySum H S / 2)) ≤ 1 / (d : ℝ) ^ 3)
    (S : Finset P.c.Comp) (hne : S.Nonempty) (hnu : S ≠ Finset.univ) :
    (P.c.dS P.mult S : ℝ) * Real.log (d / (P.c.dS P.mult S : ℝ)) ≤
      P.densitySum H S + 7 * Real.log d + 4 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hj : 2 ≤ P.c.dS P.mult S := by
    obtain ⟨i, hi⟩ := hne
    apply le_trans _ (Finset.single_le_sum (f := fun i => P.c.adim i * P.mult i)
      (fun _ _ => Nat.zero_le _) hi)
    exact (hm i).trans (Nat.le_mul_of_pos_left _ (AvgAux.adim_pos P.c i))
  have hjd : P.c.dS P.mult S ≤ d := by
    rw [← hf, Config.finrank_V]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  apply section_log_bound hj hjd
  apply le_trans _ (hsum.trans (div_le_one_of_le₀ (one_le_pow₀ hd1) (by positivity)))
  refine Finset.single_le_sum (f := fun A : Finset P.c.Comp =>
    vball (P.c.dS P.mult A) / (((d : ℝ) * vball d) ^ ((P.c.dS P.mult A : ℝ) / d) *
      Real.exp (P.densitySum H A / 2))) ?_ (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne, hnu⟩)
  intro A _
  have h1 := vball_pos d
  have h2 := vball_pos (P.c.dS P.mult A)
  positivity

set_option maxHeartbeats 800000 in
theorem eventual_sections (c e : ℝ) (hc : 0 < c) (he : 0 < e) :
    ∀ᶠ d : ℕ in atTop, ∀ P : PX, P.Good d → e ≤ P.eps → P.CX ≤ 1 →
    finrank ℝ (P.c.V P.mult) = d → (∀ I, 1 ≤ P.u I) → (∀ i, 2 ≤ P.mult i) →
    3 ≤ P.T → P.T ^ 4 ≤ P.Q → P.Q ^ 8 / 6 ≤ P.R P.c.n → 36 ≤ c * P.L →
    ∀ H : (b : ℕ) → (hb : b ≤ P.c.n) → Finset (P.c.pre b hb).Comp → ℝ,
    (∀ (b : ℕ) (hb : b ≤ P.c.n), 1 ≤ b → ∀ S : Finset (P.c.pre b hb).Comp,
      ((P.c.pre b hb).dS (P.multPre b hb) S : ℝ) *
          Real.log (P.Cb b hb / (P.c.pre b hb).dS (P.multPre b hb) S) +
        c * P.L / P.Q * min ((P.c.pre b hb).dS (P.multPre b hb) S : ℝ)
          (P.Cb b hb - (P.c.pre b hb).dS (P.multPre b hb) S) ≤ H b hb S) →
    ∀ S : Finset P.c.Comp, S.Nonempty → S ≠ Finset.univ →
      (P.c.dS P.mult S : ℝ) * Real.log (d / (P.c.dS P.mult S : ℝ)) +
        P.Q ^ 7 * min (S.card : ℝ) (Sᶜ.card : ℝ) ≤ P.densitySum H S := by
  obtain ⟨d₀, hsum⟩ := proper_sum_le (c / 2) e 1 (by positivity) he
  filter_upwards [eventually_ge_atTop d₀, eventually_gt_atTop 0] with d hd hd0
  intro P hg hep hCX hfin hu hm hT hQ hR hL H hH S hne hnu
  have hsum' := hsum d hd P hg hep hCX hfin hu (P.reducedSection H c) (by
    intro b hb hb1 A
    unfold reducedSection sectionMin sectionSize
    rw [le_sub_iff_add_le]
    convert! hH b hb hb1 A using 1
    ring)
  have hlog := P.density_log hd0 hfin hm (P.reducedSection H c) hsum' S hne hnu
  rw [← hg.1] at hlog
  have hgap := P.density_difference H c hT hQ hR hL (PrimesX6Aux.PXc.goodFacts hg).hn hu S hne hnu
  linarith

end SpherePack.X.PX
