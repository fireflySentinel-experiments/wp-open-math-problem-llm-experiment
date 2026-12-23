module

public import SpherePack.SPLem2

@[expose] public section

open Real
noncomputable section
namespace SpherePack

open SPReg

private theorem log_le_card_mul_log {P : ℝ} {r : ℕ} (hr : 0 < r) (h : 2 * (r : ℝ) ≤ P) :
    Real.log P ≤ (r : ℝ) * Real.log (P / r) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hP : 0 < P := by linarith
  have ht : r ≤ 2 ^ (r - 1) := by
    have := Nat.lt_two_pow_self (n := r - 1)
    omega
  have hpow : (r : ℝ) ≤ (P / r) ^ (r - 1) :=
    le_trans (by exact_mod_cast ht : (r : ℝ) ≤ (2 : ℝ) ^ (r - 1))
      (pow_le_pow_left₀ (by norm_num) ((le_div_iff₀ hr').mpr h) _)
  have hl := Real.log_le_log hr' hpow
  rw [Real.log_pow, Nat.cast_sub hr, Nat.cast_one, Real.log_div hP.ne' hr'.ne'] at hl
  rw [Real.log_div hP.ne' hr'.ne']
  linarith

theorem regular_minors (p k : ℕ) [Fact p.Prime] (S : Finset (SPReg.Ag p k)) (hS : SPReg.IsLineUnion p k S) :
    SPReg.HR p k S = SPReg.HR p k Sᶜ ∧ 0 ≤ SPReg.Dgap p k S ∧
    (S.Nonempty → S ≠ Finset.univ → Real.log ((p : ℝ) ^ k) ≤ SPReg.HR p k S) ∧
    (Odd p →
      (0 < S.card → (0 : SPReg.Ag p k) ∉ S → 1 / 4 ≤ SPReg.Dgap p k S) ∧
      (2 * (p : ℝ) ^ k / p ≤ S.card → (S.card : ℝ) ≤ (p : ℝ) ^ k / 2 →
        (S.card : ℝ) / 40 ≤ SPReg.Dgap p k S)) := by
  refine ⟨(HR_compl p k S hS).symm, Dgap_nonneg p k S hS, ?_, ?_⟩
  · intro hne hproper
    rcases le_total (S.card : ℝ) ((Sᶜ.card : ℕ) : ℝ) with h | h
    · rw [Lem2Aux.card_compl_real] at h
      exact (log_le_card_mul_log (Finset.card_pos.mpr hne) (by linarith)).trans
        (Lem2Aux.F1 S hS)
    · have hc : Sᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr
        (fun he => hproper ((Finset.compl_eq_empty_iff S).mp he))
      rw [← HR_compl p k S hS]
      exact (log_le_card_mul_log (Finset.card_pos.mpr hc)
        (by linarith [Lem2Aux.card_compl_real S])).trans
          (Lem2Aux.F1 Sᶜ (Lem2Aux.isLineUnion_compl hS))
  · intro hp
    have hne : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hp) (by decide)
    exact ⟨fun hn h0 => lemma1_a p k S hS (Finset.card_pos.mp hn) h0 hne,
      lemma1_b p k S hS⟩

private theorem regular_minus_nonneg {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (S : Finset (Ag p k)) (hS : IsLineUnion p k S) (h0 : (0 : Ag p k) ∉ S) :
    0 ≤ HR p k S - k * Real.log p * (S.card / ((p : ℝ) ^ k - 1)) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hE : 0 < (p : ℝ) ^ k - 1 := sub_pos.mpr (one_lt_pow₀ hp (by omega))
  rcases S.eq_empty_or_nonempty with he | hn
  · simpa [Dgap, he] using Dgap_nonneg p k S hS
  have hproper : S ≠ Finset.univ := fun he => h0 (he.symm ▸ Finset.mem_univ _)
  have h := (regular_minors p k S hS).2.2.1 hn hproper
  rw [Real.log_pow] at h
  have ht : (S.card : ℝ) / ((p : ℝ) ^ k - 1) ≤ 1 :=
    (div_le_one hE).mpr (Lem2Aux.e0_le S (by simp [h0]))
  exact sub_nonneg.mpr ((mul_le_of_le_one_right
    (mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg hp.le)) ht).trans h)

theorem regular_metric :
    (∀ (p k : ℕ) [Fact p.Prime], 1 ≤ k → ∀ η : ℝ, 0 ≤ η → η ≤ 1 / 4 →
      ∀ S : Finset (SPReg.Ag p k), SPReg.IsLineUnion p k S →
      let e : ℝ := if (0 : SPReg.Ag p k) ∈ S then 1 else 0
      let t : ℝ := (S.card - e) / ((p : ℝ) ^ k - 1)
      ((0 : SPReg.Ag p k) ∉ S → 0 ≤ SPReg.HR p k S - k * Real.log p * t) ∧
      Real.log p * ((2 * k - η) * e * (1 - t) + η * (1 - e) * t) ≤ SPReg.Hlam p k (k - η) S) ∧
    (∃ p₀ : ℕ, ∀ (p k : ℕ) [Fact p.Prime], p₀ ≤ p → 16 ≤ k →
      (k : ℝ) ≤ (p : ℝ) ^ ((2 : ℝ) / 3) →
      ∀ S : Finset (SPReg.Ag p k), SPReg.IsLineUnion p k S →
      let e : ℝ := if (0 : SPReg.Ag p k) ∈ S then 1 else 0
      let E := (p : ℝ) ^ k - 1
      let t := (S.card - e) / E
      ((0 : SPReg.Ag p k) ∉ S → E * (t * Real.log (1 / t)) ≤ SPReg.HR p k S - k * Real.log p * t) ∧
      E * (t * Real.log (1 / t)) +
        Real.log p * ((k + 1 / 4) * e * (1 - t) + 1 / 4 * (1 - e) * t + 1 / 8 * t * (1 - t)) ≤
        SPReg.Hlam p k (k - 1 / 2) S) := by
  constructor
  · intro p k _ hk η _ _ S hS
    dsimp only [Hlam]
    by_cases h0 : (0 : Ag p k) ∈ S
    · refine ⟨fun hn => (hn h0).elim, ?_⟩
      have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
      have hE : 0 < (p : ℝ) ^ k - 1 := sub_pos.mpr (one_lt_pow₀ hp (by omega))
      have ht : ((p : ℝ) ^ k - S.card) / ((p : ℝ) ^ k - 1) =
          1 - ((S.card : ℝ) - 1) / ((p : ℝ) ^ k - 1) := by
        field_simp
        ring
      have h := regular_minus_nonneg hk Sᶜ (Lem2Aux.isLineUnion_compl hS) (by simp [h0])
      rw [HR_compl p k S hS, Lem2Aux.card_compl_real, ht] at h
      rw [ite_eq_left h0]
      linarith only [h]
    · have h := regular_minus_nonneg hk S hS h0
      rw [ite_eq_right h0, sub_zero]
      exact ⟨fun _ => h, by linarith only [h]⟩
  · obtain ⟨p₀, h⟩ := lemma2_explicit
    refine ⟨p₀, fun p k _ hp hk hkp S hS => ?_⟩
    obtain ⟨hreg, hminus, _⟩ := h p hp k hk hkp
    refine ⟨fun h0 => ?_, hreg S hS⟩
    simpa only [ite_eq_right h0, sub_zero] using hminus S hS h0

end SpherePack
