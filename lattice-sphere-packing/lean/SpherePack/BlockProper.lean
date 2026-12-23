module

public import SpherePack.AsyReal

@[expose] public section

namespace SpherePack.Blocks

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem proper_bound {d : ℕ} (hd : 100 ≤ d)
    (hc : Fintype.card ι ≤ d) (j : Finset ι → ℕ) (D : Finset ι → ℝ)
    (hj : ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ → 2 ≤ j S ∧ j S ≤ d)
    (hD : ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ → 0 < D S)
    (hsec : ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ →
      (j S : ℝ) * Real.log (d / (j S : ℝ)) + 20 * Real.log d * min (S.card : ℝ) (Sᶜ.card : ℝ) ≤
        2 * (Real.log (D S) - (j S / (d : ℝ)) * Real.log (d * vball d))) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.Nonempty ∧ S ≠ Finset.univ),
      vball (j S) / D S ≤ 1 / (d : ℝ) ^ 3 := by
  have hd' : (100 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := by linarith
  have hd1 : 1 ≤ (d : ℝ) := by linarith
  have hlog : 1 ≤ Real.log d := (Real.le_log_iff_exp_le hd0).mpr (by linarith [Real.exp_one_lt_d9])
  let q (S : Finset ι) := min (S.card : ℝ) (Sᶜ.card : ℝ)
  have hterm : ∀ S ∈ Finset.univ.filter (fun S : Finset ι => S.Nonempty ∧ S ≠ Finset.univ),
      vball (j S) / D S ≤ Real.exp (-(5 * Real.log d) * q S) := by
    intro S hS
    obtain ⟨hne, hnu⟩ := (Finset.mem_filter.mp hS).2
    have hcomp : Sᶜ.Nonempty := by
      rwa [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
    have hq : 1 ≤ q S := le_min (by exact_mod_cast Nat.succ_le_of_lt hne.card_pos)
      (by exact_mod_cast Nat.succ_le_of_lt hcomp.card_pos)
    have hlogq := le_mul_of_one_le_right (show 0 ≤ Real.log d by linarith) hq
    obtain ⟨hj2, hjd⟩ := hj S hne hnu
    have hv := AsyAux.vball_part (j S) d hj2 hjd
    have hs := hsec S hne hnu
    rw [← Real.exp_log (AsyAux.vball_pos (j S)), ← Real.exp_log (hD S hne hnu), ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    unfold q at *
    linarith
  have hexp : Real.exp (-(5 * Real.log d)) = ((d : ℝ) ^ 5)⁻¹ := by
    rw [Real.exp_neg, ← Real.exp_log (pow_pos hd0 5), Real.log_pow]
    norm_num
  have hcard : (Fintype.card ι : ℝ) ≤ d := by exact_mod_cast hc
  have hN : (Fintype.card ι : ℝ) * Real.exp (-(5 * Real.log d)) ≤ 1 := by
    rw [hexp, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact hcard.trans (le_self_pow₀ hd1 (by decide))
  refine (Finset.sum_le_sum hterm).trans
    ((AsyAux.sum_filter_exp_le _ q (fun _ _ _ => le_rfl) (by linarith) hN).trans ?_)
  rw [hexp, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 4 * (d : ℝ) * (d : ℝ) ^ 3 := by gcongr
    _ = 4 * (d : ℝ) ^ 4 := by ring
    _ ≤ (d : ℝ) * (d : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 1 * (d : ℝ) ^ 5 := by ring

end SpherePack.Blocks
