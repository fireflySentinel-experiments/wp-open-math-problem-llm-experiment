module

public import SpherePack.PrimeEstimates
public import SpherePack.BlockDimensions

@[expose] public section

open Finset Real Filter Asymptotics

noncomputable section
namespace SpherePack.X.PX

theorem proposition_blocks :
    ∃ (A : ℕ → PX) (eps : ℝ), PrimeParameters A ∧ eps ∈ Set.Ioc (0 : ℝ) (1 / 4) ∧
      (fun d => Real.log (A d).U) =o[atTop] (fun d => (A d).K * (A d).L) ∧
      (∀ᶠ d in atTop, let P := A d
        P.eps = eps ∧ (∀ I, 0 < P.u I) ∧ (∀ I J, I ⊆ J → P.u I ≤ P.u J) ∧ P.u ∅ = P.U ∧
        ∀ (b : ℕ) (hb : b ≤ P.c.n), 1 ≤ b → P.PrefixLattice b hb) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ d in atTop, let P := A d
        (∀ (b : ℕ) (hb : b ≤ P.c.n), 1 ≤ b →
          ∃ t ∈ Set.Icc (0 : ℝ) η,
            (P.Cb b hb : ℝ) = (1 + t) * P.U * ∏ j : Fin b, P.Aj (Fin.castLE hb j)) ∧
        ∃ r : ℝ, |r| ≤ η ∧
          Real.log ((P.Cb P.c.n le_rfl : ℝ) / P.u univ) = P.F P.c.n * P.L + r := by
  obtain ⟨eps, he, he1, hB⟩ := block_parameters
  obtain ⟨A, hA, hi⟩ := choose_primes eps he he1
  refine ⟨A, eps, hA, ⟨he, by linarith⟩, ?_, ?_, ?_⟩
  · rw [isLittleO_iff]
    intro c hc
    filter_upwards [hi, hA.1.eventually_ge_atTop (32 / c)] with d h hl
    obtain ⟨-, -, -, hI, hE⟩ := h
    have hL := hI.L0
    have hK := hI.K_pos
    have hU := Real.log_nonneg (show (1 : ℝ) ≤ (A d).U by exact_mod_cast hI.regU.U1)
    simp only [Real.norm_eq_abs, abs_of_nonneg hU, abs_of_pos (mul_pos hK hL)]
    have hcl := (div_le_iff₀ hc).mp hl
    refine (log_U_le hI hE).trans ?_
    convert mul_le_mul_of_nonneg_right hcl hK.le using 1
    ring
  · filter_upwards [hi, hB] with d h hb
    obtain ⟨hg, heps, hcx, -, -⟩ := h
    obtain ⟨-, -, hu, hmon, hΛ⟩ := hb (A d) hg heps hcx
    exact ⟨heps, hu, hmon, by simp [u], hΛ⟩
  · intro η hη
    filter_upwards [hi, hB, hA.1.eventually_ge_atTop (4 / η)] with d h hb hl
    obtain ⟨hg, heps, hcx, -, -⟩ := h
    obtain ⟨hR, hS, -, -, -⟩ := hb (A d) hg heps hcx
    have hL := EntXAux.L_pos hR
    have h4 : 4 / (A d).L ≤ η := (div_le_iff₀ hL).mpr (by linarith [(div_le_iff₀ hη).mp hl])
    refine ⟨?_, ⟨_, (full_dimension_log hR hS).trans h4, by ring⟩⟩
    intro b hb _
    obtain ⟨h1, h2⟩ := dimension_ratio hR hS b hb
    have hη' := (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) hL.le).trans h4
    refine ⟨(↑((A d).Cb b hb) : ℝ) / (A d).prefixWeight b hb ∅ - 1,
      ⟨sub_nonneg.mpr h1, by linarith⟩, ?_⟩
    rw [mul_assoc, ← empty_weight]
    have hp := weight_pos hR hS b hb ∅
    field_simp
    ring

end SpherePack.X.PX
