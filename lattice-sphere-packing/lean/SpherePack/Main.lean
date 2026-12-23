module

public import SpherePack.MainX
public import SpherePack.General

@[expose] public section

open Filter Asymptotics
noncomputable section
namespace SpherePack

theorem main : ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ENNReal.ofReal (latticeDensity d) ≤ packingDensity d ∧
    ((2 : ℝ) ^ d)⁻¹ * (d : ℝ) ^ 3 * Real.exp (-X.Cstar * X.Rd d) ≤ latticeDensity d := by
  obtain ⟨d₀, h⟩ := X.main_explicit_clean
  refine ⟨max d₀ 1, fun d hd => ⟨latticeDensity_le_packingDensity d (by omega), ?_⟩⟩
  have h1 := h d (le_of_max_le_left hd)
  have e : ((2 : ℝ) ^ d)⁻¹ = (2 : ℝ) ^ (-(d : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have e2 : -X.Cstar * X.Rd d =
      -X.Cstar * Real.log d ^ ((2 : ℝ) / 3) * Real.log (Real.log d) ^ ((1 : ℝ) / 3) := by
    unfold X.Rd X.Hd X.Td
    ring
  rw [e, e2]
  exact h1

theorem refined : ∃ E : ℝ → ℝ, E =O[atTop] (fun H : ℝ => 1 / H) ∧
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ENNReal.ofReal (latticeDensity d) ≤ packingDensity d ∧
    ((2 : ℝ) ^ d)⁻¹ * (d : ℝ) ^ 3 *
      Real.exp (-X.Cstar * X.Rd d *
        (1 - 76 / 273 * Real.log (X.Hd d) / X.Hd d +
          32 / 91 * Real.log (Real.log (X.Hd d)) / X.Hd d + E (X.Hd d))) ≤ latticeDensity d := by
  obtain ⟨C₂, d₀, h⟩ := X.main_explicit
  refine ⟨fun H => C₂ / H, ?_, max d₀ 1, fun d hd =>
    ⟨latticeDensity_le_packingDensity d (by omega), ?_⟩⟩
  · simpa [div_eq_mul_inv] using
      (isBigO_refl (fun H : ℝ => 1 / H) atTop).const_mul_left C₂
  · have h1 := h d (le_of_max_le_left hd)
    have e : ((2 : ℝ) ^ d)⁻¹ = (2 : ℝ) ^ (-(d : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have e2 : -X.Cstar * X.Rd d *
        (1 - 76 / 273 * Real.log (X.Hd d) / X.Hd d +
          32 / 91 * Real.log (Real.log (X.Hd d)) / X.Hd d + C₂ / X.Hd d) =
      -X.Cstar * Real.log d ^ ((2 : ℝ) / 3) * Real.log (Real.log d) ^ ((1 : ℝ) / 3) *
        (1 - 76 / 273 * Real.log (Real.log (Real.log d)) / Real.log (Real.log d) +
          32 / 91 * Real.log (Real.log (Real.log (Real.log d))) / Real.log (Real.log d) +
          C₂ / Real.log (Real.log d)) := by
      unfold X.Rd X.Hd X.Td
      ring
    simp only []
    rw [e, e2]
    exact h1

end SpherePack
