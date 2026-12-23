module

public import Challenge.Packing
public import Challenge.ParamsX
public import Challenge.Rational

@[expose] public section

open MeasureTheory Module Real Metric Filter Topology Asymptotics
noncomputable section
namespace SpherePack

theorem main : ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ENNReal.ofReal (latticeDensity d) ≤ packingDensity d ∧
    ((2 : ℝ) ^ d)⁻¹ * (d : ℝ) ^ 3 * Real.exp (-X.Cstar * X.Rd d) ≤ latticeDensity d := by
  sorry

theorem refined : ∃ E : ℝ → ℝ, E =O[atTop] (fun H : ℝ => 1 / H) ∧
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ENNReal.ofReal (latticeDensity d) ≤ packingDensity d ∧
    ((2 : ℝ) ^ d)⁻¹ * (d : ℝ) ^ 3 *
      Real.exp (-X.Cstar * X.Rd d *
        (1 - 76 / 273 * Real.log (X.Hd d) / X.Hd d +
          32 / 91 * Real.log (Real.log (X.Hd d)) / X.Hd d + E (X.Hd d))) ≤ latticeDensity d := by
  sorry

theorem sym (D : Set ℕ) (hD : D.Infinite) (Λ : (d : D) → Submodule ℤ (RE d))
    (G : D → Type) [∀ d, CommGroup (G d)] [∀ d, Fintype (G d)]
    (A : (d : D) → G d →* Matrix.orthogonalGroup (Fin d) ℝ)
    (hΛ : ∀ d, ∃ _ : DiscreteTopology (Λ d), IsZLattice ℝ (Λ d) ∧ ZLattice.covolume (Λ d) = 1)
    (hG : ∀ d, Odd (Fintype.card (G d)) ∧ Fintype.card (G d) < d ∧
      Function.Injective (A d) ∧ PreservesLattice (A d) (Λ d) ∧ MultiplicityAtLeastTwo (A d) (Λ d))
    (hM : ∃ ε : D → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ d, (Fintype.card (G d) : ℝ) = ((d : ℕ) : ℝ) ^ (1 - ε d))
    (hq : ∃ ε : D → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ d, (finrank ℝ (Q0 (A d)) : ℝ) = ((d : ℕ) : ℝ) ^ (2 - ε d))
    (hτ : ∃ τ : D → ℝ, Tendsto (fun d : D => τ d / Real.log (d : ℕ)) atTop atTop ∧
      ∀ d, SectionCriterion (A d) (Λ d) (τ d)) :
    ∃ ε : D → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ d : D,
      (1 - ε d) * ((Fintype.card (G d) : ℝ) * (finrank ℝ (Q0 (A d)) : ℝ) / Real.exp 1) ≤
        (2 : ℝ) ^ (d : ℕ) * latticeDensity d := by
  sorry

theorem construction : ∃ (τ : ℕ → ℝ) (M m : ℕ → ℕ),
    Tendsto (fun d : ℕ => τ d / Real.log d) atTop atTop ∧
    (fun d : ℕ => Real.log ((d : ℝ) / M d)) =o[atTop] X.Rd ∧
    (fun d : ℕ => Real.log ((d : ℝ) / m d)) =O[atTop] X.Rd ∧
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∃ (G : Type) (_ : CommGroup G) (_ : Fintype G) (A : G →* Matrix.orthogonalGroup (Fin d) ℝ)
        (Λ : Submodule ℤ (RE d)),
        (∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ ∧ ZLattice.covolume Λ = 1) ∧
        Odd (Fintype.card G) ∧ Fintype.card G < d ∧ Function.Injective A ∧
        PreservesLattice A Λ ∧ MultiplicityAtLeastTwo A Λ ∧ SectionCriterion A Λ (τ d) ∧
        Fintype.card G = M d ∧ finrank ℝ (fixedSpace A) = m d := by
  sorry

end SpherePack
