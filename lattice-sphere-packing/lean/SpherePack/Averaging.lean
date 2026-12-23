module

public import SpherePack.Defs

@[expose] public section

open MeasureTheory Real Module Metric
noncomputable section
namespace SpherePack

def AveragingBound {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (G : Type) [Group G] (act : G →* (V ≃ₗᵢ[ℝ] V))
    (full : Set V) (B : ℝ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (Wsub : A → Submodule ℝ V) (D : A → ℝ),
    (∀ α, 0 < D α) ∧ (∀ α, 0 < finrank ℝ (Wsub α)) ∧
    (∑ α, vball (finrank ℝ (Wsub α)) / D α ≤ B) ∧
    ∀ ρ ε : ℝ, 0 < ρ → 0 < ε → ∀ K : NNReal,
      ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (L : Ω → Submodule ℤ V),
        (∀ ω, ∃ (_ : DiscreteTopology (L ω)), IsZLattice ℝ (L ω)) ∧
        (∀ ω, ZLattice.covolume (L ω) = finrank ℝ V * vball (finrank ℝ V)) ∧
        (∀ ω (g : G), ∀ v ∈ L ω, act g v ∈ L ω) ∧
        ∀ φ : V → ℝ, (∀ v, 0 ≤ φ v) → LipschitzWith K φ → (∀ v, ρ < ‖v‖ → φ v = 0) →
          (∑ ω, ∑ᶠ v ∈ (L ω : Set V) ∩ full, φ v) ≤
            Fintype.card Ω * ((∫ x, φ x) / (finrank ℝ V * vball (finrank ℝ V)) + ε) ∧
          (∑ ω, ∑ᶠ v ∈ (L ω : Set V) ∩ {v | v ≠ 0 ∧ v ∉ full}, φ v) ≤
            Fintype.card Ω * ((∑ α, (∫ x : Wsub α, φ x) / D α) + ε)

end SpherePack
