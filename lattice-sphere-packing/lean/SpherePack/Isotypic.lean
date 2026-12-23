module

public import Mathlib

@[expose] public section

open Module Matrix
noncomputable section
namespace SpherePack

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Type} [CommGroup G] {ι : Type}

abbrev rationalScalars (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Module ℚ E :=
  Module.compHom E (algebraMap ℚ ℝ)

attribute [local instance 10] rationalScalars

structure RationalDecomposition (act : G →* (V ≃ₗᵢ[ℝ] V)) (Γ : Submodule ℤ V) (ι : Type) where
  a : ι → ℕ
  r : ι → ℕ
  apos : ∀ i, 0 < a i
  mult : ∀ i, 2 ≤ r i
  e : (Submodule.span ℚ (Γ : Set V)) ≃ₗ[ℚ] ((i : ι) → Fin (r i) → Fin (a i) → ℚ)
  ρ : ∀ i, G →* Matrix (Fin (a i)) (Fin (a i)) ℚ
  invariant : ∀ g, ∀ x ∈ Γ, act g x ∈ Γ
  equivariant : ∀ g x (hx : x ∈ Γ) i k,
    e ⟨act g x, Submodule.subset_span (invariant g x hx)⟩ i k =
      ρ i g *ᵥ e ⟨x, Submodule.subset_span hx⟩ i k
  irreducible : ∀ i (y : Fin (a i) → ℚ), y ≠ 0 →
    Submodule.span ℚ (Set.range fun g => ρ i g *ᵥ y) = ⊤

namespace RationalDecomposition

variable {act : G →* (V ≃ₗᵢ[ℝ] V)} {Γ : Submodule ℤ V} (b : RationalDecomposition act Γ ι)

def part (S : Finset ι) : Submodule ℝ V :=
  Submodule.span ℝ (Subtype.val '' {x : Submodule.span ℚ (Γ : Set V) | ∀ i ∉ S, b.e x i = 0})

def vol [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (S : Finset ι) : ℝ :=
  ZLattice.covolume (Γ.comap ((b.part S).subtype.restrictScalars ℤ))

end RationalDecomposition
end SpherePack
