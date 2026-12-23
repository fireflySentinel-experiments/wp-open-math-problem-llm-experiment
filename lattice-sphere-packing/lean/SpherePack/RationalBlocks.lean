module

public import Mathlib

@[expose] public section

open Module
noncomputable section
namespace SpherePack

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Type} [CommGroup G] {ι : Type} [DecidableEq ι]

structure RationalBlocks (act : G →* (V ≃ₗᵢ[ℝ] V)) (Γ : Submodule ℤ V)
    (ι : Type) [DecidableEq ι] where
  a : ι → ℕ
  r : ι → ℕ
  apos : ∀ i, 0 < a i
  mult : ∀ i, 2 ≤ r i
  e : V ≃ₗ[ℝ] ((i : ι) → Fin (r i) → Fin (a i) → ℝ)
  ρ : ∀ i, G →* Module.End ℝ (Fin (a i) → ℝ)
  invariant : ∀ g, ∀ x ∈ Γ, act g x ∈ Γ
  equivariant : ∀ g x i k, e (act g x) i k = ρ i g (e x i k)
  rational : ∀ x ∈ Γ, ∀ i (k l : Fin (r i)), ∃ n : ℕ, 0 < n ∧
    n • e.symm (Pi.single i (Pi.single l (e x i k))) ∈ Γ
  irreducible : ∀ i (y : Fin (a i) → ℝ), y ≠ 0 →
    (∃ k : Fin (r i), e.symm (Pi.single i (Pi.single k y)) ∈ Γ) →
    Submodule.span ℝ (Set.range fun g => ρ i g y) = ⊤

namespace RationalBlocks

variable {act : G →* (V ≃ₗᵢ[ℝ] V)} {Γ : Submodule ℤ V} (b : RationalBlocks act Γ ι)

def part (S : Finset ι) : Submodule ℝ V where
  carrier := {x | ∀ i ∉ S, b.e x i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi
    simp [hx i hi, hy i hi]
  smul_mem' := by
    intro c x hx i hi
    simp [hx i hi]

def vol [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (S : Finset ι) : ℝ :=
  ZLattice.covolume (Γ.comap ((b.part S).subtype.restrictScalars ℤ))

end RationalBlocks
end SpherePack
