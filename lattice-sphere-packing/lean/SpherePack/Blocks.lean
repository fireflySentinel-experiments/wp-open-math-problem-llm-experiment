module

public import SpherePack.Averaging

@[expose] public section

open Module Matrix MeasureTheory Real Filter
noncomputable section
namespace SpherePack

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {G : Type} [CommGroup G] {ι : Type} [Fintype ι] [DecidableEq ι]

structure Blocks (act : G →* (V ≃ₗᵢ[ℝ] V)) (Γ : Submodule ℤ V) (ι : Type) where
  a : ι → ℕ
  r : ι → ℕ
  apos : ∀ i, 0 < a i
  mult : ∀ i, 2 ≤ r i
  e : V ≃ₗ[ℝ] ((i : ι) → Fin (r i) → Fin (a i) → ℝ)
  z : Γ →+ ((i : ι) → Fin (r i) → Fin (a i) → ℤ)
  integral : ∀ x : Γ, ∀ i k j, e x i k j = (z x i k j : ℝ)
  index : ℕ
  index_pos : 0 < index
  contains : ∀ y : (i : ι) → Fin (r i) → Fin (a i) → ℤ, ∃ x : Γ, z x = (index : ℤ) • y
  A : ∀ i, G →* Matrix (Fin (a i)) (Fin (a i)) ℤ
  invariant : ∀ g, ∀ x ∈ Γ, act g x ∈ Γ
  equivariant : ∀ g x i k, e (act g x) i k = ((A i g).map Int.cast) *ᵥ (e x i k)
  irreducible : ∀ i, ∀ x : Fin (a i) → ℤ, x ≠ 0 → ∃ g : Fin (a i) → G,
    (Matrix.of fun j k => ((A i (g j)) *ᵥ x) k).det ≠ 0

namespace Blocks

variable {act : G →* (V ≃ₗᵢ[ℝ] V)} {Γ : Submodule ℤ V} (b : Blocks act Γ ι)

def part (S : Finset ι) : Submodule ℝ V where
  carrier := {x | ∀ i ∉ S, b.e x i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi
    simp [hx i hi, hy i hi]
  smul_mem' := by
    intro c x hx i hi
    simp [hx i hi]

def supp (x : V) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => b.e x i ≠ 0

def full : Set V := {x | b.supp x = Finset.univ}

def sec (S : Finset ι) : Submodule ℤ (b.part S) :=
  Γ.comap ((b.part S).subtype.restrictScalars ℤ)

def vol [MeasurableSpace V] [BorelSpace V] (S : Finset ι) : ℝ := ZLattice.covolume (b.sec S)

def lam (p : ℕ) (i : ι) : ℝ := (p : ℝ) ^ (-(1 : ℝ) / (b.a i * b.r i : ℝ))

end Blocks
end SpherePack
