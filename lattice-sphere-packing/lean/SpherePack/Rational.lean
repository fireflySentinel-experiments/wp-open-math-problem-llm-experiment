module

public import Mathlib

@[expose] public section

open Module Matrix
noncomputable section
namespace SpherePack

abbrev RE (d : ℕ) := EuclideanSpace ℝ (Fin d)

def orthAct {d : ℕ} {G : Type} [Group G] (A : G →* Matrix.orthogonalGroup (Fin d) ℝ) (g : G) :
    RE d →ₗ[ℝ] RE d :=
  Matrix.toEuclideanLin (A g : Matrix (Fin d) (Fin d) ℝ)

def PreservesLattice {d : ℕ} {G : Type} [Group G] (A : G →* Matrix.orthogonalGroup (Fin d) ℝ)
    (Λ : Submodule ℤ (RE d)) : Prop :=
  ∀ g, ∀ x ∈ Λ, orthAct A g x ∈ Λ

def fixedSpace {d : ℕ} {G : Type} [Group G] (A : G →* Matrix.orthogonalGroup (Fin d) ℝ) :
    Submodule ℝ (RE d) :=
  ⨅ g, LinearMap.ker (orthAct A g - LinearMap.id)

def Q0 {d : ℕ} {G : Type} [Group G] (A : G →* Matrix.orthogonalGroup (Fin d) ℝ) :
    Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := {X | Xᵀ = X ∧ X.trace = 0 ∧ ∀ g, X * (A g : Matrix (Fin d) (Fin d) ℝ) =
    (A g : Matrix (Fin d) (Fin d) ℝ) * X}
  add_mem' := by
    rintro X Y ⟨hX, hX0, hXg⟩ ⟨hY, hY0, hYg⟩
    exact ⟨by simp [hX, hY], by simp [hX0, hY0], fun g => by simp [add_mul, mul_add, hXg g, hYg g]⟩
  zero_mem' := ⟨by simp, by simp, fun g => by simp⟩
  smul_mem' := by
    rintro c X ⟨hX, hX0, hXg⟩
    exact ⟨by simp [hX], by simp [hX0], fun g => by simp [hXg g]⟩

def ratSpan {d : ℕ} (Λ : Submodule ℤ (RE d)) : Submodule ℚ (RE d) :=
  Submodule.span ℚ (Λ : Set (RE d))

def IsInvariant {d : ℕ} {G : Type} [Group G] (A : G →* Matrix.orthogonalGroup (Fin d) ℝ)
    (N : Submodule ℚ (RE d)) : Prop :=
  ∀ g, ∀ x ∈ N, orthAct A g x ∈ N

def IsConstituent {d : ℕ} {G : Type} [Group G] (A : G →* Matrix.orthogonalGroup (Fin d) ℝ)
    (Λ : Submodule ℤ (RE d)) (N : Submodule ℚ (RE d)) : Prop :=
  N ≤ ratSpan Λ ∧ N ≠ ⊥ ∧ IsInvariant A N ∧
    ∀ N' : Submodule ℚ (RE d), N' ≤ N → IsInvariant A N' → N' = ⊥ ∨ N' = N

def EquivariantIso {d : ℕ} {G : Type} [Group G] (A : G →* Matrix.orthogonalGroup (Fin d) ℝ)
    (N N' : Submodule ℚ (RE d)) : Prop :=
  ∃ f : N ≃ₗ[ℚ] N', ∀ g, ∀ x y : N, orthAct A g x = y → orthAct A g (f x) = f y

def isotypic {d : ℕ} {G : Type} [Group G] (A : G →* Matrix.orthogonalGroup (Fin d) ℝ)
    (Λ : Submodule ℤ (RE d)) (N : Submodule ℚ (RE d)) : Submodule ℚ (RE d) :=
  ⨆ (N' : Submodule ℚ (RE d)) (_ : IsConstituent A Λ N' ∧ EquivariantIso A N N'), N'

def Components {d : ℕ} {G : Type} [Group G] (A : G →* Matrix.orthogonalGroup (Fin d) ℝ)
    (Λ : Submodule ℤ (RE d)) : Set (Submodule ℚ (RE d)) :=
  {U | ∃ N, IsConstituent A Λ N ∧ U = isotypic A Λ N}

def MultiplicityAtLeastTwo {d : ℕ} {G : Type} [Group G]
    (A : G →* Matrix.orthogonalGroup (Fin d) ℝ) (Λ : Submodule ℤ (RE d)) : Prop :=
  ∀ N, IsConstituent A Λ N → 2 * finrank ℚ N ≤ finrank ℚ (isotypic A Λ N)

def sumSpan {d : ℕ} (S : Set (Submodule ℚ (RE d))) : Submodule ℝ (RE d) :=
  Submodule.span ℝ (⋃ U ∈ S, (U : Set (RE d)))

def sectionCovol {d : ℕ} (Λ : Submodule ℤ (RE d)) (V : Submodule ℝ (RE d)) : ℝ :=
  ZLattice.covolume (Λ.comap (V.subtype.restrictScalars ℤ))

def SectionCriterion {d : ℕ} {G : Type} [Group G] (A : G →* Matrix.orthogonalGroup (Fin d) ℝ)
    (Λ : Submodule ℤ (RE d)) (τ : ℝ) : Prop :=
  ∀ S : Set (Submodule ℚ (RE d)), S ⊆ Components A Λ → S.Nonempty → S ≠ Components A Λ →
    (finrank ℝ (sumSpan S) : ℝ) * Real.log ((d : ℝ) / finrank ℝ (sumSpan S)) +
      τ * min (S.ncard : ℝ) ((Components A Λ \ S).ncard : ℝ) ≤
    2 * Real.log (sectionCovol Λ (sumSpan S))

end SpherePack
