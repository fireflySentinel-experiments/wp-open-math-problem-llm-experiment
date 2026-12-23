module

public import Mathlib
public import SpherePack.RationalBlocks

@[expose] public section

open Module
noncomputable section
namespace SpherePack

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {G : Type} [CommGroup G] {ι : Type} [DecidableEq ι]
  {act : G →* (V ≃ₗᵢ[ℝ] V)} {Γ : Submodule ℤ V}

def RationalBlocks.transport (b : RationalBlocks act Γ ι) (act' : G →* (W ≃ₗᵢ[ℝ] W))
    (Γ' : Submodule ℤ W) (ψ : V ≃ₗ[ℝ] W) (hact : ∀ g x, act' g (ψ x) = ψ (act g x))
    (hΓ : ∀ x, x ∈ Γ' ↔ ψ.symm x ∈ Γ) : RationalBlocks act' Γ' ι where
  a := b.a
  r := b.r
  apos := b.apos
  mult := b.mult
  e := ψ.symm.trans b.e
  ρ := b.ρ
  invariant := by
    intro g x hx
    rw [hΓ] at hx ⊢
    have : ψ.symm (act' g x) = act g (ψ.symm x) := by
      apply ψ.injective
      rw [LinearEquiv.apply_symm_apply, ← hact, LinearEquiv.apply_symm_apply]
    rw [this]
    exact b.invariant g _ hx
  equivariant := by
    intro g x i k
    have : ψ.symm (act' g x) = act g (ψ.symm x) := by
      apply ψ.injective
      rw [LinearEquiv.apply_symm_apply, ← hact, LinearEquiv.apply_symm_apply]
    change b.e (ψ.symm (act' g x)) i k = _
    rw [this, b.equivariant]
    rfl
  rational := by
    intro x hx i k l
    rw [hΓ] at hx
    obtain ⟨n, hn, h⟩ := b.rational _ hx i k l
    refine ⟨n, hn, ?_⟩
    rw [hΓ]
    have : ψ.symm (n • (ψ.symm.trans b.e).symm (Pi.single i (Pi.single l ((ψ.symm.trans b.e) x i k)))) =
        n • b.e.symm (Pi.single i (Pi.single l (b.e (ψ.symm x) i k))) := by
      simp
    rw [this]
    exact h
  irreducible := by
    intro i y hy ⟨k, hk⟩
    rw [hΓ] at hk
    refine b.irreducible i y hy ⟨k, ?_⟩
    simpa using hk

lemma RationalBlocks.transport_part (b : RationalBlocks act Γ ι) (act' : G →* (W ≃ₗᵢ[ℝ] W))
    (Γ' : Submodule ℤ W) (ψ : V ≃ₗ[ℝ] W) (hact : ∀ g x, act' g (ψ x) = ψ (act g x))
    (hΓ : ∀ x, x ∈ Γ' ↔ ψ.symm x ∈ Γ) (S : Finset ι) (x : W) :
    x ∈ (b.transport act' Γ' ψ hact hΓ).part S ↔ ψ.symm x ∈ b.part S := Iff.rfl

end SpherePack
