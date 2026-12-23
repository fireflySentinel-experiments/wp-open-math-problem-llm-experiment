module

public import SpherePack.RatDecomp
public import SpherePack.RatExtend
public import SpherePack.SymBridge
public import SpherePack.RationalBlocks
public import SpherePack.RatBlocksOfAux

@[expose] public section

open MeasureTheory Module Matrix
noncomputable section
namespace SpherePack

variable {d : ℕ} {G : Type} [CommGroup G] [Fintype G]
  {A : G →* Matrix.orthogonalGroup (Fin d) ℝ} {Λ : Submodule ℤ (RE d)}

def RatDecomp.toBlocks [DiscreteTopology Λ] [IsZLattice ℝ Λ] {hP : PreservesLattice A Λ}
    (D : RatDecomp A Λ hP) (hr : ∀ i, 2 ≤ D.r i) :
    RationalBlocks (actOf A) Λ D.ι where
  a := D.a
  r := D.r
  apos := D.apos
  mult := hr
  e := D.ext
  ρ i := (ratEndHom (D.a i)).comp (D.ρ i)
  invariant g x hx := by
    rw [actOf_apply]
    exact hP g x hx
  equivariant g x i k := by
    rw [actOf_apply]
    exact D.ext_orthAct g x i k
  rational x hx i k l := D.rational_ext x hx i k l
  irreducible i y hy hk := D.irreducible_ext i y hy hk

omit [Fintype G] in
theorem RatDecomp.part_toBlocks [DiscreteTopology Λ] [IsZLattice ℝ Λ] {hP : PreservesLattice A Λ}
    (D : RatDecomp A Λ hP) (hr : ∀ i, 2 ≤ D.r i) (S : Finset D.ι) :
    (D.toBlocks hr).part S = sumSpan (D.comp '' (S : Set D.ι)) :=
  Submodule.ext fun x => D.mem_sumSpan_iff S x

omit [Fintype G] in
theorem RatDecomp.section_translate [DiscreteTopology Λ] [IsZLattice ℝ Λ] {hP : PreservesLattice A Λ}
    (D : RatDecomp A Λ hP) (hr : ∀ i, 2 ≤ D.r i) (τ : ℝ) (hsec : SectionCriterion A Λ τ) :
    ∀ S : Finset D.ι, S.Nonempty → S ≠ Finset.univ →
      (finrank ℝ ((D.toBlocks hr).part S) : ℝ) *
          Real.log ((finrank ℝ (RE d) : ℝ) / finrank ℝ ((D.toBlocks hr).part S)) +
        τ * min (S.card : ℝ) (Sᶜ.card : ℝ) ≤
      2 * Real.log ((D.toBlocks hr).vol S) := by
  intro S hS hS'
  have hpart := D.part_toBlocks hr S
  have hvol : (D.toBlocks hr).vol S = sectionCovol Λ (sumSpan (D.comp '' (S : Set D.ι))) := by
    have h0 : (D.toBlocks hr).vol S = sectionCovol Λ ((D.toBlocks hr).part S) := rfl
    rw [h0, hpart]
  rw [hvol, hpart]
  have hinj : Set.InjOn D.comp (S : Set D.ι) := D.comp_injective.injOn
  have hsub : D.comp '' (S : Set D.ι) ⊆ Components A Λ := by
    rintro _ ⟨i, _, rfl⟩
    rw [← D.range_comp]
    exact ⟨i, rfl⟩
  have hne : (D.comp '' (S : Set D.ι)).Nonempty := by
    obtain ⟨i, hi⟩ := hS
    exact ⟨D.comp i, i, hi, rfl⟩
  have hnall : D.comp '' (S : Set D.ι) ≠ Components A Λ := by
    intro h
    apply hS'
    refine Finset.eq_univ_of_forall fun i => ?_
    have : D.comp i ∈ D.comp '' (S : Set D.ι) := by
      rw [h, ← D.range_comp]
      exact ⟨i, rfl⟩
    obtain ⟨j, hj, hji⟩ := this
    rw [← D.comp_injective hji]
    exact hj
  have h1 := hsec _ hsub hne hnall
  have hc1 : (D.comp '' (S : Set D.ι)).ncard = S.card := by
    rw [Set.ncard_image_of_injective _ D.comp_injective, Set.ncard_coe_finset]
  have hc2 : (Components A Λ \ D.comp '' (S : Set D.ι)).ncard = Sᶜ.card := by
    have : Components A Λ \ D.comp '' (S : Set D.ι) = D.comp '' ((Sᶜ : Finset D.ι) : Set D.ι) := by
      rw [← D.range_comp, ← Set.image_univ, ← Set.image_sdiff D.comp_injective]
      congr 1
      ext i
      simp
    rw [this, Set.ncard_image_of_injective _ D.comp_injective, Set.ncard_coe_finset]
  rw [hc1, hc2] at h1
  have hd : (finrank ℝ (RE d) : ℝ) = d := by simp
  rw [hd]
  exact h1

end SpherePack
