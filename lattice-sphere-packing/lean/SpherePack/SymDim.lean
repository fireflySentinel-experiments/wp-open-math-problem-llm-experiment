module

public import SpherePack.RatBlocksOf
public import SpherePack.Symmetric
public import SpherePack.General

@[expose] public section

open MeasureTheory Module Matrix
noncomputable section
namespace SpherePack

theorem sym_dim (ε : ℝ) (hε : 0 < ε) : ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ {G : Type} [CommGroup G] [Fintype G] (A : G →* Matrix.orthogonalGroup (Fin d) ℝ)
      (Λ : Submodule ℤ (RE d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ],
    ZLattice.covolume Λ = 1 → Odd (Fintype.card G) → Fintype.card G < d →
    Function.Injective A → PreservesLattice A Λ → MultiplicityAtLeastTwo A Λ →
    (d : ℝ) ^ ((19 : ℝ) / 10) ≤ (finrank ℝ (Q0 A) : ℝ) →
    SectionCriterion A Λ (20 * Real.log d) →
    (1 - ε) * (Fintype.card G : ℝ) * (finrank ℝ (Q0 A) : ℝ) / Real.exp 1 ≤
      (2 : ℝ) ^ d * latticeDensity d := by
  obtain ⟨d₀, hd₀⟩ := symmetric_bound ε hε
  refine ⟨d₀, fun d hd G _ _ A Λ _ _ hcov hodd hcard hinj hP hmult hq hsec => ?_⟩
  obtain ⟨D⟩ := RatDecomp.nonempty A Λ hP
  have hr : ∀ i, 2 ≤ D.r i := RatDecomp.two_le_r A Λ D hmult
  have hfr : finrank ℝ (RE d) = d := by simp
  have hq' : (finrank ℝ (RE d) : ℝ) ^ ((19 : ℝ) / 10) ≤
      finrank ℝ (Blocks.commutingForms (actOf A)) := by
    rw [hfr, ← finrank_Q0_eq]
    exact hq
  have hsec' := D.section_translate hr (20 * Real.log d) hsec
  have := hd₀ (V := RE d) (by rw [hfr]; exact hd) (actOf A) hodd (actOf_injective A hinj)
    (by rw [hfr]; exact hcard.le) Λ hcov (D.toBlocks hr) hq'
    (by simpa only [hfr] using hsec')
  rw [hfr, ← finrank_Q0_eq] at this
  exact this

end SpherePack
