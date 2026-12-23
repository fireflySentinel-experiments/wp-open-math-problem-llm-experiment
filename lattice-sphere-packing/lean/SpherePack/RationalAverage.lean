module

public import SpherePack.BlockAverage
public import SpherePack.BlockReduction
public import SpherePack.RiemannCriterion

@[expose] public section

open Module MeasureTheory Filter Topology
noncomputable section
namespace SpherePack.RationalBlocks

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {G : Type} [CommGroup G] [Fintype G]
  {ι : Type} [Fintype ι] [DecidableEq ι] {act : G →* (V ≃ₗᵢ[ℝ] V)} {Γ : Submodule ℤ V}
  (b : RationalBlocks act Γ ι)

def supp (x : V) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => b.e x i ≠ 0

theorem average [DiscreteTopology Γ] [IsZLattice ℝ Γ] :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, Fintype (Ω n)) (_ : ∀ n, Nonempty (Ω n))
      (L : ∀ n, Ω n → Submodule ℤ V),
      (∀ n ω, ∃ _ : DiscreteTopology (L n ω), IsZLattice ℝ (L n ω)) ∧
      (∀ n ω (g : G), ∀ v ∈ L n ω, act g v ∈ L n ω) ∧
      (∀ n ω S, ZLattice.covolume ((L n ω).comap ((b.part S).subtype.restrictScalars ℤ)) = b.vol S) ∧
      ∀ S : Finset ι, S.Nonempty → ∀ φ : b.part S → ℝ,
        Bornology.IsBounded (Set.range φ) → HasCompactSupport φ → RiemannIntegrable φ →
        Tendsto (fun n => (∑ ω, ∑ᶠ x ∈ {x : b.part S | (x : V) ∈ L n ω ∧ b.supp x = S}, φ x) /
          Fintype.card (Ω n)) atTop (𝓝 ((∫ x, φ x) / b.vol S)) := by
  classical
  obtain ⟨B, hp⟩ := b.integral_model
  have hs : b.supp = B.supp := by
    funext x
    ext i
    have hb : x ∈ b.part (Finset.univ.erase i) ↔ b.e x i = 0 := by
      change (∀ j ∉ Finset.univ.erase i, b.e x j = 0) ↔ _
      simp
    have hB : x ∈ B.part (Finset.univ.erase i) ↔ B.e x i = 0 := by
      change (∀ j ∉ Finset.univ.erase i, B.e x j = 0) ↔ _
      simp
    rw [hp] at hB
    simp only [supp, Blocks.supp, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      ← hb, ← hB]
  obtain ⟨Ω, hΩ, hn, L, hl, hg, hv, havg⟩ := B.average
  refine ⟨Ω, hΩ, hn, L, hl, hg, ?_, ?_⟩
  · intro n ω S
    let D (Λ : Submodule ℤ V) (W : Submodule ℝ V) :=
      ZLattice.covolume (Λ.comap (W.subtype.restrictScalars ℤ))
    change D (L n ω) (b.part S) = D Γ (b.part S)
    rw [← hp]
    exact hv n ω S
  · intro S hS
    rw [hs]
    let P (W : Submodule ℝ V) := ∀ φ : W → ℝ,
      Bornology.IsBounded (Set.range φ) → HasCompactSupport φ → RiemannIntegrable φ →
      Tendsto (fun n => (∑ ω, ∑ᶠ x ∈ {x : W | (x : V) ∈ L n ω ∧ B.supp x = S}, φ x) /
        Fintype.card (Ω n)) atTop
        (𝓝 ((∫ x, φ x) / ZLattice.covolume (Γ.comap (W.subtype.restrictScalars ℤ))))
    change P (b.part S)
    rw [← hp]
    intro φ hb hc hr
    exact havg S hS φ hb hc hr.ae_continuousAt

end SpherePack.RationalBlocks
