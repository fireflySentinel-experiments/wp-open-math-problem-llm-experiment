module

public import SpherePack.Blocks

@[expose] public section

open Module
noncomputable section
namespace SpherePack.Blocks

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Type} [CommGroup G] {ι : Type} [Fintype ι] [DecidableEq ι]
  {act : G →* (V ≃ₗᵢ[ℝ] V)} {Γ : Submodule ℤ V} (b : Blocks act Γ ι)

instance secDiscrete [DiscreteTopology Γ] (S : Finset ι) : DiscreteTopology (b.sec S) :=
  DiscreteTopology.preimage_of_continuous_injective (Γ : Set V) continuous_subtype_val
    Subtype.val_injective

def sectionCoordinates (S : Finset ι) :
    b.part S ≃ₗ[ℝ] (((i : S) × Fin (b.r i) × Fin (b.a i)) → ℝ) where
  toFun x w := b.e x w.1 w.2.1 w.2.2
  invFun y := ⟨b.e.symm (fun i k j => if hi : i ∈ S then y ⟨⟨i, hi⟩, k, j⟩ else 0), by
    intro i hi
    simp [hi]
    rfl⟩
  left_inv x := by
    apply Subtype.ext
    apply b.e.injective
    rw [LinearEquiv.apply_symm_apply]
    funext i k j
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, x.property i hi]
  right_inv y := by
    funext w
    simp [w.1.property]
  map_add' x y := by ext w; simp
  map_smul' c x := by ext w; simp

theorem sections [DiscreteTopology Γ] :
    (Fintype.card ι ≤ finrank ℝ V) ∧
    (∀ S : Finset ι, S.Nonempty → 2 ≤ finrank ℝ (b.part S)) ∧
    (∀ S : Finset ι, DiscreteTopology (b.sec S)) ∧
    (∀ S : Finset ι, IsZLattice ℝ (b.sec S)) := by
  refine ⟨?_, ?_, fun S => inferInstance, ?_⟩
  · rw [b.e.finrank_eq, Module.finrank_pi_fintype, ← Finset.card_univ, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_pi, Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_pos (lt_of_lt_of_le (by decide : 0 < 2) (b.mult i)) (b.apos i)
  · rintro S ⟨i, hi⟩
    rw [(b.sectionCoordinates S).finrank_eq, Module.finrank_pi, Fintype.card_sigma]
    refine le_trans (b.mult i) (le_trans ?_ (Finset.single_le_sum
      (f := fun t : S => Fintype.card (Fin (b.r t) × Fin (b.a t)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨i, hi⟩ : S))))
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_right _ (b.apos i)
  · intro S
    refine ⟨?_⟩
    let I := (i : S) × Fin (b.r i) × Fin (b.a i)
    let f := b.sectionCoordinates S
    let P := Submodule.span ℝ (b.sec S : Set (b.part S))
    have hu : ∀ y : I → ℤ, f.symm (fun w => (y w : ℝ)) ∈ P := by
      intro y
      obtain ⟨x, hx⟩ := b.contains (fun i k j =>
        if hi : i ∈ S then y ⟨⟨i, hi⟩, k, j⟩ else 0)
      have hn : (b.index : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b.index_pos.ne'
      apply (P.smul_mem_iff hn).mp
      apply Submodule.subset_span
      change (b.index : ℝ) • (f.symm (fun w => (y w : ℝ)) : V) ∈ Γ
      convert x.property using 1
      apply b.e.injective
      funext i k j
      rw [map_smul, b.integral, hx]
      by_cases hi : i ∈ S <;> simp [f, sectionCoordinates, hi]
    rw [Submodule.eq_top_iff']
    intro x
    have hsum : x = ∑ w : I, f x w • f.symm (Pi.single w 1) := by
      apply f.injective
      rw [map_sum]
      simpa [map_smul, ← Pi.single_smul] using (Finset.univ_sum_single (f x)).symm
    rw [hsum]
    refine P.sum_mem fun w _ => P.smul_mem _ ?_
    convert hu (Pi.single w 1) using 2
    funext v
    simp [Pi.single_apply]

end SpherePack.Blocks
