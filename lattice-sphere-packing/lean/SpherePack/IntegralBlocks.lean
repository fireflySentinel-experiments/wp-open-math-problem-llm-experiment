module

public import SpherePack.RationalBlocks
public import SpherePack.Blocks

@[expose] public section

open Module Submodule Matrix
noncomputable section
namespace SpherePack.RationalBlocks

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Type} [CommGroup G] {ι : Type} [DecidableEq ι]
  {act : G →* (V ≃ₗᵢ[ℝ] V)} {Γ : Submodule ℤ V} (b : RationalBlocks act Γ ι)

def embed (i : ι) (k : Fin (b.r i)) : (Fin (b.a i) → ℝ) →ₗ[ℝ] V :=
  b.e.symm.toLinearMap ∘ₗ (LinearMap.single ℝ (fun j => Fin (b.r j) → Fin (b.a j) → ℝ) i) ∘ₗ
    LinearMap.single ℝ (fun _ : Fin (b.r i) => Fin (b.a i) → ℝ) k

def common (i : ι) : Submodule ℤ (Fin (b.a i) → ℝ) where
  carrier := {y | ∀ k, b.embed i k y ∈ Γ}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy k
    rw [map_add]
    exact Γ.add_mem (hx k) (hy k)
  smul_mem' := by
    intro a x hx k
    rw [map_zsmul]
    exact Γ.smul_mem a (hx k)

lemma act_embed (i : ι) (k : Fin (b.r i)) (g : G) (y : Fin (b.a i) → ℝ) :
    b.embed i k (b.ρ i g y) = act g (b.embed i k y) := by
  apply b.e.injective
  funext j l
  rw [b.equivariant]
  by_cases h : j = i
  · subst j
    by_cases hl : l = k <;> simp [embed, hl]
  · simp [embed, h]

lemma stable (i : ι) (g : G) (y : Fin (b.a i) → ℝ) (hy : y ∈ b.common i) :
    b.ρ i g y ∈ b.common i := by
  intro k
  rw [b.act_embed]
  exact b.invariant g _ (hy k)

variable [FiniteDimensional ℝ V] [Fintype ι] [DiscreteTopology Γ]

instance discrete (i : ι) : DiscreteTopology (b.common i) := by
  let k : Fin (b.r i) := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (b.mult i)⟩
  let f : b.common i → Γ := fun x => ⟨b.embed i k x, x.property k⟩
  have hc : Continuous f :=
    ((b.embed i k).continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
  have hf : Function.Injective f := by
    intro x y h
    have he := congrArg (fun v : Γ => b.e v i k) h
    exact Subtype.ext (by simpa [f, embed] using he)
  exact DiscreteTopology.of_continuous_injective hc hf

lemma denominator :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ Γ, ∀ i k, N • b.e x i k ∈ b.common i := by
  classical
  let B := Module.Free.chooseBasis ℤ Γ
  let J := Module.Free.ChooseBasisIndex ℤ Γ
  let I := (i : ι) × Fin (b.r i) × Fin (b.r i) × J
  choose n hn h using fun t : I =>
    b.rational (B t.2.2.2) (B t.2.2.2).property t.1 t.2.1 t.2.2.1
  let N := ∏ t, n t
  refine ⟨N, Finset.prod_pos (fun t _ => hn t), ?_⟩
  intro x hx i k l
  have hB (j : J) : b.embed i l (N • b.e (B j) i k) ∈ Γ := by
    let t : I := ⟨i,k,l,j⟩
    obtain ⟨m, hm⟩ : n t ∣ N := Finset.dvd_prod_of_mem n (Finset.mem_univ t)
    rw [map_nsmul, hm, mul_comm, mul_smul]
    exact Γ.toAddSubgroup.nsmul_mem (h t) m
  have he : x = ∑ j, B.repr ⟨x,hx⟩ j • (B j : V) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using (congrArg (fun y : Γ => (y : V)) (B.sum_repr ⟨x,hx⟩)).symm
  rw [he, map_sum, Finset.sum_apply, Finset.sum_apply, Finset.smul_sum, map_sum]
  refine Γ.sum_mem fun j _ => ?_
  rw [map_zsmul, Pi.smul_apply, Pi.smul_apply, smul_comm, map_zsmul]
  exact Γ.smul_mem _ (hB j)

instance lattice [IsZLattice ℝ Γ] (i : ι) : IsZLattice ℝ (b.common i) := by
  obtain ⟨N, hN, h⟩ := b.denominator
  let k : Fin (b.r i) := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (b.mult i)⟩
  let F : V →ₗ[ℝ] (Fin (b.a i) → ℝ) := LinearMap.proj k ∘ₗ LinearMap.proj i ∘ₗ b.e.toLinearMap
  let P := Submodule.span ℝ (b.common i : Set (Fin (b.a i) → ℝ))
  have hP : (⊤ : Submodule ℝ V) ≤ P.comap F := by
    rw [← IsZLattice.span_top (K := ℝ) (L := Γ), Submodule.span_le]
    intro x hx
    apply (P.smul_mem_iff (Nat.cast_ne_zero.mpr hN.ne' : (N : ℝ) ≠ 0)).mp
    rw [Nat.cast_smul_eq_nsmul]
    exact Submodule.subset_span (h x hx i k)
  refine ⟨Submodule.eq_top_iff'.mpr fun y => ?_⟩
  have hm : F (b.embed i k y) ∈ P := hP (Submodule.mem_top)
  simpa [F, embed] using hm

end SpherePack.RationalBlocks
