module

public import SpherePack.IntegerModel

@[expose] public section

open Module
noncomputable section
namespace SpherePack.RationalBlocks

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Type} [CommGroup G] {ι : Type} [DecidableEq ι]
  {act : G →* (V ≃ₗᵢ[ℝ] V)} {Γ : Submodule ℤ V} (b : RationalBlocks act Γ ι)
  [FiniteDimensional ℝ V] [Fintype ι] [DiscreteTopology Γ] [IsZLattice ℝ Γ]

theorem integral_model :
    ∃ B : Blocks act Γ ι, ∀ S : Finset ι, B.part S = b.part S := by
  classical
  obtain ⟨N, hN, h⟩ := b.denominator
  choose u A hu hA hirr using b.coordinate_model
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let U := LinearEquiv.piCongrRight fun i : ι =>
    LinearEquiv.piCongrRight fun _ : Fin (b.r i) => u i
  let e := b.e.trans ((LinearEquiv.smulOfNeZero ℝ _ (N : ℝ) hN').trans U)
  have he (x : V) (i : ι) (k : Fin (b.r i)) : e x i k = u i ((N : ℝ) • b.e x i k) := rfl
  have hz (x : Γ) (i : ι) (k : Fin (b.r i)) :
      ∃ z : Fin (b.a i) → ℤ, e x i k = fun j => (z j : ℝ) := by
    rw [he, Nat.cast_smul_eq_nsmul]
    exact (hu i _).mp (h x x.property i k)
  choose z hZ using hz
  let Z : Γ →+ ((i : ι) → Fin (b.r i) → Fin (b.a i) → ℤ) :=
    { toFun := z
      map_zero' := by
        funext i k j
        apply Int.cast_injective (α := ℝ)
        have h0 := congrFun (hZ 0 i k).symm j
        simpa using h0
      map_add' := by
        intro x y
        funext i k j
        apply Int.cast_injective (α := ℝ)
        have hxy := congrFun (hZ (x+y) i k).symm j
        simpa only [Submodule.coe_add, map_add, Pi.add_apply, hZ, Int.cast_add] using hxy }
  have hcont (y : (i : ι) → Fin (b.r i) → Fin (b.a i) → ℤ) : ∃ x : Γ, Z x = (N : ℤ) • y := by
    let w := fun i k => (u i).symm (fun j => (y i k j : ℝ))
    have hw (i) (k) : w i k ∈ b.common i := (hu i _).mpr ⟨y i k, (u i).apply_symm_apply _⟩
    have hx : b.e.symm w ∈ Γ := by
      have hx : b.e.symm w = ∑ i, ∑ k, b.embed i k (w i k) := by
        apply b.e.injective
        rw [b.e.apply_symm_apply, map_sum]
        simp only [embed, LinearMap.comp_apply, LinearMap.single_apply,
          LinearEquiv.coe_coe, map_sum, LinearEquiv.apply_symm_apply]
        funext i k
        simp only [Finset.sum_apply]
        rw [Finset.sum_eq_single i]
        · simp [Pi.single_apply]
        · intro j _ hj
          simp [Pi.single_eq_of_ne hj.symm]
        · simp
      rw [hx]
      exact Γ.sum_mem fun i _ => Γ.sum_mem fun k _ => hw i k k
    let x : Γ := ⟨b.e.symm w, hx⟩
    refine ⟨x, ?_⟩
    funext i k j
    apply Int.cast_injective (α := ℝ)
    change (z x i k j : ℝ) = (((N : ℤ) • y) i k j : ℤ)
    rw [← congrFun (hZ x i k) j, he, map_smul]
    simp [x, w]
  let B : Blocks act Γ ι :=
    { a := b.a
      r := b.r
      apos := b.apos
      mult := b.mult
      e := e
      z := Z
      integral := fun x i k j => congrFun (hZ x i k) j
      index := N
      index_pos := hN
      contains := hcont
      A := A
      invariant := b.invariant
      equivariant := by
        intro g x i k
        rw [he, b.equivariant, ← map_smul, hA, he]
      irreducible := hirr }
  refine ⟨B, fun S => Submodule.ext fun x => ?_⟩
  have hv (i) : e x i = 0 ↔ b.e x i = 0 := by
    constructor
    · intro hz
      funext k
      have hk := congrFun hz k
      rw [he] at hk
      simpa [hN'] using hk
    · intro hz
      funext k
      simp [he, hz]
  exact ⟨fun hx i hi => (hv i).mp (hx i hi), fun hx i hi => (hv i).mpr (hx i hi)⟩

end SpherePack.RationalBlocks
