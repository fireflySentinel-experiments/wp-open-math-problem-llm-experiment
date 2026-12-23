module

public import SpherePack.IntegralBlocks

@[expose] public section

open Module Matrix
noncomputable section
namespace SpherePack.RationalBlocks

private lemma basis_from_orbit {a : ℕ} {G : Type} (f : G → Fin a → ℝ)
    (hf : Submodule.span ℝ (Set.range f) = ⊤) :
    ∃ t : Fin a → G, LinearIndependent ℝ (fun j => f (t j)) := by
  classical
  obtain ⟨s, hs, hsp, hli⟩ := exists_linearIndependent ℝ (Set.range f)
  let B := Basis.mk hli (by rw [Subtype.range_coe, hsp, hf])
  let _ : Fintype s := @Fintype.ofFinite _ (Module.Finite.finite_basis B)
  let e : Fin a ≃ s := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Module.finrank_eq_card_basis B, Module.finrank_pi, Fintype.card_fin])
  choose t ht using fun j => hs (e j).property
  refine ⟨t, ?_⟩
  simp_rw [ht]
  exact hli.comp e e.injective

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Type} [CommGroup G] {ι : Type} [DecidableEq ι]
  {act : G →* (V ≃ₗᵢ[ℝ] V)} {Γ : Submodule ℤ V} (b : RationalBlocks act Γ ι)
  [FiniteDimensional ℝ V] [Fintype ι] [DiscreteTopology Γ] [IsZLattice ℝ Γ]

theorem coordinate_model (i : ι) :
    ∃ (u : (Fin (b.a i) → ℝ) ≃ₗ[ℝ] (Fin (b.a i) → ℝ))
      (A : G →* Matrix (Fin (b.a i)) (Fin (b.a i)) ℤ),
      (∀ y, y ∈ b.common i ↔ ∃ z : Fin (b.a i) → ℤ, u y = fun j => (z j : ℝ)) ∧
      (∀ g y, u (b.ρ i g y) = ((A g).map Int.cast) *ᵥ u y) ∧
      ∀ x : Fin (b.a i) → ℤ, x ≠ 0 → ∃ t : Fin (b.a i) → G,
        (Matrix.of fun j k => ((A (t j)) *ᵥ x) k).det ≠ 0 := by
  classical
  let B := IsZLattice.basis (b.common i)
  let u := (B.ofZLatticeBasis ℝ (b.common i)).equivFun
  have hu (x : b.common i) : u x = fun j => (B.equivFun x j : ℝ) := by
    funext j
    exact B.ofZLatticeBasis_repr_apply ℝ (b.common i) x j
  have hm (y) : y ∈ b.common i ↔ ∃ z : Fin (b.a i) → ℤ, u y = fun j => (z j : ℝ) := by
    refine ⟨fun h => ⟨_, hu ⟨y, h⟩⟩, ?_⟩
    rintro ⟨z,hz⟩
    have he : y = (B.equivFun.symm z : b.common i).val := by
      apply u.injective
      rw [hu, hz, LinearEquiv.apply_symm_apply]
    exact he.symm ▸ (B.equivFun.symm z).property
  let f (g : G) := u.toLinearMap ∘ₗ b.ρ i g ∘ₗ u.symm.toLinearMap
  have hc (g : G) (j : Fin (b.a i)) :
      ∃ z : Fin (b.a i) → ℤ, f g (Pi.single j 1) = fun k => (z k : ℝ) := by
    apply (hm _).mp
    apply b.stable
    apply (hm _).mpr
    refine ⟨Pi.single j 1, ?_⟩
    funext k
    simp [Pi.single_apply]
  choose col hcol using hc
  let M (g : G) := Matrix.of fun k j => col g j k
  let F := (Int.castRingHom ℝ).mapMatrix (m := Fin (b.a i))
  have hF : Function.Injective F := by
    intro X Y h
    ext j k
    exact Int.cast_injective (α := ℝ) (congrFun (congrFun h j) k)
  have hM (g : G) : F (M g) = LinearMap.toMatrix' (f g) := by
    ext k j
    rw [LinearMap.toMatrix'_apply, hcol]
    rfl
  have hA (g : G) (y) : F (M g) *ᵥ y = u (b.ρ i g (u.symm y)) := by
    rw [hM, LinearMap.toMatrix'_mulVec]
    rfl
  let A : G →* Matrix (Fin (b.a i)) (Fin (b.a i)) ℤ :=
    { toFun := M
      map_one' := by
        apply hF
        apply Matrix.mulVec_injective
        funext y
        rw [hA, map_one, map_one, one_mulVec, Module.End.one_apply,
          LinearEquiv.apply_symm_apply]
      map_mul' := by
        intro g h
        apply hF
        apply Matrix.mulVec_injective
        funext y
        rw [hA, map_mul, map_mul, ← mulVec_mulVec, hA, hA, LinearEquiv.symm_apply_apply]
        rfl }
  refine ⟨u, A, hm, fun g y => ?_, ?_⟩
  · exact (show F (M g) *ᵥ u y = u (b.ρ i g y) by rw [hA, LinearEquiv.symm_apply_apply]).symm
  intro x hx
  let y := u.symm fun j => (x j : ℝ)
  have hy : y ≠ 0 := by
    intro h
    apply hx
    have he : (fun j => (x j : ℝ)) = 0 := by
      calc
        _ = u y := (u.apply_symm_apply _).symm
        _ = 0 := by rw [h, map_zero]
    funext j
    exact Int.cast_eq_zero.mp (congrFun he j)
  have hy' : y ∈ b.common i := (hm y).mpr ⟨x, u.apply_symm_apply _⟩
  let l : Fin (b.r i) := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (b.mult i)⟩
  obtain ⟨t, ht⟩ := basis_from_orbit _ (b.irreducible i y hy ⟨l, hy' l⟩)
  refine ⟨t, ?_⟩
  let T := Matrix.of fun j k => (A (t j) *ᵥ x) k
  have hr : (F T).row = fun j => u (b.ρ i (t j) y) := by
    funext j k
    change (Int.castRingHom ℝ) ((M (t j) *ᵥ x) k) = _
    rw [RingHom.map_mulVec]
    exact congrFun (hA (t j) ((Int.castRingHom ℝ) ∘ x)) k
  have hi : LinearIndependent ℝ (F T).row := by
    rw [hr]
    exact ht.map' u.toLinearMap (LinearMap.ker_eq_bot.mpr u.injective)
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hi)).ne_zero
  intro h
  apply hd
  exact (RingHom.map_det (Int.castRingHom ℝ) T).symm.trans (by rw [show T.det = 0 from h, map_zero])

end SpherePack.RationalBlocks
