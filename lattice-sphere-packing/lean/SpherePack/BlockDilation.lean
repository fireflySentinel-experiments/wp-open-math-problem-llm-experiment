module

public import SpherePack.BlockSections
public import SpherePack.MachAux

@[expose] public section

open Module
noncomputable section
namespace SpherePack.Blocks

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

lemma covolume_dilation (Γ : Submodule ℤ V) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (c : ℝ) (hc : 0 < c) :
    ZLattice.covolume (ZLattice.comap ℝ Γ
      (LinearEquiv.smulOfNeZero ℝ V c hc.ne').symm.toContinuousLinearEquiv.toLinearMap) =
      c ^ finrank ℝ V * ZLattice.covolume Γ := by
  rw [Mach.covolume_comap_eq]
  change |LinearMap.det (c • (LinearMap.id : V →ₗ[ℝ] V))| * ZLattice.covolume Γ = _
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, abs_of_pos (pow_pos hc _)]

variable {G : Type} [CommGroup G] {ι : Type} [Fintype ι] [DecidableEq ι]
  {act : G →* (V ≃ₗᵢ[ℝ] V)} {Γ : Submodule ℤ V} (b : Blocks act Γ ι)

theorem dilate [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (c : ℝ) (hc : 0 < c) :
    ∃ (L : Submodule ℤ V) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L) (b' : Blocks act L ι),
      ZLattice.covolume L = c ^ finrank ℝ V * ZLattice.covolume Γ ∧
      ∀ S : Finset ι, finrank ℝ (b'.part S) = finrank ℝ (b.part S) ∧
        b'.vol S = c ^ finrank ℝ (b.part S) * b.vol S := by
  let e := (LinearEquiv.smulOfNeZero ℝ V c hc.ne').symm.toContinuousLinearEquiv
  let L := ZLattice.comap ℝ Γ e.toLinearMap
  let u : L ≃ₗ[ℤ] Γ := (e.toLinearEquiv.restrictScalars ℤ).ofSubmodule' Γ
  let b' : Blocks act L ι :=
    { a := b.a
      r := b.r
      apos := b.apos
      mult := b.mult
      e := e.toLinearEquiv.trans b.e
      z := b.z.comp u.toAddEquiv.toAddMonoidHom
      integral := fun x => b.integral (u x)
      index := b.index
      index_pos := b.index_pos
      contains := by
        intro y
        obtain ⟨x, hx⟩ := b.contains y
        exact ⟨u.symm x, by simp [hx]⟩
      A := b.A
      invariant := by
        intro g x hx
        change c⁻¹ • act g x ∈ Γ
        rw [← map_smul]
        exact b.invariant g _ hx
      equivariant := by
        intro g x i k
        change b.e (c⁻¹ • act g x) i k = _
        rw [← map_smul]
        exact b.equivariant g (c⁻¹ • x) i k
      irreducible := b.irreducible }
  refine ⟨L, inferInstance, inferInstance, b', covolume_dilation Γ c hc, ?_⟩
  intro S
  have hp : b'.part S = b.part S := by
    ext x
    change (∀ i ∉ S, b.e (c⁻¹ • x) i = 0) ↔ ∀ i ∉ S, b.e x i = 0
    simp only [map_smul, Pi.smul_apply, smul_eq_zero_iff_right (inv_ne_zero hc.ne')]
  refine ⟨by rw [hp], ?_⟩
  have : IsZLattice ℝ (b.sec S) := b.sections.2.2.2 S
  exact (congrArg (fun W : Submodule ℝ V =>
    ZLattice.covolume (L.comap (W.subtype.restrictScalars ℤ)) MeasureTheory.volume) hp).trans
      (covolume_dilation (b.sec S) c hc)

end SpherePack.Blocks
