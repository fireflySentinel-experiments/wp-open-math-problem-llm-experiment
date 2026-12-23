module

public import SpherePack.SPXBAuxSubAux

@[expose] public section

open Module Real
noncomputable section
namespace SpherePack
namespace SPXBAux

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (β : ι → α)

def ext0 (S : Finset α) : ({i : ι // β i ∈ S} → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun f i := if h : β i ∈ S then f ⟨i, h⟩ else 0
  map_add' f g := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

def csec (Λ : Submodule ℤ (ι → ℝ)) (S : Finset α) : Submodule ℤ ({i : ι // β i ∈ S} → ℝ) :=
  Λ.comap ((ext0 β S).restrictScalars ℤ)

omit [Fintype ι] [DecidableEq ι] in
lemma ext0_injective (S : Finset α) : Function.Injective (ext0 β S) := by
  intro f g h
  funext x
  have := congrFun h x.1
  simpa [ext0, x.2] using this

instance (Λ : Submodule ℤ (ι → ℝ)) [DiscreteTopology Λ] (S : Finset α) :
    DiscreteTopology (csec β Λ S) :=
  ZLattice.comap_discreteTopology (K := ℝ) (L := Λ) (e := ext0 β S)
    (LinearMap.continuous_of_finiteDimensional _) (ext0_injective β S)

def hc (Λ : Submodule ℤ (ι → ℝ)) [DiscreteTopology Λ] (S : Finset α) : ℝ :=
  2 * Real.log (ZLattice.covolume (csec β Λ S))

omit [DecidableEq ι] in
theorem hc_submodular (Λ : Submodule ℤ (ι → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hlat : ∀ S : Finset α, IsZLattice ℝ (csec β Λ S)) (S S' : Finset α) :
    hc β Λ (S ∪ S') + hc β Λ (S ∩ S') ≤ hc β Λ S + hc β Λ S' :=
  SubAux.main_aux β Λ (fun X => (hlat X).span_top) S S'

end SPXBAux
end SpherePack
