module

public import SpherePack.SPAux8
public import SpherePack.SPAuxSpread

@[expose] public section

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPAux

lemma piLpCongrLeft_apply' {α : Type*} [Fintype α] (e : α ≃ α) (x : EuclideanSpace ℝ α) (y : α) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e x) y = x (e.symm y) := by
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

end SPAux
end SpherePack
