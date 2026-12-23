module

public import SpherePack.Defs
public import SpherePack.SetupDim

@[expose] public section

open Module Real
noncomputable section
namespace SpherePack

def IsCanonical {q k : ℕ} (v : Fin k → ZMod q) : Prop :=
  ∃ i : Fin k, v i = 1 ∧ ∀ i' : Fin k, i' < i → v i' = 0

abbrev Line (q k : ℕ) := {v : Fin k → ZMod q // IsCanonical v}

instance (q k : ℕ) : DecidablePred (@IsCanonical q k) := fun _ => Classical.dec _

def lin {q k : ℕ} (ℓ : Line q k) (a : Fin k → ZMod q) : ZMod q := ∑ i, ℓ.1 i * a i

end SpherePack
