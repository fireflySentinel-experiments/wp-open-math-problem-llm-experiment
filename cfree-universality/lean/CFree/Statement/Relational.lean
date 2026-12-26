module

public import CFree.Statement.Defs

@[expose] public section

namespace CherlinShelah

structure RelStructure (L : List ℕ) (V : Type*) where
  rel : (j : Fin L.length) → Set (Fin (L.get j) → V)
  distinct : ∀ j z, z ∈ rel j → Function.Injective z

abbrev FinStructure : Type := ℕ × List (ℕ × List ℕ)

def FinStructure.toRel (L : List ℕ) (A : FinStructure) : RelStructure L (Fin A.1) where
  rel j := {z | Function.Injective z ∧ (j.val, List.ofFn fun i => (z i).val) ∈ A.2}
  distinct := fun _ _ h => h.1

def RelStructure.InjHom {L : List ℕ} {V W : Type*} (A : RelStructure L V)
    (B : RelStructure L W) : Prop :=
  ∃ h : V → W, Function.Injective h ∧ ∀ j z, z ∈ A.rel j → h ∘ z ∈ B.rel j

def RelStructure.joinGraph {L : List ℕ} {V : Type*} (A : RelStructure L V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => ∃ j, ∃ z ∈ A.rel j, x ∈ Set.range z ∧ y ∈ Set.range z

def RelStructure.HasFact {L : List ℕ} {V : Type*} (A : RelStructure L V) : Prop :=
  ∃ j, (A.rel j).Nonempty

def InClass {L : List ℕ} (F : List FinStructure) {V : Type*} (Z : RelStructure L V) : Prop :=
  ∀ A ∈ F, ¬ (A.toRel L).InjHom Z

def HasUniversalStructure (L : List ℕ) (F : List FinStructure) : Prop :=
  ∃ (U : Type) (Z : RelStructure L U), Countable U ∧ InClass F Z ∧
    ∀ (V : Type) [Countable V] (Y : RelStructure L V), InClass F Y → Y.InjHom Z

end CherlinShelah
