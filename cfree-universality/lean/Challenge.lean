module

public import Challenge.Defs
public import Challenge.Relational
public import Challenge.Closure
public import Challenge.Labelled

@[expose] public section

namespace CherlinShelah

universe u

theorem mainResult :
    IsPi11Complete (fun _ => True) HasStrongUniversal ∧
    IsPi11Complete ConnectedFamily HasStrongUniversal ∧
    IsPi11Hard ConnectedFamily HasWeakUniversal ∧
    ¬ ComputablePred HasStrongUniversal ∧ ¬ ComputablePred HasWeakUniversal := by
  sorry

theorem reduction :
    ∃ Cof : Nat.Partrec.Code → List FinGraph, Computable Cof ∧
      ∀ (D : Set (List ℕ)) (c : Nat.Partrec.Code), IsTree D → Decides c D →
        (∀ F ∈ Cof c, F.Connected ∧ F.HasEdge) ∧
        (¬ HasInfiniteBranch D → HasStrongUniversal (Cof c)) ∧
        (HasInfiniteBranch D → ¬ HasWeakUniversal (Cof c)) := by
  sorry

theorem obstructions (C : List FinGraph)
    (hC : ∃ (V : Type) (G : SimpleGraph V), Countable V ∧ Avoids C G) :
    HasStrongUniversal C ↔
      (∀ A B : RootedGraph 0, Avoids C A.graph → Avoids C B.graph → A.Compatible C B) ∧
      ∀ n, 1 ≤ n → ¬ ∃ H : List Bool → RootedGraph n,
        (∀ s, Avoids C (H s).graph) ∧
        ∀ s, (H s).LE (H (s ++ [false])) ∧ (H s).LE (H (s ++ [true])) ∧
          ¬ (H (s ++ [false])).Compatible C (H (s ++ [true])) := by
  sorry

theorem transfer :
    ∃ Bof : List ℕ × List FinStructure → List FinGraph, Computable Bof ∧
      ∀ (L : List ℕ) (F : List FinStructure), L ≠ [] → (∀ r ∈ L, 2 ≤ r) →
        (∀ A ∈ F, (A.toRel L).joinGraph.Connected ∧ (A.toRel L).HasFact) →
        (∀ B ∈ Bof (L, F), B.Connected ∧ B.HasEdge) ∧
        [HasUniversalStructure L F, HasStrongUniversal (Bof (L, F)),
          HasWeakUniversal (Bof (L, F))].TFAE := by
  sorry

theorem levels (C : List FinGraph) :
    (∀ (n d : ℕ) (q : Node C n (d + 1)), ∃! p : Node C n d, IsTruncation p q) ∧
    (∀ (n d : ℕ) (p : Node C n d), ∃ b : Branch C n, b.val d = p) ∧
    (∀ n, Nonempty (Branch C n ≃ existentiallyClosedAges C n)) ∧
    (HasStrongUniversal C ↔
      (∀ d, Nat.card (Node C 0 d) = 1) ∧ ∀ n, ¬ HasBinarySubdivision C n) := by
  sorry

theorem ordinal (C : List (Σ W : Type u, SimpleGraph W)) (Cf : List FinGraph)
    (Ci : List (SimpleGraph ℕ)) (hC : Represents C Cf Ci) (hCi : Ci ≠ []) :
    HasStrongUniversalGen C ↔ OrdinalCriterion Cf Ci := by
  sorry

end CherlinShelah
