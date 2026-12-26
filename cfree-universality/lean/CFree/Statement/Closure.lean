module

public import CFree.Statement.Defs

@[expose] public section

namespace CherlinShelah

def maxOrder (C : List FinGraph) : ℕ := C.foldr (fun F k => max F.1 k) 1

structure Separation (C : List FinGraph) where
  idx : Fin C.length
  part : Fin (C.get idx).1 → Fin 3
  left_nonempty : ∃ v, part v = 0
  right_nonempty : ∃ v, part v = 2
  no_edge : ∀ u v, part u = 0 → part v = 2 → ¬ (C.get idx).graph.Adj u v

namespace Separation

variable {C : List FinGraph} (σ : Separation C)

def L : Set (Fin (C.get σ.idx).1) := {v | σ.part v = 0}

def S : Set (Fin (C.get σ.idx).1) := {v | σ.part v = 1}

def R : Set (Fin (C.get σ.idx).1) := {v | σ.part v = 2}

def P : Set (Fin (C.get σ.idx).1) := {v | σ.part v ≠ 2}

def graphS : SimpleGraph σ.S := (C.get σ.idx).graph.induce σ.S

def graphP : SimpleGraph σ.P := (C.get σ.idx).graph.induce σ.P

def edges {V : Type*} (G : SimpleGraph V) (a : σ.graphS.Copy G) : Set (Set V) :=
  {e | ∃ f : σ.graphP.Copy G,
    (∀ (v : σ.S) (w : σ.P), w.val = v.val → f w = a v) ∧ e = f '' {v | v.val ∈ σ.L}}

end Separation

def IsTransversal {V : Type*} (E : Set (Set V)) (root : Set V) (A : Finset V) : Prop :=
  Disjoint (A : Set V) root ∧ ∀ e ∈ E, (e ∩ (A : Set V)).Nonempty

def Separation.tau {C : List FinGraph} (σ : Separation C) {V : Type*} (G : SimpleGraph V)
    (a : σ.graphS.Copy G) : Set (Finset V) :=
  {A | A.card ≤ σ.R.ncard ∧ IsTransversal (σ.edges G a) (Set.range a) A ∧
    ∀ B ⊂ A, ¬ IsTransversal (σ.edges G a) (Set.range a) B}

def closureStep (C : List FinGraph) {V : Type*} (G : SimpleGraph V) (X : Set V) : Set V :=
  X ∪ {v | ∃ (σ : Separation C) (a : σ.graphS.Copy G),
    Set.range a ⊆ X ∧ ∃ A ∈ σ.tau G a, v ∈ A}

def closureSet (C : List FinGraph) {V : Type*} (G : SimpleGraph V) {n : ℕ} (a : Fin n ↪ V) :
    ℕ → Set V
  | 0 => Set.range a
  | d + 1 => closureStep C G (closureSet C G a d)

def Recorded (C : List FinGraph) {V : Type*} (G : SimpleGraph V) {n : ℕ} (a : Fin n ↪ V)
    (d : ℕ) (σ : Separation C) (s : σ.graphS.Copy G) : Prop :=
  ∃ j < d, Set.range s ⊆ closureSet C G a j

def ClosureIso (C : List FinGraph) (d : ℕ) {V W : Type*} {n : ℕ}
    (G : SimpleGraph V) (a : Fin n ↪ V) (H : SimpleGraph W) (b : Fin n ↪ W) : Prop :=
  ∃ φ : G.induce (closureSet C G a d) ≃g H.induce (closureSet C H b d),
    (∀ i x, x.val = a i → (φ x).val = b i) ∧
    (∀ j ≤ d, ∀ x, x.val ∈ closureSet C G a j ↔ (φ x).val ∈ closureSet C H b j) ∧
    ∀ (σ : Separation C) (s : σ.graphS.Copy G) (t : σ.graphS.Copy H),
      Recorded C G a d σ s → (∀ v, ∃ x, x.val = s v ∧ (φ x).val = t v) →
        (fun A : Finset V => (fun x => (φ x).val) '' (Subtype.val ⁻¹' (A : Set V))) '' σ.tau G s =
          (fun B : Finset W => (B : Set W)) '' σ.tau H t

def Separation.Fixed {C : List FinGraph} (σ : Separation C) {V : Type*} (G : SimpleGraph V)
    (a : σ.graphS.Copy G) : Prop :=
  ∀ (W : Type) [Countable W] (H : SimpleGraph W), Avoids C H → ∀ ι : G ↪g H,
    σ.tau H (ι.toCopy.comp a) = (fun A => A.map ι.toEmbedding) '' σ.tau G a

def hBound (C : List FinGraph) : ℕ := ∑ i ∈ Finset.range (maxOrder C + 1), maxOrder C ^ i

def bBound (C : List FinGraph) : ℕ :=
  hBound C * maxOrder C * (1 + ∑ i ∈ Finset.range (maxOrder C + 1), maxOrder C ^ (2 * i))

noncomputable def xBound (C : List FinGraph) (n : ℕ) : ℕ → ℕ
  | 0 => n
  | i + 1 => xBound C n i +
      Nat.card (Separation C) * (xBound C n i + 1) ^ maxOrder C * hBound C * maxOrder C

noncomputable def MBound (C : List FinGraph) (n d : ℕ) : ℕ :=
  xBound C n d + Nat.card (Separation C) * (xBound C n d + 1) ^ maxOrder C * bBound C

structure Witness (C : List FinGraph) (n d : ℕ) where
  toRooted : RootedGraph n
  size_le : toRooted.size ≤ MBound C n d
  avoids : Avoids C toRooted.graph
  fixed : ∀ (σ : Separation C) (s : σ.graphS.Copy toRooted.graph),
    Recorded C toRooted.graph toRooted.root d σ s → σ.Fixed toRooted.graph s

def Node (C : List FinGraph) (n d : ℕ) : Type :=
  Quot fun p q : Witness C n d =>
    ClosureIso C d p.toRooted.graph p.toRooted.root q.toRooted.graph q.toRooted.root

def IsTruncation {C : List FinGraph} {n d : ℕ} (p : Node C n d) (q : Node C n (d + 1)) : Prop :=
  ∃ (W : Witness C n d) (W' : Witness C n (d + 1)), Quot.mk _ W = p ∧ Quot.mk _ W' = q ∧
    ClosureIso C d W.toRooted.graph W.toRooted.root W'.toRooted.graph W'.toRooted.root

def Branch (C : List FinGraph) (n : ℕ) : Type :=
  {b : ∀ d, Node C n d // ∀ d, IsTruncation (b d) (b (d + 1))}

def Child (C : List FinGraph) (n : ℕ) (x y : Σ d, Node C n d) : Prop :=
  ∃ (d : ℕ) (p : Node C n d) (q : Node C n (d + 1)),
    x = ⟨d, p⟩ ∧ y = ⟨d + 1, q⟩ ∧ IsTruncation p q

def HasBinarySubdivision (C : List FinGraph) (n : ℕ) : Prop :=
  ∃ p : List Bool → Σ d, Node C n d, ∀ s,
    Relation.TransGen (Child C n) (p s) (p (s ++ [false])) ∧
    Relation.TransGen (Child C n) (p s) (p (s ++ [true])) ∧
    ¬ Relation.ReflTransGen (Child C n) (p (s ++ [false])) (p (s ++ [true])) ∧
    ¬ Relation.ReflTransGen (Child C n) (p (s ++ [true])) (p (s ++ [false]))

def rootedAge {V : Type*} (G : SimpleGraph V) {n : ℕ} (a : Fin n ↪ V) : Set (RootedGraph n) :=
  {H | ∃ f : H.graph ↪g G, ∀ i, f (H.root i) = a i}

def IsExistentiallyClosed (C : List FinGraph) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ (W : Type) [Countable W] (H : SimpleGraph W), Avoids C H → ∀ ι : G ↪g H,
    ∀ (n : ℕ) (a : Fin n ↪ V), rootedAge G a = rootedAge H (a.trans ι.toEmbedding)

def existentiallyClosedAges (C : List FinGraph) (n : ℕ) : Set (Set (RootedGraph n)) :=
  {P | ∃ (V : Type) (G : SimpleGraph V) (a : Fin n ↪ V),
    Countable V ∧ Avoids C G ∧ IsExistentiallyClosed C G ∧ P = rootedAge G a}

end CherlinShelah
