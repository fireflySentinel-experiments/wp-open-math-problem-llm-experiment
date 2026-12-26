module

public import Mathlib

@[expose] public section

namespace CherlinShelah

universe u

abbrev FinGraph : Type := ℕ × List (ℕ × ℕ)

def FinGraph.graph (F : FinGraph) : SimpleGraph (Fin F.1) :=
  SimpleGraph.fromRel fun i j => (i.val, j.val) ∈ F.2

def FinGraph.Connected (F : FinGraph) : Prop := F.graph.Connected

def FinGraph.HasEdge (F : FinGraph) : Prop := ∃ i j, F.graph.Adj i j

def Avoids (C : List FinGraph) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ F ∈ C, F.graph.Free G

def HasStrongUniversal (C : List FinGraph) : Prop :=
  ∃ (U : Type) (H : SimpleGraph U), Countable U ∧ Avoids C H ∧
    ∀ (V : Type) [Countable V] (G : SimpleGraph V), Avoids C G → Nonempty (G ↪g H)

def HasWeakUniversal (C : List FinGraph) : Prop :=
  ∃ (U : Type) (H : SimpleGraph U), Countable U ∧ Avoids C H ∧
    ∀ (V : Type) [Countable V] (G : SimpleGraph V), Avoids C G → G.IsContained H

def AvoidsGen (C : List (Σ W : Type u, SimpleGraph W)) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ F ∈ C, F.2.Free G

def HasStrongUniversalGen (C : List (Σ W : Type u, SimpleGraph W)) : Prop :=
  ∃ (U : Type) (H : SimpleGraph U), Countable U ∧ AvoidsGen C H ∧
    ∀ (V : Type) [Countable V] (G : SimpleGraph V), AvoidsGen C G → Nonempty (G ↪g H)

inductive ArithTerm (k : ℕ) : Type
  | var (i : Fin k) : ArithTerm k
  | zero : ArithTerm k
  | one : ArithTerm k
  | add (t₁ t₂ : ArithTerm k) : ArithTerm k
  | mul (t₁ t₂ : ArithTerm k) : ArithTerm k
  | oracle (t : ArithTerm k) : ArithTerm k

def ArithTerm.eval {k : ℕ} (f : ℕ → ℕ) (env : Fin k → ℕ) : ArithTerm k → ℕ
  | .var i => env i
  | .zero => 0
  | .one => 1
  | .add t₁ t₂ => t₁.eval f env + t₂.eval f env
  | .mul t₁ t₂ => t₁.eval f env * t₂.eval f env
  | .oracle t => f (t.eval f env)

inductive ArithFormula : ℕ → Type
  | eq {k : ℕ} (t₁ t₂ : ArithTerm k) : ArithFormula k
  | lt {k : ℕ} (t₁ t₂ : ArithTerm k) : ArithFormula k
  | not {k : ℕ} (φ : ArithFormula k) : ArithFormula k
  | and {k : ℕ} (φ ψ : ArithFormula k) : ArithFormula k
  | or {k : ℕ} (φ ψ : ArithFormula k) : ArithFormula k
  | all {k : ℕ} (φ : ArithFormula (k + 1)) : ArithFormula k
  | ex {k : ℕ} (φ : ArithFormula (k + 1)) : ArithFormula k

def ArithFormula.eval (f : ℕ → ℕ) : ∀ {k : ℕ}, (Fin k → ℕ) → ArithFormula k → Prop
  | _, env, .eq t₁ t₂ => t₁.eval f env = t₂.eval f env
  | _, env, .lt t₁ t₂ => t₁.eval f env < t₂.eval f env
  | _, env, .not φ => ¬ φ.eval f env
  | _, env, .and φ ψ => φ.eval f env ∧ ψ.eval f env
  | _, env, .or φ ψ => φ.eval f env ∨ ψ.eval f env
  | _, env, .all φ => ∀ x : ℕ, φ.eval f (Fin.cons x env)
  | _, env, .ex φ => ∃ x : ℕ, φ.eval f (Fin.cons x env)

def IsPi11 (A : ℕ → Prop) : Prop :=
  ∃ φ : ArithFormula 1, ∀ e : ℕ, A e ↔ ∀ f : ℕ → ℕ, φ.eval f ![e]

def IsPi11Hard (S Q : List FinGraph → Prop) : Prop :=
  ∀ P : ℕ → Prop, IsPi11 P →
    ∃ f : ℕ → List FinGraph, Computable f ∧ (∀ e, S (f e)) ∧ ∀ e, P e ↔ Q (f e)

def IsPi11Complete (S Q : List FinGraph → Prop) : Prop :=
  IsPi11 (fun e => S (Denumerable.ofNat (List FinGraph) e) ∧
    Q (Denumerable.ofNat (List FinGraph) e)) ∧ IsPi11Hard S Q

def ConnectedFamily (C : List FinGraph) : Prop := ∀ F ∈ C, F.Connected

def IsTree (D : Set (List ℕ)) : Prop := ∀ s t : List ℕ, t <+: s → s ∈ D → t ∈ D

def HasInfiniteBranch (D : Set (List ℕ)) : Prop :=
  ∃ x : ℕ → ℕ, ∀ n, (List.range n).map x ∈ D

def Decides (c : Nat.Partrec.Code) (D : Set (List ℕ)) : Prop :=
  ∀ s : List ℕ, (s ∈ D ∧ c.eval (Encodable.encode s) = Part.some 1) ∨
    (s ∉ D ∧ c.eval (Encodable.encode s) = Part.some 0)

structure RootedGraph (n : ℕ) where
  size : ℕ
  graph : SimpleGraph (Fin size)
  root : Fin n ↪ Fin size

def RootedGraph.LE {n : ℕ} (A B : RootedGraph n) : Prop :=
  ∃ f : A.graph ↪g B.graph, ∀ i, f (A.root i) = B.root i

def RootedGraph.Compatible (C : List FinGraph) {n : ℕ} (A B : RootedGraph n) : Prop :=
  ∃ (U : Type) (H : SimpleGraph U), Avoids C H ∧
    ∃ (f : A.graph ↪g H) (g : B.graph ↪g H), ∀ i, f (A.root i) = g (B.root i)

end CherlinShelah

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

namespace CherlinShelah

universe u

def Represents (C : List (Σ W : Type u, SimpleGraph W)) (Cf : List FinGraph)
    (Ci : List (SimpleGraph ℕ)) : Prop :=
  (∀ F ∈ Cf, ∃ X ∈ C, Nonempty (F.graph ≃g X.2)) ∧
  (∀ F ∈ Ci, ∃ X ∈ C, Nonempty (F ≃g X.2)) ∧
  (∀ X ∈ C, Finite X.1 → ∃ F ∈ Cf, Nonempty (F.graph ≃g X.2)) ∧
  (∀ X ∈ C, Countable X.1 → Infinite X.1 → ∃ F ∈ Ci, Nonempty (F ≃g X.2))

def initialSegment (F : SimpleGraph ℕ) (j : ℕ) : SimpleGraph (Fin j) := F.comap Fin.val

structure Labelled (Cf : List FinGraph) (Ci : List (SimpleGraph ℕ)) (α : Ordinal.{0})
    (V : Type) where
  graph : SimpleGraph V
  avoids : Avoids Cf graph
  label : (i : Fin Ci.length) → (j : ℕ) → (initialSegment (Ci.get i) j).Copy graph → Ordinal.{0}
  label_lt : ∀ i j u, label i j u < α
  label_anti : ∀ (i : Fin Ci.length) (j k : ℕ) (h : j < k)
    (u : (initialSegment (Ci.get i) j).Copy graph) (v : (initialSegment (Ci.get i) k).Copy graph),
    (∀ x : Fin j, v (Fin.castLE h.le x) = u x) → label i k v < label i j u

variable {Cf : List FinGraph} {Ci : List (SimpleGraph ℕ)} {α β : Ordinal.{0}}

def IsLabelled {V W : Type} (A : Labelled Cf Ci α V) (B : Labelled Cf Ci α W)
    (f : A.graph ↪g B.graph) : Prop :=
  ∀ i j u, B.label i j (f.toCopy.comp u) = A.label i j u

abbrev FinLabelled (Cf : List FinGraph) (Ci : List (SimpleGraph ℕ)) (α : Ordinal.{0}) : Type 1 :=
  Σ m : ℕ, Labelled Cf Ci α (Fin m)

def ClosedUnderEmbeddings (𝒜 : Set (FinLabelled Cf Ci α)) : Prop :=
  ∀ A B : FinLabelled Cf Ci α, B ∈ 𝒜 →
    (∃ f : A.2.graph ↪g B.2.graph, IsLabelled A.2 B.2 f) → A ∈ 𝒜

def HasUniqueEmpty (𝒜 : Set (FinLabelled Cf Ci α)) : Prop :=
  ∃! A : FinLabelled Cf Ci α, A ∈ 𝒜 ∧ A.1 = 0

def CoversFiniteGraphs (𝒜 : Set (FinLabelled Cf Ci α)) : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)), Avoids Cf G →
    ∃ A : Labelled Cf Ci α (Fin m), A.graph = G ∧ ⟨m, A⟩ ∈ 𝒜

def HasAmalgamation (𝒜 : Set (FinLabelled Cf Ci α)) : Prop :=
  ∀ A B₁ B₂ : FinLabelled Cf Ci α, A ∈ 𝒜 → B₁ ∈ 𝒜 → B₂ ∈ 𝒜 →
    ∀ (f₁ : A.2.graph ↪g B₁.2.graph) (f₂ : A.2.graph ↪g B₂.2.graph),
      IsLabelled A.2 B₁.2 f₁ → IsLabelled A.2 B₂.2 f₂ →
        ∃ B ∈ 𝒜, ∃ (g₁ : B₁.2.graph ↪g B.2.graph) (g₂ : B₂.2.graph ↪g B.2.graph),
          IsLabelled B₁.2 B.2 g₁ ∧ IsLabelled B₂.2 B.2 g₂ ∧ ∀ x, g₁ (f₁ x) = g₂ (f₂ x)

def IsEnumeration (𝒜 : Set (FinLabelled Cf Ci α)) (E : ℕ → Option (FinLabelled Cf Ci α)) :
    Prop :=
  (∀ A, A ∈ 𝒜 ↔ ∃ e, E e = some A) ∧
  (∀ e e' A, E e = some A → E e' = some A → e = e') ∧
  (∀ e e', e ≤ e' → (E e').isSome → (E e).isSome)

def IsProperRestriction (A B : FinLabelled Cf Ci α) : Prop :=
  A.1 < B.1 ∧ ∃ f : A.2.graph ↪g B.2.graph, (∀ x, (f x).val = x.val) ∧ IsLabelled A.2 B.2 f

def InDomain (E : ℕ → Option (FinLabelled Cf Ci α)) {n : ℕ} (G : SimpleGraph (Fin n))
    (e : ℕ) : Prop :=
  e < n ∧ ∃ A, E e = some A ∧ ∃ h : A.1 ≤ n, A.2.graph = G.comap (Fin.castLE h)

structure DNode (E : ℕ → Option (FinLabelled Cf Ci α)) (β : Ordinal.{0}) (n : ℕ) where
  H : Labelled Cf Ci β (Fin n)
  mu : {e // InDomain E H.graph e} → Ordinal.{0}
  mu_lt : ∀ e, mu e < β
  mu_anti : ∀ (e e' : {e // InDomain E H.graph e}) (A A' : FinLabelled Cf Ci α),
    E e.val = some A → E e'.val = some A' → IsProperRestriction A A' → mu e' < mu e

def DNode.IsParent {E : ℕ → Option (FinLabelled Cf Ci α)} {n : ℕ} (p : DNode E β n)
    (q : DNode E β (n + 1)) : Prop :=
  (∃ f : p.H.graph ↪g q.H.graph, (∀ x, (f x).val = x.val) ∧ IsLabelled p.H q.H f) ∧
    ∀ e e', e.val = e'.val → p.mu e = q.mu e'

def DWellFounded (E : ℕ → Option (FinLabelled Cf Ci α)) (β : Ordinal.{0}) : Prop :=
  ¬ ∃ b : ∀ n, DNode E β n, ∀ n, (b n).IsParent (b (n + 1))

def OrdinalCriterion (Cf : List FinGraph) (Ci : List (SimpleGraph ℕ)) : Prop :=
  ∃ α : Ordinal.{0}, 0 < α ∧ α < Ordinal.omega 1 ∧
    ∃ 𝒜 : Set (FinLabelled Cf Ci α),
      (ClosedUnderEmbeddings 𝒜 ∧ HasUniqueEmpty 𝒜 ∧ CoversFiniteGraphs 𝒜) ∧
      HasAmalgamation 𝒜 ∧
      ∀ E, IsEnumeration 𝒜 E → ∀ β : Ordinal.{0}, 0 < β → β < Ordinal.omega 1 → DWellFounded E β

end CherlinShelah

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
