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
