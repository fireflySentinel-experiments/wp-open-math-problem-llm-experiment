module

public import CFree.Statement.Defs

@[expose] public section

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
