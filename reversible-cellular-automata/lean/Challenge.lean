module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval

@[expose] public section

namespace ReversibleCellularAutomata

def HasNeighbourhood {A : Type*} (F : ((Fin 3 → ℤ) → A) → ((Fin 3 → ℤ) → A))
    (N : Finset (Fin 3 → ℤ)) : Prop :=
  ∃ f : (N → A) → A, ∀ (c : (Fin 3 → ℤ) → A) (ξ : Fin 3 → ℤ), F c ξ = f (fun ν => c (ξ + ν.1))

def IsCellularAutomaton {A : Type*} (F : ((Fin 3 → ℤ) → A) → ((Fin 3 → ℤ) → A)) : Prop :=
  ∃ N : Finset (Fin 3 → ℤ), HasNeighbourhood F N

def IsReversibleCA {A : Type*} (F : ((Fin 3 → ℤ) → A) → ((Fin 3 → ℤ) → A)) : Prop :=
  IsCellularAutomaton F ∧
  ∃ G : ((Fin 3 → ℤ) → A) → ((Fin 3 → ℤ) → A),
    IsCellularAutomaton G ∧ Function.LeftInverse G F ∧ Function.RightInverse G F

def groupConfig {A : Type*} (n : Fin 3 → ℕ) (c : (Fin 3 → ℤ) → A) :
    (Fin 3 → ℤ) → ((∀ i : Fin 3, Fin (n i)) → A) :=
  fun ζ ρ => c (fun i => (n i : ℤ) * ζ i + (ρ i : ℤ))

def IsBlockPermutation {B : Type*}
    (G : ((Fin 3 → ℤ) → B) → ((Fin 3 → ℤ) → B)) : Prop :=
  ∃ (m : Fin 3 → ℕ) (_ : ∀ i, 0 < m i) (D : Finset (Fin 3 → ℤ))
    (_ : Function.Bijective (fun p : (Fin 3 → ℤ) × D =>
      fun i : Fin 3 => (m i : ℤ) * p.1 i + p.2.1 i))
    (π : (D → B) ≃ (D → B)),
    ∀ (c : (Fin 3 → ℤ) → B) (κ : Fin 3 → ℤ) (ρ : D),
      G c (fun i => (m i : ℤ) * κ i + ρ.1 i) =
        π (fun ρ' => c (fun i => (m i : ℤ) * κ i + ρ'.1 i)) ρ

def IsPartialShift {B : Type}
    (G : ((Fin 3 → ℤ) → B) → ((Fin 3 → ℤ) → B)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (T : ι → Type) (χ : B ≃ ∀ i, T i) (v : ι → Fin 3 → ℤ),
    ∀ (c : (Fin 3 → ℤ) → B) (ξ : Fin 3 → ℤ) (i : ι),
      χ (G c ξ) i = χ (c (ξ + v i)) i

def IsLocallyReversible {A : Type}
    (F : ((Fin 3 → ℤ) → A) → ((Fin 3 → ℤ) → A)) : Prop :=
  ∃ (n : Fin 3 → ℕ) (_ : ∀ i, 0 < n i)
    (Gs : List (((Fin 3 → ℤ) → (∀ i : Fin 3, Fin (n i)) → A) →
                ((Fin 3 → ℤ) → (∀ i : Fin 3, Fin (n i)) → A))),
    (∀ G ∈ Gs, IsBlockPermutation G ∨ IsPartialShift G) ∧
    ∀ c, groupConfig n (F c) = Gs.foldr (fun G acc => G ∘ acc) id (groupConfig n c)

theorem exists_non_locally_reversible_3d_ca :
    ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T)
      (F Finv : ((Fin 3 → ℤ) → T) → ((Fin 3 → ℤ) → T)),
      IsReversibleCA F ∧ Function.LeftInverse Finv F ∧ Function.RightInverse Finv F ∧
      ¬ IsLocallyReversible F ∧
      HasNeighbourhood F (Finset.Icc ![-1, -2, 0] ![2, 3, 1]) ∧
      HasNeighbourhood Finv (Finset.Icc ![-1, -2, -1] ![2, 3, 0]) := by
  sorry

def translatePlane {A : Type*} (v : ℤ × ℤ) (c : ℤ × ℤ → A) : ℤ × ℤ → A :=
  fun p => c (p + v)

def IsShiftOfFiniteType {A : Type*} (X : Set (ℤ × ℤ → A)) : Prop :=
  ∃ (W : Finset (ℤ × ℤ)) (P : Set (W → A)),
    X = {c | ∀ v : ℤ × ℤ, (fun w : W => c (v + w.1)) ∉ P}

def IsLocalMap {A B : Type*} {X : Set (ℤ × ℤ → A)} (φ : X → ℤ × ℤ → B) : Prop :=
  ∃ (N : Finset (ℤ × ℤ)) (f : (N → A) → B),
    ∀ (x : X) (p : ℤ × ℤ), φ x p = f (fun ν => x.1 (p + ν.1))

def IsConjugate {A B : Type*} (X : Set (ℤ × ℤ → A)) (Y : Set (ℤ × ℤ → B)) : Prop :=
  ∃ e : X ≃ Y, IsLocalMap (fun x => (e x).1) ∧ IsLocalMap (fun y => (e.symm y).1)

def productShift {A B : Type*} (X : Set (ℤ × ℤ → A)) (Y : Set (ℤ × ℤ → B)) :
    Set (ℤ × ℤ → A × B) :=
  {c | (fun p => (c p).1) ∈ X ∧ (fun p => (c p).2) ∈ Y}

def groupPlane {A : Type*} (a b : ℕ) (c : ℤ × ℤ → A) : ℤ × ℤ → Fin a × Fin b → A :=
  fun u v => c ((a : ℤ) * u.1 + (v.1 : ℤ), (b : ℤ) * u.2 + (v.2 : ℤ))

def torusPoints {A : Type*} (X : Set (ℤ × ℤ → A)) (m n : ℕ) : Set (ℤ × ℤ → A) :=
  {c | c ∈ X ∧ translatePlane ((m : ℤ), 0) c = c ∧ translatePlane (0, (n : ℤ)) c = c}

theorem exists_planar_factors_of_full_shift :
    ∃ (A B : Type) (_ : Fintype A) (_ : Nonempty A) (_ : Fintype B) (_ : Nonempty B)
      (X : Set (ℤ × ℤ → A)) (Y : Set (ℤ × ℤ → B)) (lam : ℕ),
      IsShiftOfFiniteType X ∧ IsShiftOfFiniteType Y ∧ 1 < lam ∧
      IsConjugate (productShift X Y) (Set.univ : Set (ℤ × ℤ → Fin (lam ^ 2))) ∧
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        (torusPoints X m n).ncard = lam ^ (m * n) ∧
        (torusPoints Y m n).ncard = lam ^ (m * n)) ∧
      ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
        ∀ (C : Type) [Fintype C] [Nonempty C] (D : Type) [Fintype D] [Nonempty D],
          ¬ IsConjugate (productShift (groupPlane a b '' X) (Set.univ : Set (ℤ × ℤ → C)))
              (Set.univ : Set (ℤ × ℤ → D)) := by
  sorry

end ReversibleCellularAutomata
