module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open Matrix

namespace Lander

def IsDifferenceSet {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (v k lam : ℕ) : Prop :=
  Fintype.card G = v ∧ D.card = k ∧ ∀ g : G, g ≠ 0 → (D ∩ D.image (· + g)).card = lam

def IsHadamardDifferenceSet {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (u : ℕ) : Prop :=
  IsDifferenceSet D (4 * u ^ 2) (2 * u ^ 2 - u) (u ^ 2 - u)

def LanderConjecture : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (D : Finset G) (v k lam p : ℕ),
    IsDifferenceSet D v k lam → 1 < k → 2 * k < v → p.Prime → p ∣ v → p ∣ k - lam →
      ∀ P : Sylow p (Multiplicative G), ¬ IsCyclic P

def FLSSQuestion (a : ℕ) : Prop :=
  ∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (_ : DecidableEq H),
    Fintype.card H = 2 ^ (2 * a) ∧
      ∃ (D : Finset (ZMod 9 × H)) (u : ℕ), IsHadamardDifferenceSet D u

abbrev HGroup : Type := (Fin 3 → ZMod 8) × (Fin 5 → ZMod 2)

abbrev GGroup : Type := ZMod 9 × HGroup

abbrev GroupRing : Type := AddMonoidAlgebra ℤ GGroup

noncomputable def bracket (g : GGroup) : GroupRing := AddMonoidAlgebra.single g 1

noncomputable def invol : GroupRing →+* GroupRing :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (negAddMonoidHom : GGroup →+ GGroup)

def aug (Y : GroupRing) : ℤ := ∑ g : GGroup, Y.coeff g

abbrev A : AddSubgroup HGroup := (nsmulAddMonoidHom 2 : HGroup →+ HGroup).ker

noncomputable instance : Fintype (AddChar A ℤˣ) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun ν : AddChar A ℤˣ => (ν : A → ℤˣ)) DFunLike.coe_injective)

noncomputable def E (ν : AddChar A ℤˣ) : GroupRing :=
  ∑ a : A, (ν a : ℤ) • bracket (0, (a : HGroup))

noncomputable def T : GroupRing := ∑ b ∈ ({0, 3, 6} : Finset (ZMod 9)), bracket (b, 0)

abbrev V : Type := Fin 3 → ZMod 2

abbrev Label : Type := V × (Fin 5 → ZMod 2)

abbrev U : Type := Fin 3 → ZMod 4

abbrev Point : Type := ZMod 9 × U

def triple (P : Point) : Finset Point := {P, P + (3, 0), P + (6, 0)}

def markedPoint {I J : Type*} (P : I → Point) (R : J → Point) : I ⊕ J × Fin 2 → Point :=
  Sum.elim P fun m => R m.1 + (![3, 6] m.2, 0)

def red (d : U) : V := fun i => ((d i).val : ZMod 2)

def pt (x b : V) : U := fun i => ((x i).val : ZMod 4) + 2 * ((b i).val : ZMod 4)

def pair {M : Type*} [AddGroup M] [DecidableEq M] (c d : M) : Finset M := {c + d, c - d}

def mul8 (x y : V) : V :=
  ![x 0 * y 0 + (x 1 * y 2 + x 2 * y 1),
    x 0 * y 1 + x 1 * y 0 + (x 1 * y 2 + x 2 * y 1) + x 2 * y 2,
    x 0 * y 2 + x 1 * y 1 + x 2 * y 0 + x 2 * y 2]

def one8 : V := ![1, 0, 0]

def centre (j : Fin 3) (c : V) : U := ![pt 0 c, pt c 0, pt c c] j

def slopePoints : Finset U :=
  (Finset.univ.filter fun m : V × V => m.1 ≠ 0 ∧ m.2 ≠ 0 ∧ m.2 ≠ one8).image
    fun m => pt m.1 (mul8 m.1 m.2)

def vecA : V := ![1, 0, 0]

def vecB : V := ![0, 1, 0]

def vecE : V := ![0, 0, 1]

def setR : Finset V := Finset.univ.filter fun v => v ≠ 0 ∧ v ≠ vecE

def fiberPoints : Finset U := (setR ×ˢ (Finset.univ : Finset V)).image fun m => pt m.1 m.2

def embed (s : V) : Fin 5 → ZMod 2 := ![s 0, s 1, s 2, 0, 0]

end Lander
