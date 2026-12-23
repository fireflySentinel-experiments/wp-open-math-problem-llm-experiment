module

public import SpherePack.ParamsX
public import SpherePack.SPXBase

@[expose] public section

open Module MeasureTheory Real
noncomputable section
namespace SpherePack.X

open SPX

structure LocalLattice (p k u v : ℕ) [Fact p.Prime] where
  lattice : Submodule ℤ (FibE p k u v)
  scale : FibX p k u v → ℝ
  positive : ∀ y, 0 < scale y
  constant : ∀ ℓ κ t t', scale (Sum.inl (ℓ, κ, t)) = scale (Sum.inl (ℓ, κ, t'))
  lower : ∀ x ∈ fibR p k u v, ((p : ℝ) ^ k) • x ∈ lattice
  upper : ∀ x ∈ lattice, ((p : ℝ) ^ k) • x ∈ fibR p k u v
  invariant : ∀ a, ∀ x ∈ lattice,
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (fibTransl p k u v a) x ∈ lattice
  unimodular : ZLattice.covolume (E := ↥(fibSec p k u v Finset.univ true))
    ((scaled p k u v lattice scale).comap
      ((fibSec p k u v Finset.univ true).subtype.restrictScalars ℤ)) volume = 1

namespace LocalLattice

variable {p k u v : ℕ} [Fact p.Prime] (L : LocalLattice p k u v)

def H (𝓛 : Finset (Line p k)) (e : Bool) : ℝ :=
  Hsec p k u v (scaled p k u v L.lattice L.scale) 𝓛 e

theorem H_univ : L.H Finset.univ true = 0 := by
  unfold H Hsec
  rw [L.unimodular, Real.log_one, mul_zero]

end LocalLattice

structure ProductData (c : Config) (u : Finset (Fin c.n) → ℕ) where
  positive : ∀ I, 0 < u I
  pieces : ∀ (j : Fin c.n) (I : Finset (Fin c.n)), j ∈ I →
    LocalLattice (c.p j) (c.k j) (u (I.erase j)) (u I)

namespace ProductData

variable {c : Config} {u : Finset (Fin c.n) → ℕ} (D : ProductData c u)

def mult (_D : ProductData c u) (i : c.Comp) : ℕ := u (c.trivSet i)

def H (j : Fin c.n) (I : Finset (Fin c.n)) (𝓛 : Finset (Line (c.p j) (c.k j))) (e : Bool) : ℝ :=
  if hj : j ∈ I then (D.pieces j I hj).H 𝓛 e else 0

def IsGlued (Λ : Submodule ℤ (c.V D.mult)) : Prop :=
  (∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ) ∧
  ZLattice.covolume Λ = 1 ∧
  (∀ a x, x ∈ Λ → c.actV D.mult a x ∈ Λ) ∧
  ∃ (Λ₀ : Submodule ℤ (c.V D.mult)) (T : c.V D.mult ≃ₗ[ℝ] c.V D.mult),
    (∃ _ : DiscreteTopology Λ₀, IsZLattice ℝ Λ₀) ∧
    (∀ x ∈ c.Zint D.mult, (c.M : ℝ) • x ∈ Λ₀) ∧
    (∀ x ∈ Λ₀, (c.M : ℝ) • x ∈ c.Zint D.mult) ∧
    (∀ a x, x ∈ Λ₀ → c.actV D.mult a x ∈ Λ₀) ∧
    (∀ a x, T (c.actV D.mult a x) = c.actV D.mult a (T x)) ∧
    (∀ S x, T x ∈ c.VS D.mult S ↔ x ∈ c.VS D.mult S) ∧
    Λ = Λ₀.map (T.toLinearMap.restrictScalars ℤ)

end ProductData
end SpherePack.X
