module

public import Mathlib

@[expose] public section

open MeasureTheory Real Module
noncomputable section
namespace SpherePack

def vball (d : ℕ) : ℝ := √π ^ d / Real.Gamma (d / 2 + 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

structure IsDeformFamily {m : ℕ} (H : Fin m → V →ₗ[ℝ] V) : Prop where
  symm : ∀ k, (H k).IsSymmetric
  trace_zero : ∀ k, LinearMap.trace ℝ V (H k) = 0
  orthonormal : ∀ k l, LinearMap.trace ℝ V (H k ∘ₗ H l) = if k = l then 1 else 0

def bval {m : ℕ} (H : Fin m → V →ₗ[ℝ] V) (v : V) : ℝ :=
  √((m : ℝ) / 2) * (‖v‖ ^ 2 - 1) / √(∑ k, (inner ℝ (H k v) v) ^ 2)

end SpherePack
