module

public import SpherePack.Eigen
public import SpherePack.Defs

@[expose] public section

open MeasureTheory Real Module Metric Set
open scoped ENNReal
noncomputable section
namespace SpherePack.Conc

section Deform

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {m : ℕ} (H : Fin m → V →ₗ[ℝ] V)

omit [FiniteDimensional ℝ V] in
lemma comb_apply_inner (c : Fin m → ℝ) (v : V) :
    inner ℝ ((∑ k, c k • H k) v) v = ∑ k, c k * inner ℝ (H k v) v := by
  simp [LinearMap.sum_apply, sum_inner, real_inner_smul_left]

variable {H}

omit [FiniteDimensional ℝ V] in
lemma comb_symm (hH : IsDeformFamily H) (c : Fin m → ℝ) : (∑ k, c k • H k).IsSymmetric := by
  intro x y
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  exact Finset.sum_congr rfl fun k _ => by rw [hH.symm k x y]

omit [FiniteDimensional ℝ V] in
lemma comb_trace_sq (hH : IsDeformFamily H) (c : Fin m → ℝ) :
    LinearMap.trace ℝ V ((∑ k, c k • H k) ∘ₗ (∑ k, c k • H k)) = ∑ k, c k ^ 2 := by
  rw [← Module.End.mul_eq_comp, Finset.sum_mul_sum]
  simp_rw [smul_mul_assoc, mul_smul_comm, smul_smul, map_sum, map_smul, Module.End.mul_eq_comp,
    hH.orthonormal, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [sq]

end Deform

end SpherePack.Conc
