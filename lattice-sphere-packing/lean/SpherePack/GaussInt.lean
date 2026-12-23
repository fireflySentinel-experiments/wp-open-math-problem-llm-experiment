module

public import Mathlib

@[expose] public section

open MeasureTheory Real
noncomputable section
namespace SpherePack.Conc

variable {m : ℕ}

lemma integral_exp_neg_mul_sq_add {b : ℝ} (hb : 0 < b) (a : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-b * x ^ 2 + a * x)) ∧
    ∫ x : ℝ, Real.exp (-b * x ^ 2 + a * x) = √(π / b) * Real.exp (a ^ 2 / (4 * b)) := by
  have hfun : (fun x : ℝ => Real.exp (-b * x ^ 2 + a * x)) =
      fun x => Real.exp (a ^ 2 / (4 * b)) * Real.exp (-b * (x - a / (2 * b)) ^ 2) := by
    ext x
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hfun]
  refine ⟨((integrable_exp_neg_mul_sq hb).comp_sub_right (a / (2 * b))).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => Real.exp (-b * x ^ 2)) (a / (2 * b)),
    integral_gaussian, mul_comm]

lemma lintegral_gauss_quad {m : ℕ} {b : ℝ} (hb : 0 < b) (a : Fin m → ℝ) :
    ∫⁻ ξ : Fin m → ℝ, ENNReal.ofReal (Real.exp (∑ k, (-b * (ξ k) ^ 2 + a k * ξ k))) =
      ENNReal.ofReal (∏ k, (√(π / b) * Real.exp (a k ^ 2 / (4 * b)))) := by
  have hfun : (fun ξ : Fin m → ℝ => Real.exp (∑ k, (-b * (ξ k) ^ 2 + a k * ξ k))) =
      fun ξ => ∏ k, (fun k (x : ℝ) => Real.exp (-b * x ^ 2 + a k * x)) k (ξ k) := by
    ext ξ
    rw [Real.exp_sum]
  have hi : Integrable (fun ξ : Fin m → ℝ => Real.exp (∑ k, (-b * (ξ k) ^ 2 + a k * ξ k))) := by
    rw [hfun]
    exact Integrable.fintype_prod (f := fun k (x : ℝ) => Real.exp (-b * x ^ 2 + a k * x))
      (μ := fun _ => volume) (fun k => (integral_exp_neg_mul_sq_add hb (a k)).1)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), hfun]
  congr 1
  have := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (ι := Fin m) (E := fun _ => ℝ)
    (fun k (x : ℝ) => Real.exp (-b * x ^ 2 + a k * x))
  refine this.trans ?_
  exact Finset.prod_congr rfl fun k _ => (integral_exp_neg_mul_sq_add hb (a k)).2

end SpherePack.Conc
