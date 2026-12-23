module

public import SpherePack.SPAux10

@[expose] public section

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPAux

open SPReg

variable {p k : ℕ} [hp : Fact p.Prime]

lemma int_mul_coefL {v : ℕ} (hvk : v ≤ k) (hv : 1 ≤ v) (G : (Fin v → ZMod p) → ℝ)
    (hG : ∀ y, ∃ m : ℤ, G y = m) (ℓ : Line p v) (t : ZMod p) :
    ∃ m : ℤ, (p : ℝ) ^ k * coefL ℓ G t = m := by
  choose f hf using hG
  refine ⟨p ^ (k - v + 1) * ∑ x ∈ univ.filter (fun x => dot p v ℓ.1 x = t), f x -
    p ^ (k - v) * ∑ x, f x, ?_⟩
  simp only [coefL, fibS, meanF, hf]
  push_cast
  have h1 : (p : ℝ) ^ k = (p : ℝ) ^ (k - v + 1) * (p : ℝ) ^ (v - 1) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (p : ℝ) ^ k = (p : ℝ) ^ (k - v) * (p : ℝ) ^ v := by
    rw [← pow_add]; congr 1; omega
  have hp0 := pow_ne_zero (v - 1) (p_ne' (p := p))
  have hp0' := pow_ne_zero v (p_ne' (p := p))
  rw [mul_sub]
  congr 1
  · rw [h1]; field_simp
  · rw [h2]; field_simp

end SPAux
end SpherePack
