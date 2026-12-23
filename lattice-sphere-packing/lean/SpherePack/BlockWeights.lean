module

public import SpherePack.BlockEigen
public import SpherePack.BlockShort

@[expose] public section

open Matrix Filter
noncomputable section
namespace SpherePack.Blocks

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {G : Type} [CommGroup G] [Fintype G]
  {ι : Type} [Fintype ι] {act : G →* (V ≃ₗᵢ[ℝ] V)} {Γ : Submodule ℤ V}
  (b : Blocks act Γ ι)

theorem weights
    (f : ℕ → V ≃ₗ[ℝ] V) (hf : ∀ p : ℕ, 0 < p → ∀ x i, b.e (f p x) i = b.lam p i • b.e x i)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ N : ℕ, ∃ (p : ℕ) (_ : Fact p.Prime), N ≤ p ∧ b.index < p ∧
      ∃ w : ∀ i, Fin (b.a i) → ZMod p, (∀ i, w i ≠ 0) ∧
      (∀ i (g : G), ∃ c : ZMod p, ∀ x : Fin (b.a i) → ℤ,
        (∑ j, w i j * (((b.A i g *ᵥ x) j : ℤ) : ZMod p)) = c * ∑ j, w i j * (x j : ZMod p)) ∧
      (∀ x : Γ, ‖f p x‖ ≤ ρ → ∀ i ∈ b.supp x,
        ∃ k, ∑ j, w i j * (b.z x i k j : ZMod p) ≠ 0) := by
  classical
  let E := b.e.toLinearMap.toContinuousLinearMap
  let C := ‖E‖ * ρ
  have hs := eventually_all.mpr fun i : ι =>
    nonzero_mod (b.apos i) (b.mult i) (b.A i) (b.irreducible i) C
  obtain ⟨L, hL⟩ := eventually_atTop.mp hs
  intro N
  obtain ⟨p, hp, hgt, hmod⟩ :=
    Nat.exists_prime_gt_modEq_one (N + b.index + L) (Fintype.card_ne_zero (α := G))
  let : Fact p.Prime := ⟨hp⟩
  have hd : Fintype.card G ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_lt.le).mp hmod.symm
  choose w hw he using fun i => eigen_mod (b.apos i) (b.A i) p hd
  refine ⟨p, inferInstance, by omega, by omega, w, hw, he, ?_⟩
  intro x hx i hi
  have hxi : b.e x i ≠ 0 := (Finset.mem_filter.mp hi).2
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hxi
  have hz : b.z x i k ≠ 0 := by
    intro hz
    apply hk
    funext j
    rw [b.integral, hz]
    simp
  refine ⟨k, hL p (by omega) i (w i) (hw i) (he i) (b.z x i k) hz ?_⟩
  intro j
  have hbound : ‖b.e (f p x) i k j‖ ≤ C := by
    calc
      _ ≤ ‖b.e (f p x) i k‖ := norm_le_pi_norm _ j
      _ ≤ ‖b.e (f p x) i‖ := norm_le_pi_norm _ k
      _ ≤ ‖E (f p x)‖ := norm_le_pi_norm _ i
      _ ≤ ‖E‖ * ‖f p x‖ := E.le_opNorm _
      _ ≤ C := mul_le_mul_of_nonneg le_rfl hx (norm_nonneg _) hρ.le
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [hf p hp.pos, Pi.smul_apply, Pi.smul_apply, norm_smul, b.integral,
    Real.norm_eq_abs, Real.norm_eq_abs, lam, abs_of_pos (Real.rpow_pos_of_pos hpR _),
    neg_div, Real.rpow_neg hpR.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hpR _),
    mul_comm _ C] at hbound
  exact hbound

end SpherePack.Blocks
