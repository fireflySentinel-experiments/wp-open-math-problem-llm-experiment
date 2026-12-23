module

public import SpherePack.Setup

@[expose] public section

open Module Real
noncomputable section
namespace SpherePack
namespace AsyAux

@[to_additive]
lemma prod_castLE {M : Type*} [CommMonoid M] {n b : ℕ} (hb : b ≤ n) (f : Fin n → M)
    (hf : ∀ j : Fin n, b ≤ j.val → f j = 1) : ∏ j, f j = ∏ j : Fin b, f (Fin.castLE hb j) := by
  have e : ∏ j : Fin b, f (Fin.castLE hb j) = ∏ j ∈ Finset.univ.map (Fin.castLEEmb hb), f j := by
    rw [Finset.prod_map]; rfl
  rw [e]
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro j _ hj
  apply hf
  by_contra h
  rw [not_le] at h
  exact hj (Finset.mem_map.mpr ⟨⟨j.val, h⟩, Finset.mem_univ _, by ext; simp⟩)

lemma card_line_mul_le (p k : ℕ) [Fact p.Prime] : Fintype.card (Line p k) * (p - 1) ≤ p ^ k := by
  have hinj : Function.Injective (fun x : Line p k × (ZMod p)ˣ => (x.2 : ZMod p) • x.1.1) := by
    rintro ⟨⟨ℓ, i, hi1, hi0⟩, u⟩ ⟨⟨ℓ', i', hi1', hi0'⟩, u'⟩ h
    simp only at h
    have hii : i = i' := by
      rcases lt_trichotomy i i' with hlt | heq | hgt
      · exfalso
        have := congr_fun h i
        simp only [Pi.smul_apply, smul_eq_mul, hi1, hi0' i hlt, mul_one, mul_zero] at this
        exact u.ne_zero this
      · exact heq
      · exfalso
        have := congr_fun h i'
        simp only [Pi.smul_apply, smul_eq_mul, hi1', hi0 i' hgt, mul_one, mul_zero] at this
        exact u'.ne_zero this.symm
    subst hii
    have huu : u = u' := by
      have := congr_fun h i
      simp only [Pi.smul_apply, smul_eq_mul, hi1, hi1', mul_one] at this
      exact Units.ext this
    subst huu
    have hℓ : ℓ = ℓ' := by
      funext m
      have := congr_fun h m
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact (Units.mul_right_inj u).mp this
    subst hℓ
    rfl
  have := Fintype.card_le_of_injective _ hinj
  rwa [Fintype.card_prod, ZMod.card_units, Fintype.card_fun, ZMod.card, Fintype.card_fin] at this

end AsyAux
end SpherePack
