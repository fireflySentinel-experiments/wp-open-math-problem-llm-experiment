module

public import SpherePack.Blocks

@[expose] public section

open Matrix
noncomputable section
namespace SpherePack.Blocks

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Type} [CommGroup G] {ι : Type}
  {act : G →* (V ≃ₗᵢ[ℝ] V)} {Γ : Submodule ℤ V} (b : Blocks act Γ ι)

private theorem block_eq_one_of_fixed (i : ι) (g : G) (x : Fin (b.a i) → ℝ) (hx : x ≠ 0)
    (h : ((b.A i g).map Int.cast) *ᵥ x = x) : b.A i g = 1 := by
  have hdet : (b.A i g - 1).det = 0 := by
    have hd : ((Int.castRingHom ℝ).mapMatrix (b.A i g - 1)).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hx, ?_⟩
      rw [map_sub, map_one, sub_mulVec, one_mulVec]
      exact sub_eq_zero.mpr h
    rw [← RingHom.map_det] at hd
    change (((b.A i g - 1).det : ℤ) : ℝ) = 0 at hd
    exact Int.cast_eq_zero.mp hd
  obtain ⟨y, hy, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at he
  obtain ⟨t, ht⟩ := b.irreducible i y hy
  apply sub_eq_zero.mp
  apply Matrix.ext
  intro j k
  have hrow : (b.A i g - 1) j = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero ht
    funext r
    change (b.A i (t r) *ᵥ y) ⬝ᵥ ((b.A i g - 1) j) = 0
    rw [dotProduct_comm]
    change ((b.A i g - 1) *ᵥ (b.A i (t r) *ᵥ y)) j = 0
    rw [sub_mulVec, one_mulVec, mulVec_mulVec, ← map_mul, mul_comm g, map_mul,
      ← mulVec_mulVec, he, sub_self]
    rfl
  exact congrFun hrow k

theorem free_orbits [Fintype G] [Fintype ι] [Nonempty ι] (hodd : Odd (Fintype.card G)) (hf : Function.Injective act) :
    (∀ v ∈ b.full, ∀ g, act g v ∈ b.full) ∧ (∀ v ∈ b.full, -v ∈ b.full) ∧
    (∀ v ∈ b.full, Function.Injective (fun p : G × Bool =>
      (if p.2 then (-1 : ℝ) else 1) • act p.1 v)) := by
  classical
  have hfull (v : V) : v ∈ b.full ↔ ∀ i, b.e v i ≠ 0 := by
    simp [full, supp, Finset.eq_univ_iff_forall]
  have hmul (g h : G) (v : V) : act (g * h) v = act g (act h v) := by
    rw [map_mul]
    rfl
  have hone (v : V) : act 1 v = v := by rw [map_one]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro v hv g
    refine (hfull _).mpr fun i hi => (hfull v).mp hv i ?_
    funext k
    have he := b.equivariant g⁻¹ (act g v) i k
    rw [← hmul, inv_mul_cancel, hone, hi] at he
    simpa using he
  · intro v hv
    simpa [hfull] using hv
  · intro v hv
    have hfix (g : G) (hg : act g v = v) : g = 1 := by
      apply hf
      ext w
      rw [hone]
      apply b.e.injective
      funext i k
      obtain ⟨l, hl⟩ := Function.ne_iff.mp ((hfull v).mp hv i)
      have ha : b.A i g = 1 := b.block_eq_one_of_fixed i g (b.e v i l) hl (by
        rw [← b.equivariant, hg])
      rw [b.equivariant, ha, Matrix.map_one Int.cast (by simp) (by simp), one_mulVec]
    have hneg (g : G) (hg : act g v = -v) : False := by
      have hsq : g ^ 2 = 1 := hfix _ (by rw [pow_two, hmul, hg, map_neg, hg, neg_neg])
      obtain ⟨n, hn⟩ := hodd
      have h1 : g ^ Fintype.card G = 1 := pow_card_eq_one
      rw [hn, pow_succ, pow_mul, hsq, one_pow, one_mul] at h1
      rw [h1, hone] at hg
      have hzero : (2 : ℝ) • v = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp hg
      have hz : v = 0 := (smul_eq_zero.mp hzero).resolve_left two_ne_zero
      exact (hfull v).mp hv (Classical.arbitrary ι) (by simp [hz])
    rintro ⟨g, a⟩ ⟨h, c⟩ he
    have he' := congrArg (act h⁻¹) he
    simp only [map_smul, ← hmul, inv_mul_cancel, hone] at he'
    cases a <;> cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true, one_smul,
      neg_smul, neg_inj] at he'
    · rw [inv_mul_eq_one.mp (hfix _ he')]
    · exact (hneg _ he').elim
    · exact (hneg _ (neg_eq_iff_eq_neg.mp he')).elim
    · rw [inv_mul_eq_one.mp (hfix _ he')]

end SpherePack.Blocks
