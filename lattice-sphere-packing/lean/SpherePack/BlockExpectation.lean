module

public import SpherePack.BlockFamily
public import SpherePack.LatticeRiemann

@[expose] public section

open MeasureTheory Module
noncomputable section
namespace SpherePack.Blocks

private theorem mean_sum {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (M : Submodule ℤ W) [DiscreteTopology M]
    (A : Set W) {Ω : Type} [Fintype Ω] [Nonempty Ω] (L : Ω → Set W)
    (hsub : ∀ ω, L ω ⊆ M) (ρ P : ℝ)
    (hcard : ∀ x ∈ M, x ∈ A → ‖x‖ ≤ ρ →
      (Nat.card {ω : Ω // x ∈ L ω} : ℝ) = Fintype.card Ω * P)
    (φ : W → ℝ) (hφ : ∀ x, ρ ≤ ‖x‖ → φ x = 0) :
    (∑ ω, ∑ᶠ x ∈ L ω ∩ A, φ x) / Fintype.card Ω = P * ∑ᶠ x ∈ (M : Set W) ∩ A, φ x := by
  classical
  have hf : ((M : Set W) ∩ A ∩ Function.support φ).Finite :=
    (AvgLat.finite_active M φ ρ hφ).subset fun _ h => ⟨h.1.1, h.2⟩
  let F := hf.toFinset
  have hF (x : W) : x ∈ F ↔ (x ∈ M ∧ x ∈ A) ∧ φ x ≠ 0 := by
    simp only [F, Set.Finite.mem_toFinset, Set.mem_inter_iff, SetLike.mem_coe, Function.mem_support]
  have hsum (ω : Ω) : (∑ᶠ x ∈ L ω ∩ A, φ x) = ∑ x ∈ F, if x ∈ L ω then φ x else 0 := by
    rw [← Finset.sum_filter]
    apply finsum_mem_eq_sum_of_inter_support_eq
    ext x
    simp only [Set.mem_inter_iff, Finset.mem_coe, Function.mem_support, Finset.mem_filter, hF]
    constructor
    · rintro ⟨⟨hx, ha⟩, hn⟩
      exact ⟨⟨⟨⟨hsub ω hx, ha⟩, hn⟩, hx⟩, hn⟩
    · rintro ⟨⟨⟨⟨_, ha⟩, hn⟩, hx⟩, _⟩
      exact ⟨⟨hx, ha⟩, hn⟩
  have hm : (∑ᶠ x ∈ (M : Set W) ∩ A, φ x) = ∑ x ∈ F, φ x := by
    apply finsum_mem_eq_sum_of_inter_support_eq
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Function.mem_support, hF]
    tauto
  simp_rw [hsum]
  rw [hm, Finset.sum_comm, div_eq_iff (by exact_mod_cast Fintype.card_ne_zero (α := Ω)),
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨⟨hM, hA⟩, hn⟩ := (hF x).mp hx
  have h := hcard x hM hA (le_of_not_gt fun hgt => hn (hφ x hgt.le))
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, h]
  ring

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {G : Type} [CommGroup G] {ι : Type} [Fintype ι] [DecidableEq ι]
  {act : G →* (V ≃ₗᵢ[ℝ] V)} {Γ : Submodule ℤ V} (b : Blocks act Γ ι)

theorem section_expectation [DiscreteTopology Γ] {p : ℕ}
    (f : V ≃ₗ[ℝ] V) (hsup : ∀ x, b.supp (f x) = b.supp x)
    (S : Finset ι) (F : b.part S ≃ₗ[ℝ] b.part S)
    (hF : ∀ x : b.part S, (F x : V) = f x)
    (hd : |LinearMap.det F.toLinearMap| = (p : ℝ)⁻¹ ^ S.card)
    {Ω : Type} [Fintype Ω] [Nonempty Ω] (L : Ω → Submodule ℤ V)
    (hin : ∀ ω, ∀ v ∈ L ω, f.symm v ∈ Γ)
    (ρ : ℝ) (hcard : ∀ x ∈ Γ, ‖f x‖ ≤ ρ → (Nat.card {ω : Ω // f x ∈ L ω} : ℝ) =
      Fintype.card Ω * ((∏ i ∈ b.supp x, normalFactor (b.r i) p) * (p : ℝ)⁻¹ ^ (b.supp x).card))
    (φ : b.part S → ℝ) (hφ : ∀ x, ρ ≤ ‖x‖ → φ x = 0) :
    (∑ ω, ∑ᶠ x ∈ {x : b.part S | (x : V) ∈ L ω ∧ b.supp x = S}, φ x) / Fintype.card Ω =
      (∏ i ∈ S, normalFactor (b.r i) p) * (|LinearMap.det F.toLinearMap| *
        ∑ᶠ x ∈ ((b.sec S).map (F.toLinearMap.restrictScalars ℤ) : Set (b.part S)) ∩
          {x : b.part S | b.supp x = S}, φ x) := by
  classical
  let M := (b.sec S).map (F.toLinearMap.restrictScalars ℤ)
  have hlat := b.sections.2.2.2 S
  have : DiscreteTopology M := by
    let e := (Module.Free.chooseBasis ℤ (b.sec S)).ofZLatticeBasis ℝ (b.sec S)
    have he : Submodule.span ℤ (Set.range e) = b.sec S :=
      (Module.Free.chooseBasis ℤ (b.sec S)).ofZLatticeBasis_span ℝ (b.sec S)
    unfold M
    rw [← he, AvgLat.map_span]
    infer_instance
  rw [← mul_assoc, hd]
  refine mean_sum M {x : b.part S | b.supp x = S}
    (fun ω => {x : b.part S | (x : V) ∈ L ω}) ?_ ρ _ ?_ φ hφ
  · intro ω x hx
    refine ⟨F.symm x, ?_, F.apply_symm_apply x⟩
    have hpre : (F.symm x : V) = f.symm x := by
      apply f.injective
      rw [← hF, F.apply_symm_apply, f.apply_symm_apply]
    change (F.symm x : V) ∈ Γ
    rw [hpre]
    exact hin ω x hx
  · rintro _ ⟨x, hx, rfl⟩ hs hρ
    change b.supp (F x) = S at hs
    change ‖(F x : V)‖ ≤ ρ at hρ
    rw [hF, hsup] at hs
    rw [hF] at hρ
    have hc := hcard x hx hρ
    rw [hs, ← hF] at hc
    exact hc

end SpherePack.Blocks
