module

public import SpherePack.Blocks

@[expose] public section

open MeasureTheory
namespace SpherePack.Blocks

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {G : Type} [CommGroup G]
  {ι : Type} [Fintype ι] [DecidableEq ι] {act : G →* (V ≃ₗᵢ[ℝ] V)} {Γ : Submodule ℤ V}
  (b : Blocks act Γ ι)

theorem family_sum {p : ℕ} (f : V ≃ₗ[ℝ] V)
    (hf : ∀ x, b.supp (f x) = b.supp x)
    (Ω : Type) [Fintype Ω] [Nonempty Ω] (L : Ω → Submodule ℤ V)
    [DiscreteTopology Γ] (hin : ∀ ω, ∀ v ∈ L ω, f.symm v ∈ Γ)
    {ρ ε : ℝ} (hε : 0 < ε) (hcard : ∀ x ∈ Γ, ‖f x‖ ≤ ρ →
      (Nat.card {ω : Ω // f x ∈ L ω} : ℝ) ≤ Fintype.card Ω * (p : ℝ)⁻¹ ^ (b.supp x).card)
    (φ : V → ℝ) (hφ : ∀ v, 0 ≤ φ v) (hρ : ∀ v, ρ < ‖v‖ → φ v = 0)
    (hriemann : (∀ A : Finset V, (∀ u ∈ A, u ∈ Γ) →
        (p : ℝ)⁻¹ ^ Fintype.card ι * ∑ u ∈ A, φ (f u) ≤ (∫ x, φ x) / ZLattice.covolume Γ + ε / (2 ^ Fintype.card ι)) ∧
      (∀ S : Finset ι, ∀ A : Finset V, (∀ u ∈ A, u ∈ Γ ∧ u ∈ b.part S) →
        (p : ℝ)⁻¹ ^ S.card * ∑ u ∈ A, φ (f u) ≤ (∫ x : b.part S, φ x) / b.vol S + ε / (2 ^ Fintype.card ι))) :
    (∑ ω, ∑ᶠ v ∈ (L ω : Set V) ∩ b.full, φ v) ≤
      Fintype.card Ω * ((∫ x, φ x) / ZLattice.covolume Γ + ε) ∧
    (∑ ω, ∑ᶠ v ∈ (L ω : Set V) ∩ {v | v ≠ 0 ∧ v ∉ b.full}, φ v) ≤
      Fintype.card Ω * ((∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.Nonempty ∧ S ≠ Finset.univ),
        (∫ x : b.part S, φ x) / b.vol S) + ε) := by
  classical
  have hfin : Set.Finite {u : V | u ∈ Γ ∧ ‖f u‖ ≤ ρ} := by
    have hc := (isCompact_closedBall (0 : V) ρ).image
      (LinearMap.continuous_of_finiteDimensional f.symm.toLinearMap)
    have hclosed : IsClosed (Γ : Set V) := by
      have : DiscreteTopology Γ.toAddSubgroup := inferInstanceAs (DiscreteTopology Γ)
      exact AddSubgroup.isClosed_of_discreteTopology (U := Γ.toAddSubgroup)
    refine (Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      hc.isBounded hclosed).subset ?_
    rintro u ⟨hu, hfu⟩
    exact ⟨⟨f u, mem_closedBall_zero_iff.mpr hfu, f.symm_apply_apply u⟩, hu⟩
  let F := hfin.toFinset
  have hF (u : V) : u ∈ F ↔ u ∈ Γ ∧ ‖f u‖ ≤ ρ := by simp [F]
  let δ := ε / (2 ^ Fintype.card ι)
  have hall (T : Finset (Finset ι)) (I : Finset ι → ℝ)
      (hI : ∀ S ∈ T, ∀ A : Finset V, (∀ u ∈ A, u ∈ Γ ∧ b.supp u = S) →
        (p : ℝ)⁻¹ ^ S.card * ∑ u ∈ A, φ (f u) ≤ I S + δ) :
      (∑ ω, ∑ᶠ v ∈ (L ω : Set V) ∩ {v | b.supp v ∈ T}, φ v) ≤
        Fintype.card Ω * ((∑ S ∈ T, I S) + ε) := by
    let D := F.filter fun u => b.supp u ∈ T
    have hD (u : V) : u ∈ D ↔ (u ∈ Γ ∧ ‖f u‖ ≤ ρ) ∧ b.supp u ∈ T := by
      simp only [D, Finset.mem_filter, hF]
    have hsum (ω : Ω) : (∑ᶠ v ∈ (L ω : Set V) ∩ {v | b.supp v ∈ T}, φ v) =
        ∑ u ∈ D, if f u ∈ L ω then φ (f u) else 0 := by
      rw [← Finset.sum_filter, finsum_mem_eq_sum_of_inter_support_eq φ
        (t := (D.filter fun u => f u ∈ L ω).image f)]
      · exact Finset.sum_image (fun _ _ _ _ h => f.injective h)
      ext v
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, Finset.mem_coe,
        Finset.mem_image, Finset.mem_filter, hD]
      constructor
      · rintro ⟨⟨hv, hs⟩, hφv⟩
        have hn : ‖v‖ ≤ ρ := le_of_not_gt fun h => hφv (hρ _ h)
        refine ⟨⟨f.symm v, ⟨⟨⟨hin ω v hv, ?_⟩, ?_⟩, ?_⟩, f.apply_symm_apply v⟩, hφv⟩
        · rwa [f.apply_symm_apply]
        · rwa [← hf, f.apply_symm_apply]
        · rwa [f.apply_symm_apply]
      · rintro ⟨⟨u, ⟨⟨_, hs⟩, hu⟩, rfl⟩, hφu⟩
        exact ⟨⟨hu, by rwa [hf]⟩, hφu⟩
    simp_rw [hsum]
    rw [Finset.sum_comm]
    have hcount (u : V) (hu : u ∈ D) :
        (∑ ω, if f u ∈ L ω then φ (f u) else 0) ≤
        Fintype.card Ω * ((p : ℝ)⁻¹ ^ (b.supp u).card * φ (f u)) := by
      obtain ⟨⟨huΓ, hun⟩, _⟩ := (hD u).mp hu
      have h := hcard u huΓ hun
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h (hφ _)
    refine (Finset.sum_le_sum hcount).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hm : ∀ u ∈ D, b.supp u ∈ T := fun u hu => ((hD u).mp hu).2
    rw [← Finset.sum_fiberwise_of_maps_to hm]
    refine (Finset.sum_le_sum (g := fun S => I S + δ) ?_).trans ?_
    · intro S hS
      refine le_trans (le_of_eq ?_) (hI S hS (D.filter fun u => b.supp u = S) ?_)
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [(Finset.mem_filter.mp hu).2]
      · intro u hu
        obtain ⟨huD, huS⟩ := Finset.mem_filter.mp hu
        exact ⟨((hD u).mp huD).1.1, huS⟩
    · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      apply add_le_add_right
      have hc : (T.card : ℝ) ≤ 2 ^ Fintype.card ι := by
        have h := T.card_le_univ
        rw [Fintype.card_finset] at h
        exact_mod_cast h
      calc
        _ ≤ 2 ^ Fintype.card ι * δ := mul_le_mul_of_nonneg_right hc (by unfold δ; positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
  constructor
  · have h := hall {Finset.univ} (fun _ => (∫ x, φ x) / ZLattice.covolume Γ) (by
      intro S hS A hA
      rw [Finset.mem_singleton.mp hS, Finset.card_univ]
      exact hriemann.1 A fun u hu => (hA u hu).1)
    simpa only [Finset.mem_singleton, Finset.sum_singleton, full] using h
  · have hn (v : V) : (b.supp v).Nonempty ↔ v ≠ 0 := by
      constructor
      · rintro ⟨i, hi⟩ rfl
        simp [supp] at hi
      · intro hv
        by_contra h
        apply hv
        apply b.e.injective
        rw [map_zero]
        funext i
        by_contra hi
        exact h ⟨i, by simpa [supp] using hi⟩
    have h := hall (Finset.univ.filter fun S : Finset ι => S.Nonempty ∧ S ≠ Finset.univ)
      (fun S => (∫ x : b.part S, φ x) / b.vol S) (by
        intro S _ A hA
        apply hriemann.2 S A
        intro u hu
        obtain ⟨huΓ, hs⟩ := hA u hu
        refine ⟨huΓ, fun i hi => ?_⟩
        by_contra hne
        exact hi (hs ▸ (show i ∈ b.supp u by simpa [supp] using hne)))
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hn, full, Set.mem_ofPred_eq,
      ne_eq] using h

end SpherePack.Blocks
