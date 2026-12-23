module

public import SpherePack.BlockExpectation
public import SpherePack.BlockSupportLimit
public import SpherePack.BlockWeights

@[expose] public section

open Module MeasureTheory Filter Topology
noncomputable section
namespace SpherePack.Blocks

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {G : Type} [CommGroup G] [Fintype G]
  {ι : Type} [Fintype ι] [DecidableEq ι] {act : G →* (V ≃ₗᵢ[ℝ] V)} {Γ : Submodule ℤ V}
  (b : Blocks act Γ ι)

theorem average [DiscreteTopology Γ] [IsZLattice ℝ Γ] :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, Fintype (Ω n)) (_ : ∀ n, Nonempty (Ω n))
      (L : ∀ n, Ω n → Submodule ℤ V),
      (∀ n ω, ∃ _ : DiscreteTopology (L n ω), IsZLattice ℝ (L n ω)) ∧
      (∀ n ω (g : G), ∀ v ∈ L n ω, act g v ∈ L n ω) ∧
      (∀ n ω S, ZLattice.covolume ((L n ω).comap ((b.part S).subtype.restrictScalars ℤ)) = b.vol S) ∧
      ∀ S : Finset ι, S.Nonempty → ∀ φ : b.part S → ℝ,
        Bornology.IsBounded (Set.range φ) → HasCompactSupport φ → (∀ᵐ x, ContinuousAt φ x) →
        Tendsto (fun n => (∑ ω, ∑ᶠ x ∈ {x : b.part S | (x : V) ∈ L n ω ∧ b.supp x = S}, φ x) /
          Fintype.card (Ω n)) atTop (𝓝 ((∫ x, φ x) / b.vol S)) := by
  classical
  obtain ⟨f, F, hf, hF, hdV, hdS, h0⟩ := b.scaling
  have fam (n : ℕ) : ∃ p : ℕ, n ≤ p ∧ 0 < p ∧
      ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (L : Ω → Submodule ℤ V),
      (∀ ω, ∃ _ : DiscreteTopology (L ω), IsZLattice ℝ (L ω)) ∧
      (∀ ω (g : G), ∀ v ∈ L ω, act g v ∈ L ω) ∧
      (∀ ω S, ZLattice.covolume ((L ω).comap ((b.part S).subtype.restrictScalars ℤ)) = b.vol S) ∧
      (∀ ω, ∀ v ∈ L ω, (f p).symm v ∈ Γ) ∧
      (∀ x ∈ Γ, ‖f p x‖ ≤ (n : ℝ) + 1 → (Nat.card {ω : Ω // f p x ∈ L ω} : ℝ) =
        Fintype.card Ω * ((∏ i ∈ b.supp x, normalFactor (b.r i) p) * (p : ℝ)⁻¹ ^ (b.supp x).card)) := by
    obtain ⟨p, hprime, hpn, hindex, w, hw, he, hs⟩ := b.weights f hf (n + 1) (by positivity) n
    have hp := hprime.out.pos
    obtain ⟨Ω, hΩ, hn, L, hL, _, hG, hin, hvol, hcard⟩ :=
      b.hyperplane_family_exact p hindex (f p) (hf p hp) (hdV p hp) w hw he (n + 1) hs
    exact ⟨p, hpn, hp, Ω, hΩ, hn, L, hL, hG, hvol, hin, hcard⟩
  choose p hp hp0 Ω hΩ hne L hL hG hvol hin hcard using fam
  refine ⟨Ω, hΩ, hne, L, hL, hG, hvol, ?_⟩
  intro S _ φ hb hc hr
  have hpt : Tendsto p atTop atTop := tendsto_atTop_mono hp tendsto_id
  have hF0 (x : b.part S) : Tendsto (fun q => F S q x) atTop (𝓝 0) := by
    apply tendsto_subtype_rng.mpr
    simp only [hF, Submodule.coe_zero]
    exact h0 x
  have hR := (b.support_limit S (F S) hF0 φ hb hc hr).comp hpt
  have hP : Tendsto (fun n => ∏ i ∈ S, normalFactor (b.r i) (p n)) atTop (𝓝 1) := by
    simpa using (tendsto_finsetProd (f := fun i n => normalFactor (b.r i) (p n))
      (a := fun _ => 1) S (fun i _ => (tendsto_normalFactor (b.mult i)).comp hpt))
  have hlim := hP.mul hR
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  obtain ⟨R, _, hφ⟩ := hc.exists_pos_le_norm
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with n hn
  have hsup (x : V) : b.supp (f (p n) x) = b.supp x := by
    ext i
    have hl : b.lam (p n) i ≠ 0 := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hp0 n)) _).ne'
    simp [supp, hf _ (hp0 n), hl]
  exact (b.section_expectation (f (p n)) hsup S (F S (p n)) (hF S _)
    (hdS S _ (hp0 n)) (L n) (hin n) (n + 1) (hcard n) φ
    (fun x hx => hφ x (hn.trans (le_trans (le_add_of_nonneg_right zero_le_one) hx)))).symm

end SpherePack.Blocks
