module

public import SpherePack.BlockSections
public import SpherePack.BlockScale
public import SpherePack.BlockWeights
public import SpherePack.BlockRiemann
public import SpherePack.BlockFamily
public import SpherePack.BlockSum
public import SpherePack.BlockProper

@[expose] public section

open Module MeasureTheory Real Filter
noncomputable section
namespace SpherePack.Blocks

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {G : Type} [CommGroup G] [Fintype G]
  {ι : Type} [Fintype ι] [DecidableEq ι] {act : G →* (V ≃ₗᵢ[ℝ] V)} {Γ : Submodule ℤ V}
  (b : Blocks act Γ ι)

theorem mean [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (hd : 100 ≤ finrank ℝ V)
    (hcov : ZLattice.covolume Γ = finrank ℝ V * vball (finrank ℝ V))
    (hsec : ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ →
      (finrank ℝ (b.part S) : ℝ) * Real.log ((finrank ℝ V : ℝ) / finrank ℝ (b.part S)) +
        20 * Real.log (finrank ℝ V) * min (S.card : ℝ) (Sᶜ.card : ℝ) ≤
        2 * (Real.log (b.vol S) - (finrank ℝ (b.part S) / (finrank ℝ V : ℝ)) *
          Real.log (finrank ℝ V * vball (finrank ℝ V)))) :
    AveragingBound G act b.full (1 / (finrank ℝ V : ℝ) ^ 3) := by
  obtain ⟨hc, hj, hdisc, hlat⟩ := b.sections
  have hpos (S : Finset ι) : 0 < b.vol S := by
    let _ := hlat S
    exact ZLattice.covolume_pos (b.sec S) volume
  refine ⟨{S : Finset ι // S.Nonempty ∧ S ≠ Finset.univ},
    Subtype.fintype (fun S : Finset ι => S.Nonempty ∧ S ≠ Finset.univ),
    fun α => b.part α.1, fun α => b.vol α.1, fun α => hpos α.1,
    fun α => lt_of_lt_of_le (by decide : 0 < 2) (hj α.1 α.2.1), ?_, ?_⟩
  · rw [← Finset.sum_subtype (Finset.univ.filter (fun S : Finset ι => S.Nonempty ∧ S ≠ Finset.univ))
      (fun S => by simp) (fun S => vball (finrank ℝ (b.part S)) / b.vol S)]
    exact proper_bound hd hc _ _ (fun S hs _ => ⟨hj S hs, Submodule.finrank_le _⟩)
      (fun S _ _ => hpos S) hsec
  intro ρ ε hρ hε K
  obtain ⟨f, F, hf, hF, hdV, hdS, h0⟩ := b.scaling
  obtain ⟨N, hN⟩ := eventually_atTop.mp (b.riemann_bound hdisc hlat f F hF hdV hdS h0
    ρ (ε / (2 ^ Fintype.card ι)) hρ (by positivity) K)
  obtain ⟨p, hprime, hpN, hindex, w, hw, he, hs⟩ := b.weights f hf ρ hρ N
  have hp := hprime.out.pos
  obtain ⟨Ω, hΩ, hn, L, hL, hcL, hG, hin, hcard⟩ :=
    b.hyperplane_family p hindex (f p) (hf p hp) (hdV p hp) w hw he ρ hs
  have hsup (x : V) : b.supp (f p x) = b.supp x := by
    classical
    ext i
    have hl : b.lam p i ≠ 0 := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp) _).ne'
    simp [supp, hf p hp, hl]
  refine ⟨Ω, hΩ, hn, L, hL, fun ω => (hcL ω).trans hcov, hG, ?_⟩
  intro φ hφ hK hρ'
  obtain ⟨hz, ht⟩ := b.family_sum (f p) hsup Ω L hin hε hcard φ hφ hρ' (hN p hpN φ hφ hK hρ')
  rw [hcov] at hz
  rw [Finset.sum_subtype (p := fun S : Finset ι => S.Nonempty ∧ S ≠ Finset.univ)
    (Finset.univ.filter (fun S : Finset ι => S.Nonempty ∧ S ≠ Finset.univ))
    (fun S => by simp) (fun S => (∫ x : b.part S, φ x) / b.vol S)] at ht
  exact ⟨hz, ht⟩

end SpherePack.Blocks
