module

public import SpherePack.BlockReduction
public import SpherePack.BlockDilation
public import SpherePack.BlockMean
public import SpherePack.Deformations
public import SpherePack.BlockOrbits
public import SpherePack.Machine
public import SpherePack.Packing
public import SpherePack.General
public import SpherePack.MainAux

@[expose] public section

open MeasureTheory Module Real Metric
noncomputable section
namespace SpherePack

private lemma density_estimate {ε δ M q C B : ℝ} (d : ℕ) (hδε : δ ≤ ε / 6)
    (hM : 0 < M) (hq : 0 < q) (hC : 0 < C) (hB : 0 < B)
    (hcov : C ≤ Real.exp (1 + 6 * δ) * B / (q * M)) :
    (1 - ε) * M * q / Real.exp 1 ≤ (2 : ℝ) ^ d * ((1 / 2) ^ d * B / C) := by
  have h : 1 - ε ≤ Real.exp (-(6 * δ)) := by linarith [Real.add_one_le_exp (-(6 * δ))]
  calc
    _ ≤ Real.exp (-(6 * δ)) * M * q / Real.exp 1 := by gcongr
    _ = (2 : ℝ) ^ d * ((1 / 2) ^ d * B / (Real.exp (1 + 6 * δ) * B / (q * M))) := by
      rw [Real.exp_neg, Real.exp_add, one_div, inv_pow]
      field_simp
    _ ≤ _ := by gcongr

set_option maxHeartbeats 800000 in
theorem symmetric_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ d₀ : ℕ, ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V], d₀ ≤ finrank ℝ V →
    ∀ {G : Type} [CommGroup G] [Fintype G] (act : G →* (V ≃ₗᵢ[ℝ] V)),
    Odd (Fintype.card G) → Function.Injective act → Fintype.card G ≤ finrank ℝ V →
    ∀ (Γ : Submodule ℤ V) [DiscreteTopology Γ] [IsZLattice ℝ Γ], ZLattice.covolume Γ = 1 →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (b : RationalBlocks act Γ ι),
    (finrank ℝ V : ℝ) ^ ((19 : ℝ) / 10) ≤ finrank ℝ (Blocks.commutingForms act) →
    (∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ →
      (finrank ℝ (b.part S) : ℝ) * Real.log ((finrank ℝ V : ℝ) / finrank ℝ (b.part S)) +
        20 * Real.log (finrank ℝ V) * min (S.card : ℝ) (Sᶜ.card : ℝ) ≤
        2 * Real.log (b.vol S)) →
    (1 - ε) * Fintype.card G * finrank ℝ (Blocks.commutingForms act) / Real.exp 1 ≤
      (2 : ℝ) ^ finrank ℝ V * latticeDensity (finrank ℝ V) := by
  let δ := min (ε / 6) (1 / 12)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨d₁, hmach⟩ := ellipsoid_machine δ hδ (min_le_right _ _)
  refine ⟨max d₁ 100, ?_⟩
  intro V _ _ _ _ _ hd G _ _ act hodd hf hM Γ _ _ hΓ ι _ _ R hq hsec
  obtain ⟨b, hpart⟩ := R.integral_model
  let d := finrank ℝ V
  have hd100 : 100 ≤ d := le_of_max_le_right hd
  have hdpos : 0 < d := by omega
  have : Nonempty ι := by
    by_contra! he
    have hzero : d = 0 := by
      rw [show d = _ from b.e.finrank_eq, Module.finrank_pi_fintype]
      simp
    omega
  have hdR : (0 : ℝ) < d := by positivity
  let D := d * vball d
  have hD : 0 < D := mul_pos hdR (vball_pos d)
  let c := Real.exp (Real.log D / d)
  have hc : 0 < c := Real.exp_pos _
  have hcd : c ^ d = D := by
    rw [show c = Real.exp (Real.log D / d) from rfl, ← Real.exp_nat_mul,
        mul_div_cancel₀ _ hdR.ne', Real.exp_log hD]
  obtain ⟨L, hLd, hLl, b', hL, hsec'⟩ := b.dilate c hc
  rw [hΓ, mul_one, hcd] at hL
  have hAvg : AveragingBound G act b'.full (1 / (d : ℝ) ^ 3) := by
    apply b'.mean hd100 hL
    intro S hs hproper
    have hv : 0 < b.vol S := by
      let _ := b.sections.2.2.2 S
      exact ZLattice.covolume_pos (b.sec S) volume
    rw [(hsec' S).1, (hsec' S).2, Real.log_mul (pow_pos hc _).ne' hv.ne', Real.log_pow]
    have hvol : b.vol S = R.vol S := by
      exact congrArg (fun W : Submodule ℝ V =>
        ZLattice.covolume (Γ.comap (W.subtype.restrictScalars ℤ))) (hpart S)
    rw [hvol, hpart]
    refine (hsec S hs hproper).trans_eq ?_
    unfold c D d
    rw [Real.log_exp]
    ring
  obtain ⟨H, hH, hcomm⟩ := Blocks.orthonormal_deformations act
  obtain ⟨hf1, hf2, hf3⟩ := b'.free_orbits hodd hf
  obtain ⟨K, ⟨hKd, hKl⟩, hmin, hcov⟩ := hmach (V := V) (le_of_max_le_left hd)
    G act H hH hcomm hq (by exact_mod_cast hM) b'.full hf1 hf2 hf3 hAvg
  obtain ⟨P, hP⟩ := exists_packing_of_lattice (d := d) rfl K hmin
  rw [latticeDensity_eq_normLatticeDensity d hdpos]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_ciSup (normLatticeDensity_bddAbove d) P)
    (by positivity))
  unfold LatticePacking.density
  rw [hP, volume_ball_half_toReal d hdpos]
  exact density_estimate d (min_le_left _ _) (by exact_mod_cast Fintype.card_pos)
    ((Real.rpow_pos_of_pos hdR _).trans_le hq) (ZLattice.covolume_pos K volume) (vball_pos d) hcov

end SpherePack
