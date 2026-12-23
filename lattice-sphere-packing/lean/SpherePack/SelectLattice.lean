module

public import SpherePack.Averaging
public import SpherePack.MachAux

@[expose] public section

open MeasureTheory Real Module Metric
noncomputable section
namespace SpherePack

namespace Mach

theorem select_lattice {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (G : Type) [Group G] (act : G →* (V ≃ₗᵢ[ℝ] V)) (full : Set V)
    (B : ℝ) (hAvg : AveragingBound G act full B) (hd : 11 ≤ finrank ℝ V)
    (g : V → ℝ) (hg0 : ∀ v, 0 ≤ g v) (K : NNReal) (hgL : LipschitzWith K g)
    (hg2 : ∀ v, 2 < ‖v‖ → g v = 0)
    (I : ℝ) (hI : 0 < I) (hgI : ∫ v, g v ≤ vball (finrank ℝ V) * I)
    (hgW : ∀ W : Submodule ℝ V, 0 < finrank ℝ W →
      ∫ x : W, g x ≤ vball (finrank ℝ W) * I)
    (T τ₂ : ℝ) (hTpos : 0 < T) (hτ₂ : 0 < τ₂) (hτ₂T : τ₂ ≤ T)
    (hbudget : (I + T * Real.exp 1) / (finrank ℝ V * T) +
      (I + T * Real.exp 1) * B / τ₂ < 1) :
    ∃ L : Submodule ℤ V, ∃ (_ : DiscreteTopology L), IsZLattice ℝ L ∧
      ZLattice.covolume L = finrank ℝ V * vball (finrank ℝ V) ∧
      (∀ (g' : G), ∀ v ∈ L, act g' v ∈ L) ∧
      (∀ v ∈ L, v ≠ 0 → 1 < ‖v‖) ∧
      (∀ t : Finset V, (↑t : Set V) ⊆ (L : Set V) ∩ full →
        ∑ v ∈ t, g v ≤ T) ∧
      (∀ t : Finset V, (↑t : Set V) ⊆ (L : Set V) ∩ {v | v ≠ 0 ∧ v ∉ full} →
        ∑ v ∈ t, g v ≤ τ₂) := by
  classical
  obtain ⟨A, _, Wsub, Dα, hDαpos, hWpos, hsumA, hAvg'⟩ := hAvg
  set d := finrank ℝ V
  have hD : (11 : ℝ) ≤ d := by exact_mod_cast hd
  have hDpos : (0 : ℝ) < d := by linarith
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (show 0 < finrank ℝ V by omega)
  have hvb : 0 < vball d := vball_pos d
  set h : V → ℝ := bump (d : ℝ) with hh
  have hhlip : LipschitzWith (Real.toNNReal d) h := bump_lipschitz hDpos.le
  have hgc : Continuous g := hgL.continuous
  have h1d : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hDpos]; linarith
  have hhout : ∀ v : V, 2 < ‖v‖ → h v = 0 := fun v hv => bump_eq_zero hDpos (by linarith)
  set φ : V → ℝ := fun v => g v + T * h v with hφ
  have hφ0 : ∀ v, 0 ≤ φ v := fun v => add_nonneg (hg0 v) (mul_nonneg hTpos.le (bump_nonneg _ v))
  have hφL : LipschitzWith (K + Real.toNNReal (T * d)) φ := by
    apply LipschitzWith.of_dist_le_mul
    intro u w
    have h1 := hgL.dist_le_mul u w
    have h2 := hhlip.dist_le_mul u w
    rw [Real.coe_toNNReal _ hDpos.le] at h2
    rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity)]
    rw [Real.dist_eq] at h1 h2 ⊢
    calc |φ u - φ w| = |(g u - g w) + T * (h u - h w)| := by simp only [hφ]; ring_nf
      _ ≤ |g u - g w| + |T * (h u - h w)| := abs_add_le _ _
      _ = |g u - g w| + T * |h u - h w| := by rw [abs_mul, abs_of_pos hTpos]
      _ ≤ K * dist u w + T * (d * dist u w) := by gcongr
      _ = (K + T * d) * dist u w := by ring
  have hφ2 : ∀ v : V, 2 < ‖v‖ → φ v = 0 := by
    intro v hv
    simp only [hφ, hg2 v hv, hhout v hv, mul_zero, add_zero]

  have hd1 : 1 ≤ d := by omega
  have hφint : ∫ v, φ v ≤ vball d * I + T * (Real.exp 1 * vball d) := by
    have hgi : Integrable g := integrable_of_vanish hgc 2 hg2
    have hhi : Integrable h := integrable_of_vanish hhlip.continuous 2 hhout
    simp only [hφ]
    rw [integral_add hgi (hhi.const_mul T), integral_const_mul]
    gcongr
    exact integral_bump_le hd1 le_rfl
  have hφW : ∀ α, ∫ x : Wsub α, φ x ≤ vball (finrank ℝ (Wsub α)) * (I + T * Real.exp 1) := by
    intro α
    have : Nontrivial (Wsub α) := Module.nontrivial_of_finrank_pos (R := ℝ) (hWpos α)
    have hgWi : Integrable (fun x : Wsub α => g x) :=
      integrable_of_vanish (hgc.comp continuous_subtype_val) 2 (fun x hx => hg2 x hx)
    have hhW : (fun x : Wsub α => h x) = fun x : Wsub α => bump (d : ℝ) x := rfl
    have hhWi : Integrable (fun x : Wsub α => h x) := by
      rw [hhW]
      exact integrable_of_vanish (bump_lipschitz hDpos.le).continuous 2
        (fun x hx => bump_eq_zero hDpos (by linarith))
    have hdimW : finrank ℝ (Wsub α) ≤ d := Submodule.finrank_le _
    calc ∫ x : Wsub α, φ x = (∫ x : Wsub α, g x) + T * ∫ x : Wsub α, h x := by
          simp only [hφ]
          rw [integral_add hgWi (hhWi.const_mul T), integral_const_mul]
      _ ≤ vball (finrank ℝ (Wsub α)) * I + T * (Real.exp 1 * vball (finrank ℝ (Wsub α))) := by
          gcongr
          · exact hgW _ (hWpos α)
          · rw [hhW]; exact integral_bump_le hd1 hdimW
      _ = vball (finrank ℝ (Wsub α)) * (I + T * Real.exp 1) := by ring
  have hφA : ∑ α, (∫ x : Wsub α, φ x) / Dα α ≤ (I + T * Real.exp 1) * B := by
    calc ∑ α, (∫ x : Wsub α, φ x) / Dα α
        ≤ ∑ α, vball (finrank ℝ (Wsub α)) * (I + T * Real.exp 1) / Dα α :=
          Finset.sum_le_sum fun α _ => div_le_div_of_nonneg_right (hφW α) (hDαpos α).le
      _ = (I + T * Real.exp 1) * ∑ α, vball (finrank ℝ (Wsub α)) / Dα α := by
          rw [Finset.mul_sum]; congr 1; ext α; ring
      _ ≤ (I + T * Real.exp 1) * B := mul_le_mul_of_nonneg_left hsumA (by positivity)
  have hφV : (∫ x, φ x) / (d * vball d) ≤ (I + T * Real.exp 1) / d := by
    rw [div_le_iff₀ (by positivity)]
    refine hφint.trans (le_of_eq ?_)
    field_simp
  set a := (I + T * Real.exp 1) / ((d : ℝ) * T)
  set b := (I + T * Real.exp 1) * B / τ₂
  have hab : a + b < 1 := hbudget
  let r := (1 - (a + b)) / 4
  have hr : 0 < r := div_pos (sub_pos.mpr hab) (by norm_num)
  have hε : 0 < r * τ₂ := mul_pos hr hτ₂
  obtain ⟨Ω, _, _, L, hLZ, hcov, hLG, hY⟩ :=
    hAvg' 2 (r * τ₂) (by norm_num) hε (K + Real.toNNReal (T * d))
  obtain ⟨hYf, hYn⟩ := hY φ hφ0 hφL hφ2
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  obtain ⟨Xω, hXω⟩ : ∃ X : Ω → ℝ, X = fun ω => ∑ᶠ v ∈ (L ω : Set V) ∩ full, φ v := ⟨_, rfl⟩
  obtain ⟨Yω, hYω⟩ : ∃ Y : Ω → ℝ,
      Y = fun ω => ∑ᶠ v ∈ (L ω : Set V) ∩ {v | v ≠ 0 ∧ v ∉ full}, φ v := ⟨_, rfl⟩
  have hXnn : ∀ ω, 0 ≤ Xω ω := fun ω => by
    rw [hXω]; exact finsum_nonneg fun v => finsum_nonneg fun _ => hφ0 v
  have hYnn : ∀ ω, 0 ≤ Yω ω := fun ω => by
    rw [hYω]; exact finsum_nonneg fun v => finsum_nonneg fun _ => hφ0 v
  have hsum : ∑ ω, (Xω ω / T + Yω ω / τ₂) < ∑ _ω : Ω, (1 : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    have h1 : (∑ ω, Xω ω) / T ≤ Fintype.card Ω * (a + r) := by
      rw [div_le_iff₀ hTpos, mul_assoc, hXω]
      refine hYf.trans (mul_le_mul_of_nonneg_left ?_ hΩ.le)
      rw [add_mul, show a * T = (I + T * Real.exp 1) / d by
        dsimp [a]; field_simp]
      exact add_le_add hφV (mul_le_mul_of_nonneg_left hτ₂T hr.le)
    have h2 : (∑ ω, Yω ω) / τ₂ ≤ Fintype.card Ω * (b + r) := by
      rw [div_le_iff₀ hτ₂, mul_assoc, hYω]
      refine hYn.trans (mul_le_mul_of_nonneg_left ?_ hΩ.le)
      rw [add_mul, show b * τ₂ = (I + T * Real.exp 1) * B by
        dsimp [b]; rw [div_mul_cancel₀ _ hτ₂.ne']]
      exact add_le_add hφA le_rfl
    refine (add_le_add h1 h2).trans_lt ?_
    rw [← mul_add]
    exact mul_lt_of_lt_one_right hΩ (by dsimp [r]; linarith only [hab])
  obtain ⟨ω, -, hω⟩ := Finset.exists_lt_of_sum_lt hsum
  obtain ⟨hDisc, hZL⟩ := hLZ ω
  have hXT : 0 ≤ Xω ω / T := div_nonneg (hXnn ω) hTpos.le
  have hYT : 0 ≤ Yω ω / τ₂ := div_nonneg (hYnn ω) hτ₂.le
  have hXlt : Xω ω < T := by
    have : Xω ω / T < 1 := by linarith
    rwa [div_lt_one hTpos] at this
  have hYlt : Yω ω < τ₂ := by
    have : Yω ω / τ₂ < 1 := by linarith
    rwa [div_lt_one hτ₂] at this

  have hsub : ∀ S : Set V, ∀ t : Finset V, (↑t : Set V) ⊆ (L ω : Set V) ∩ S →
      ∑ v ∈ t, φ v ≤ ∑ᶠ v ∈ (L ω : Set V) ∩ S, φ v := by
    intro S t ht
    have hfinF : ((L ω : Set V) ∩ S ∩ closedBall 0 2).Finite :=
      (finite_inter_closedBall (L ω) 2).subset (fun v hv => ⟨hv.1.1, hv.2⟩)
    have heq : ∑ᶠ v ∈ (L ω : Set V) ∩ S, φ v = ∑ v ∈ t ∪ hfinF.toFinset, φ v := by
      apply finsum_mem_eq_sum_of_subset
      · intro v hv
        simp only [Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_union]
        right
        refine ⟨hv.1, ?_⟩
        rw [mem_closedBall_zero_iff]
        by_contra hc
        exact hv.2 (hφ2 v (not_le.1 hc))
      · intro v hv
        simp only [Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_union] at hv
        rcases hv with hv | hv
        · exact ht hv
        · exact hv.1
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun v _ _ => hφ0 v)
  have hXω' : Xω ω = ∑ᶠ v ∈ (L ω : Set V) ∩ full, φ v := by rw [hXω]
  have hYω' : Yω ω = ∑ᶠ v ∈ (L ω : Set V) ∩ {v | v ≠ 0 ∧ v ∉ full}, φ v := by rw [hYω]
  refine ⟨L ω, hDisc, hZL, hcov ω, hLG ω, ?_, ?_, ?_⟩
  · intro v hv hv0
    by_contra h1
    push Not at h1
    have hφv : T ≤ φ v := by
      simp only [hφ, hh, bump_eq_one hDpos.le h1, mul_one]
      linarith [hg0 v]
    by_cases hvf : v ∈ full
    · have := hsub full {v} (by simpa using ⟨hv, hvf⟩)
      rw [Finset.sum_singleton, ← hXω'] at this
      linarith
    · have := hsub {v | v ≠ 0 ∧ v ∉ full} {v} (by simpa using ⟨hv, hv0, hvf⟩)
      rw [Finset.sum_singleton, ← hYω'] at this
      linarith
  · intro t ht
    calc ∑ v ∈ t, g v ≤ ∑ v ∈ t, φ v :=
          Finset.sum_le_sum fun v _ => le_add_of_nonneg_right (mul_nonneg hTpos.le (bump_nonneg _ v))
      _ ≤ Xω ω := hXω' ▸ hsub full t ht
      _ ≤ T := hXlt.le
  · intro t ht
    calc ∑ v ∈ t, g v ≤ ∑ v ∈ t, φ v :=
          Finset.sum_le_sum fun v _ => le_add_of_nonneg_right (mul_nonneg hTpos.le (bump_nonneg _ v))
      _ ≤ Yω ω := hYω' ▸ hsub _ t ht
      _ ≤ τ₂ := hYlt.le

end Mach
end SpherePack
