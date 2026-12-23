module

public import SpherePack.Symmetric
public import SpherePack.Realification

@[expose] public section

open Filter Topology Module
noncomputable section
namespace SpherePack

lemma growth_estimates (M q : ℕ → ℕ)
    (hM : Tendsto (fun d : ℕ => Real.log (M d) / Real.log d) atTop (𝓝 1))
    (hq : Tendsto (fun d : ℕ => Real.log (q d) / Real.log d) atTop (𝓝 2)) :
    ∀ᶠ d : ℕ in atTop, 0 < (M d : ℝ) ∧ 0 < (q d : ℝ) ∧
      (d : ℝ) ^ ((19 : ℝ) / 10) ≤ q d ∧
      Real.log d ≤ Real.log ((q d : ℝ) * d * M d) ∧
      Real.log ((q d : ℝ) * d * M d) ≤ 20 * Real.log d := by
  filter_upwards [eventually_gt_atTop 1, hM.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    hM.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),
    hq.eventually (lt_mem_nhds (by norm_num : (19:ℝ) / 10 < 2)),
    hq.eventually (gt_mem_nhds (by norm_num : (2:ℝ) < 3))] with d hd hM₁ hM₂ hq₁ hq₂
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hlog := Real.log_pos hd1
  have hlM := (lt_div_iff₀ hlog).mp hM₁
  have huM := (div_lt_iff₀ hlog).mp hM₂
  have hlq := (lt_div_iff₀ hlog).mp hq₁
  have huq := (div_lt_iff₀ hlog).mp hq₂
  have hm : 0 < (M d : ℝ) := by
    by_contra! hm
    rw [le_antisymm hm (by positivity), Real.log_zero] at hlM
    linarith
  have hq0 : 0 < (q d : ℝ) := by
    by_contra! hn
    rw [le_antisymm hn (by positivity), Real.log_zero] at hlq
    linarith
  refine ⟨hm, hq0, ?_, ?_⟩
  · rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hd0 _) hq0, Real.log_rpow hd0]
    exact hlq.le
  · rw [Real.log_mul (by positivity) hm.ne', Real.log_mul hq0.ne' hd0.ne']
    constructor <;> linarith

set_option maxHeartbeats 800000 in
theorem symmetric_packing (M q : ℕ → ℕ) (τ : ℕ → ℝ)
    (hM : Tendsto (fun d : ℕ => Real.log (M d) / Real.log d) atTop (𝓝 1))
    (hq : Tendsto (fun d : ℕ => Real.log (q d) / Real.log d) atTop (𝓝 2))
    (hτ : Tendsto (fun d : ℕ => τ d / Real.log d) atTop atTop)
    (h : ∀ᶠ d : ℕ in atTop,
      ∃ (G : Type) (_ : CommGroup G) (_ : Fintype G)
        (act : G →* (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
        (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (_ : DiscreteTopology Γ)
        (_ : IsZLattice ℝ Γ) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
        (b : RationalDecomposition act Γ ι),
        Fintype.card G = M d ∧ Odd (M d) ∧ M d < d ∧ Function.Injective act ∧
        ZLattice.covolume Γ = 1 ∧ finrank ℝ (Blocks.commutingForms act) = q d ∧
        ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ →
          (finrank ℝ (b.part S) : ℝ) * Real.log ((d : ℝ) / finrank ℝ (b.part S)) +
            τ d * min (S.card : ℝ) (Sᶜ.card : ℝ) ≤ 2 * Real.log (b.vol S)) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ d : ℕ in atTop,
      (1 - η d) * M d * q d / Real.exp 1 ≤ (2 : ℝ) ^ d * latticeDensity d := by
  let a := fun d => (2 : ℝ) ^ d * latticeDensity d
  let c := fun d => (M d : ℝ) * q d / Real.exp 1
  have hg := growth_estimates M q hM hq
  have hc : ∀ᶠ d : ℕ in atTop, 0 < c d := by
    filter_upwards [hg] with d hd
    exact div_pos (mul_pos hd.1 hd.2.1) (Real.exp_pos _)
  refine ⟨fun d => max 0 (1 - a d / c d), tendsto_order.mpr ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    exact Eventually.of_forall fun _ => hx.trans_le (le_max_left _ _)
  · intro ε hε
    obtain ⟨d₀, hb⟩ := symmetric_bound (ε / 2) (by positivity)
    filter_upwards [h, hg, hc, hτ.eventually (eventually_ge_atTop 20),
      eventually_ge_atTop d₀, eventually_gt_atTop 1] with d hdata hd hcd ht hd₀ hd1
    obtain ⟨G, hG, hF, act, Γ, hΓd, hΓl, ι, hι, hdec, b, hcard, ho, hlt, hf, hΓ, hdim, hS⟩ := hdata
    obtain ⟨R, hp⟩ := b.extend
    have he : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
    have hτ' : 20 * Real.log d ≤ τ d :=
      (le_div_iff₀ (Real.log_pos (by exact_mod_cast hd1 : (1:ℝ) < d))).mp ht
    have hbound := hb (V := EuclideanSpace ℝ (Fin d)) (he.symm ▸ hd₀) act (hcard.symm ▸ ho)
      hf (by rw [he, hcard]; exact hlt.le) Γ hΓ R (by rw [he, hdim]; exact hd.2.2.1)
    rw [he, hcard, hdim] at hbound
    have hh : (1 - ε / 2) * c d ≤ a d := by
      unfold c a
      rw [← mul_div_assoc, ← mul_assoc]
      apply hbound
      intro S hn hu
      have hvol : R.vol S = b.vol S := congrArg (fun W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) =>
        ZLattice.covolume (Γ.comap (W.subtype.restrictScalars ℤ)) MeasureTheory.volume) (hp S)
      rw [hp, hvol]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hτ' (by positivity))).trans (hS S hn hu)
    have hratio := (le_div_iff₀ hcd).mpr hh
    exact max_lt hε (by linarith)
  · filter_upwards [hc] with d hcd
    have hl : (1 - max 0 (1 - a d / c d)) * c d ≤ a d := by
      rw [← le_div_iff₀ hcd]
      linarith [le_max_right (0 : ℝ) (1 - a d / c d)]
    simpa only [c, a, ← mul_div_assoc, ← mul_assoc] using hl

end SpherePack
