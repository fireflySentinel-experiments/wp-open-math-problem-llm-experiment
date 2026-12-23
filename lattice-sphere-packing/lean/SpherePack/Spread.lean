module

public import SpherePack.SPXFAux28
public import SpherePack.SPXBAux1

@[expose] public section

open Finset Real
noncomputable section
namespace SpherePack.SPX

open SPXBAux SPXFAux LatGen

variable (p k : ℕ) [Fact p.Prime] (u v : ℕ)

abbrev fiberSection (Γ : Submodule ℤ (FibE p k u v)) (𝓛 : Finset (Line p k)) (e : Bool) :=
  Γ.comap ((fibSec p k u v 𝓛 e).subtype.restrictScalars ℤ)

private theorem section_of_MF (Γ : Submodule ℤ (FibE p k u v))
    (𝓛 : Finset (Line p k)) (e : Bool) [DiscreteTopology (MF p k u v Γ 𝓛 e)]
    [IsZLattice ℝ (MF p k u v Γ 𝓛 e)] :
    ∃ _ : DiscreteTopology (fiberSection p k u v Γ 𝓛 e),
      IsZLattice ℝ (fiberSection p k u v Γ 𝓛 e) := by
  classical
  let Φ := (φF p k u v 𝓛 e).toContinuousLinearEquiv
  have hL : fiberSection p k u v Γ 𝓛 e =
      ZLattice.comap ℝ (MF p k u v Γ 𝓛 e) Φ.symm.toLinearMap := by
    ext x
    show (x : FibE p k u v) ∈ Γ ↔ extF p k u v 𝓛 e ((φF p k u v 𝓛 e).symm x) ∈ Γ
    rw [← φF_apply, LinearEquiv.apply_symm_apply]
  exact zlat_of_eq hL

private theorem spread_copies {p k u v s : ℕ} [hp : Fact p.Prime] {β : ℝ}
    (hk : 16 ≤ k) (hu : 1 ≤ u)
    (hr : (v : ℝ) / u ≤ β / k * (p : ℝ) ^ (k - s))
    (hb : (k : ℝ) / u ≤ β) (hβ : β ≤ 1 / 4) :
    hcp p k 2 v s ≤ u ∧ (k : ℝ) * (hcp p k 2 v s : ℝ) ≤ 2 * β * u := by
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hpow : (0 : ℝ) < (p : ℝ) ^ (k - s) := pow_pos hpR _
  rw [div_le_iff₀ huR] at hb
  rw [div_le_iff₀ huR, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hkR] at hr
  have hv : (k : ℝ) * ((v : ℝ) / (p : ℝ) ^ (k - s)) ≤ β * u := by
    rw [← mul_div_assoc, div_le_iff₀ hpow]
    linarith only [hr]
  have hm : (hcp p k 2 v s : ℝ) ≤ (v : ℝ) / (p : ℝ) ^ (k - s) + 1 := by
    rw [hcp, ite_eq_right (by decide : (2 : ℕ) ≠ 1)]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hkm : (k : ℝ) * (hcp p k 2 v s : ℝ) ≤ 2 * β * u := by
    linarith only [mul_le_mul_of_nonneg_left hm hkR.le, hv, hb]
  refine ⟨?_, hkm⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hmu : (hcp p k 2 v s : ℝ) ≤ u :=
    calc
      _ ≤ (k : ℝ) * (hcp p k 2 v s : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) hk1
      _ ≤ 2 * β * u := hkm
      _ ≤ u := mul_le_of_le_one_left huR.le (by linarith)
  exact_mod_cast hmu

private theorem spread_empty {p k u v s : ℕ} [Fact p.Prime] [NeZero u] {η : ℝ}
    (hg : GoodL p k 2 u v s) :
    HfibG p k u v (fibLatQ' p k 2 u v s) (fibScale' p k 2 u v s η) ∅ false = 0 := by
  classical
  rw [Hfib_decomp hg]
  refine Finset.sum_eq_zero fun τ hτ => ?_
  have hw := vdim_pos hg (mem_Pcs.mp hτ)
  have hsec : secLs hg ∅ τ = ∅ := by simp [secLs]
  by_cases hA : isAtt p k 2 u v s τ.1 τ.2
  · rw [Hp_eq_att hg ∅ false hA, hsec, SPReg.Hlam]
    simp [SPAux.HR_empty hw, SPAux.zero_mem_lineSet, SPAux.card_lineSet]
  · rw [Hp_eq_natt hg ∅ false hA, hsec]
    simp [SPAux.HR_empty hw, SPAux.card_lineSet]

theorem proposition_5_3 :
    ∃ (p₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (p k : ℕ) [Fact p.Prime], p₀ ≤ p →
      16 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ ((2 : ℝ) / 3) →
      ∀ (u v s : ℕ) (η β : ℝ), 1 ≤ u → 2 ≤ s → 2 * s ≤ k → 0 ≤ η → η ≤ 1 / 4 →
        (v : ℝ) / u ≤ β / k * (p : ℝ) ^ (k - s) → (k : ℝ) / u ≤ β → β ≤ 1 / 4 →
        ∃ (Γ : Submodule ℤ (FibE p k u v)) (σ : FibX p k u v → ℝ),
          (∀ x ∈ fibR p k u v, ((p : ℝ) ^ k) • x ∈ Γ) ∧
          (∀ x ∈ Γ, ((p : ℝ) ^ k) • x ∈ fibR p k u v) ∧
          (∀ y, 0 < σ y) ∧
          (∀ ℓ κ t t', σ (Sum.inl (ℓ, κ, t)) = σ (Sum.inl (ℓ, κ, t'))) ∧
          (∀ x ∈ Γ, x ∈ fibSec p k u v univ true) ∧
          (∀ x ∈ scaled p k u v Γ σ, x ∈ fibSec p k u v univ true) ∧
          (∀ a, ∀ x ∈ Γ,
            LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (fibTransl p k u v a) x ∈ Γ) ∧
          (∀ a, ∀ x ∈ scaled p k u v Γ σ,
            LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (fibTransl p k u v a) x ∈ scaled p k u v Γ σ) ∧
          (∀ 𝓛 e, ∃ _ : DiscreteTopology (fiberSection p k u v Γ 𝓛 e),
            IsZLattice ℝ (fiberSection p k u v Γ 𝓛 e)) ∧
          (∀ 𝓛 e, ∃ _ : DiscreteTopology (fiberSection p k u v (scaled p k u v Γ σ) 𝓛 e),
            IsZLattice ℝ (fiberSection p k u v (scaled p k u v Γ σ) 𝓛 e)) ∧
          ZLattice.covolume (fiberSection p k u v (scaled p k u v Γ σ) univ true)
            MeasureTheory.volume = 1 ∧
          Hsec p k u v (scaled p k u v Γ σ) ∅ false = 0 ∧
          ∀ (𝓛 : Finset (Line p k)) (e : Bool),
            let E := (p : ℝ) ^ k - 1
            let t := (𝓛.card : ℝ) / Fintype.card (Line p k)
            let ε : ℝ := if e then 1 else 0
            u * E * (t * Real.log (1 / t)) +
              v * Real.log p * ((2 * s - η) * ε * (1 - t) + η * (1 - ε) * t) -
              C * β * u * E * Real.log p * min t (1 - t) ≤
                2 * Real.log (ZLattice.covolume
                  (fiberSection p k u v (scaled p k u v Γ σ) 𝓛 e) MeasureTheory.volume) := by
  classical
  obtain ⟨p₁, hp₁⟩ := SPReg.lemma2_explicit
  refine ⟨max p₁ 3, 8, by norm_num, ?_⟩
  intro p k _ hp hk hkp u v s η β hu hs hsk hη0 hη1 hr hb hβ
  obtain ⟨-, hun, h5⟩ := hp₁ p ((le_max_left _ _).trans hp) k hk hkp
  obtain ⟨hmu, hkm⟩ := spread_copies hk hu hr hb hβ
  have : NeZero u := ⟨by omega⟩
  have hg : GoodL p k 2 u v s := ⟨hu, by omega, Or.inr ⟨by decide, hs, hsk, hmu⟩⟩
  let Γ := fibLatQ' p k 2 u v s
  let σ := fibScale' p k 2 u v s η
  have hΓ : Sandw p k u v Γ :=
    ⟨fun x hx => fibR_le' p k 2 u v s _ (fibR_zsmul p k u v x hx), fibLatQ_le' p k 2 u v s⟩
  have hpos : ∀ y, 0 < σ y := fibScale_pos' p k 2 u v s η
  have hc : ∀ ℓ κ t t', σ (Sum.inl (ℓ, κ, t)) = σ (Sum.inl (ℓ, κ, t')) :=
    fibScale_inl' p k 2 u v s η
  have hi := fibLatQ_transl' p k 2 u v s
  have hmem : ∀ x ∈ Γ, x ∈ fibSec p k u v univ true := fun _ hx => ⟨hx.1, by simp, by simp⟩
  have hsections : ∀ (𝓛 : Finset (Line p k)) (e : Bool),
      ∃ _ : DiscreteTopology (fiberSection p k u v (scaled p k u v Γ σ) 𝓛 e),
        IsZLattice ℝ (fiberSection p k u v (scaled p k u v Γ σ) 𝓛 e) := by
    intro 𝓛 e
    obtain ⟨_, _⟩ := MF_lat p k u v Γ hΓ 𝓛 e
    let D := diagEquiv (fun y : YF p k u v 𝓛 e => (σ y.1)⁻¹)
      (fun y => inv_ne_zero (hpos y.1).ne')
    have hM : MF p k u v (scaled p k u v Γ σ) 𝓛 e =
        ZLattice.comap ℝ (MF p k u v Γ 𝓛 e) D.toContinuousLinearEquiv.toLinearMap := by
      ext f
      exact mem_MZF p k u v Γ σ hpos hc 𝓛 e f
    obtain ⟨_, _⟩ := zlat_of_eq hM
    exact section_of_MF p k u v (scaled p k u v Γ σ) 𝓛 e
  refine ⟨Γ, σ, hΓ.1, hΓ.2, hpos, hc, hmem, ?_, hi, ?_, ?_, hsections, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨w, hw, hwx⟩ := (mem_scaled p k u v Γ σ x).mp hx
    refine ⟨fun ℓ κ => ?_, by simp, by simp⟩
    simp only [hwx, hc ℓ κ _ 0, ← Finset.mul_sum, (hmem w hw).1 ℓ κ, mul_zero]
  · intro a x hx
    obtain ⟨w, hw, hwx⟩ := (mem_scaled p k u v Γ σ x).mp hx
    refine (mem_scaled p k u v Γ σ _).mpr ⟨_, hi a w hw, fun y => ?_⟩
    rw [piLpCongrLeft_apply', hwx, piLpCongrLeft_apply']
    rcases y with ⟨ℓ, κ, t⟩ | m
    · exact congrArg (· * w (Sum.inl (ℓ, κ, t - lin ℓ a))) (hc ℓ κ (t - lin ℓ a) t)
    · rfl
  · intro 𝓛 e
    obtain ⟨_, _⟩ := MF_lat p k u v Γ hΓ 𝓛 e
    exact section_of_MF p k u v Γ 𝓛 e
  · obtain ⟨_, _⟩ := hsections univ true
    have hV := ZLattice.covolume_pos (fiberSection p k u v (scaled p k u v Γ σ) univ true)
      MeasureTheory.volume
    have hlog : Hsec p k u v (scaled p k u v Γ σ) univ true = 0 := Hfib_univ (η := η) hg
    unfold Hsec at hlog
    rw [← Real.exp_log hV, (mul_eq_zero.mp hlog).resolve_left (by norm_num), Real.exp_zero]
  · exact spread_empty (η := η) hg
  intro 𝓛 e
  have hp3 : 3 ≤ p := (le_max_right _ _).trans hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hk1 : 1 ≤ k := by omega
  have hkL : 1 ≤ (k : ℝ) * Real.log p := by
    have hlog3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    have hlogp : Real.log 3 ≤ Real.log p :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hp3)
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk1) (hlog3.le.trans hlogp)
  have hcore := bound_core h5 hun hg (by decide) hkL hη0 hη1 𝓛 e
  refine le_trans ?_ hcore
  dsimp only [phiG]
  rw [mul_assoc (v : ℝ) (Real.log p)]
  apply sub_le_sub_left
  have hN := SPXFAux.card_line_pos (p := p) k hk1
  have ht : (𝓛.card : ℝ) / Fintype.card (Line p k) ≤ 1 :=
    (div_le_one hN).mpr (by exact_mod_cast card_le_univ 𝓛)
  apply mul_le_mul_of_nonneg_right _ (le_min (by positivity) (sub_nonneg.mpr ht))
  apply mul_le_mul_of_nonneg_right _ (Real.log_pos hp1).le
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (one_le_pow₀ hp1.le))
  linarith only [hkm]

end SpherePack.SPX
