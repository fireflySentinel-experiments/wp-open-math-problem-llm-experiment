module

public import SpherePack.SPXB
public import SpherePack.Spread

@[expose] public section

open Finset Real
noncomputable section
namespace SpherePack.SPX

open SPXBAux LatGen

theorem proposition_6_1 :
    ∃ (p₀ k₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (p k : ℕ) [Fact p.Prime], p₀ ≤ p →
      k₀ ≤ k → (k : ℝ) ≤ (p : ℝ) ^ ((2 : ℝ) / 3) →
      ∀ (u v s : ℕ) (η β : ℝ), 1 ≤ u → 2 ≤ s → (s : ℝ) ≤ Real.log k → s ∣ k → k ∣ v →
        0 ≤ η → η ≤ 1 / 4 → (v : ℝ) / u ≤ β * √(Real.log k / k) * (p : ℝ) ^ (k - s) →
        (k : ℝ) / u ≤ β → β ≤ 1 / 4 →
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
  obtain ⟨p₀, k₀, h⟩ := ideal_bound
  refine ⟨p₀, k₀, 412, by norm_num, ?_⟩
  intro p k hp' hp hk hkp u v s η β hu hs hslog hsk hkv hη0 hη1 hv hku hβ
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  rw [div_le_iff₀ huR] at hv hku
  have hv' : (v : ℝ) ≤ β * u * (p : ℝ) ^ (k - s) * √(Real.log k / k) := by
    linarith only [hv]
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp'.out.one_lt)
  let fp : FibPar := ⟨2, s, η, 2 * s - η, Real.log p, false⟩
  obtain ⟨hlog, hsec⟩ := h p k hp hk hkp u v fp β hu le_rfl (by change Real.log p ≤ 2 * Real.log p; linarith)
    le_rfl ⟨hs, hslog, hsk, hkv, rfl, hη0, hη1, hβ, hv', hku⟩
  let Γ := fibLatQB p k u v fp
  let σ := fibScaleB p k u v fp
  have hΓ : Sandw p k u v Γ := fibLatQB_sandwich p k u v fp
  have hpos : ∀ y, 0 < σ y := fibScaleB_pos p k u v fp
  have hc : ∀ ℓ κ t t', σ (Sum.inl (ℓ, κ, t)) = σ (Sum.inl (ℓ, κ, t')) :=
    fibScaleB_inl p k u v fp
  have hi := fibLatQB_transl p k u v fp
  have hmem : ∀ x ∈ Γ, x ∈ fibSec p k u v univ true := by
    intro x hx
    refine ⟨fun ℓ κ => ?_, by simp, by simp⟩
    have hz := (hΓ.2 x hx).1 ℓ κ
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (by exact_mod_cast hp'.out.ne_zero))
  have hlat (Λ : Submodule ℤ (FibE p k u v)) (𝓛 : Finset (Line p k)) (e : Bool)
      [DiscreteTopology (MF p k u v Λ 𝓛 e)] [IsZLattice ℝ (MF p k u v Λ 𝓛 e)] :
      ∃ _ : DiscreteTopology (fiberSection p k u v Λ 𝓛 e), IsZLattice ℝ (fiberSection p k u v Λ 𝓛 e) := by
    let Φ := (φF p k u v 𝓛 e).toContinuousLinearEquiv
    have hL : fiberSection p k u v Λ 𝓛 e =
        ZLattice.comap ℝ (MF p k u v Λ 𝓛 e) Φ.symm.toLinearMap := by
      ext x
      show (x : FibE p k u v) ∈ Λ ↔ extF p k u v 𝓛 e ((φF p k u v 𝓛 e).symm x) ∈ Λ
      rw [← φF_apply, LinearEquiv.apply_symm_apply]
    exact zlat_of_eq hL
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
    exact hlat (scaled p k u v Γ σ) 𝓛 e
  refine ⟨Γ, σ, hΓ.1, hΓ.2, hpos, hc, hmem, ?_, hi, ?_, ?_, hsections, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨w, hw, hwx⟩ := (mem_scaled p k u v Γ σ x).mp hx
    refine ⟨fun ℓ κ => ?_, by simp, by simp⟩
    simp only [hwx, hc ℓ κ _ 0, ← Finset.mul_sum, (hmem w hw).1 ℓ κ, mul_zero]
  · intro a x hx
    obtain ⟨w, hw, hwx⟩ := (mem_scaled p k u v Γ σ x).mp hx
    refine (mem_scaled p k u v Γ σ _).mpr ⟨_, hi a w hw, fun y => ?_⟩
    rw [SPAux.piLpCongrLeft_apply', hwx, SPAux.piLpCongrLeft_apply']
    rcases y with ⟨ℓ, κ, t⟩ | m
    · exact congrArg (· * w (Sum.inl (ℓ, κ, t - lin ℓ a))) (hc ℓ κ (t - lin ℓ a) t)
    · rfl
  · intro 𝓛 e
    obtain ⟨_, _⟩ := MF_lat p k u v Γ hΓ 𝓛 e
    exact hlat Γ 𝓛 e
  · obtain ⟨_, _⟩ := hsections univ true
    have hV := ZLattice.covolume_pos (fiberSection p k u v (scaled p k u v Γ σ) univ true)
      MeasureTheory.volume
    unfold Hsec at hlog
    rw [← Real.exp_log hV, (mul_eq_zero.mp hlog).resolve_left (by norm_num), Real.exp_zero]
  · rw [Hsec_decomp p k u v Γ σ hΓ hpos hc]
    obtain ⟨_, _⟩ := MF_lat p k u v Γ hΓ ∅ false
    have : IsEmpty (YF p k u v ∅ false) := by
      constructor
      rintro ⟨y, hy⟩
      cases y <;> simp [yF] at hy
    rw [covol_isEmpty, Real.log_one, Fintype.sum_empty, add_zero, mul_zero]
  intro 𝓛 e
  have hineq := hsec 𝓛 e
  simp only [rhs9, fp, show (2 : ℕ) ≠ 1 by decide, ite_false, neg_mul, ← sub_eq_add_neg] at hineq
  exact hineq

end SpherePack.SPX
