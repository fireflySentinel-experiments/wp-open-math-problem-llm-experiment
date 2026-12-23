module

public import SpherePack.ProductMetric

@[expose] public section

open Module MeasureTheory Real Submodule ZSpan
noncomputable section
namespace SpherePack.X.ProductData

open LatGen LatXAux.Y LatXAux.Fib Config SPX

variable {c : Config} {u : Finset (Fin c.n) → ℕ} (D : ProductData c u)

theorem sum_fib (S : Finset c.Comp) :
    ∑ j : Fin c.n, ∑ o : FibIdx c j, (D.pieceAt o).H (secL S o) (secE S o) =
      c.fiberSum D.H S := by
  classical
  unfold Config.fiberSum
  refine Finset.sum_congr rfl fun j _ => ?_
  let h : c.Comp → ℝ := fun i => D.H j (c.trivSet i)
    (Finset.univ.filter (fun ℓ => Function.update i j (some ℓ) ∈ S)) (decide (i ∈ S))
  have he : ∀ o : FibIdx c j, (D.pieceAt o).H (secL S o) (secE S o) = h (oi o) := by
    intro o
    have hj : j ∈ c.trivSet (oi o) := by simp [Config.trivSet, ohi]
    unfold h H
    rw [dite_eq_left hj]
    rfl
  rw [Finset.sum_congr rfl fun o _ => he o]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun x : c.Comp × c.Pt =>
    x.1 j = none ∧ good c x.1 x.2)) (fun x => by simp) (fun x => h x.1)]
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i j = none
  · simp only [hi, true_and, ite_true]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hc := card_good c i
    rw [Fintype.card_subtype] at hc
    rw [hc]
  · simp [hi]

theorem covol_eq_secCovol_univ (Γ : Submodule ℤ (c.V D.mult))
    [DiscreteTopology (Γ.comap ((D.ψS Finset.univ).restrictScalars ℤ))]
    [IsZLattice ℝ (Γ.comap ((D.ψS Finset.univ).restrictScalars ℤ))] :
    ZLattice.covolume Γ = c.secCovol D.mult Γ Finset.univ := by
  rw [secCovol_eq]
  let ips : InnerProductSpace ℝ ↥(c.V D.mult) := inferInstance
  have h := @covol_ips _ _ ips _ _ _ _ _ (ψV c D.mult) Γ
    (Γ.comap ((D.ψS Finset.univ).restrictScalars ℤ)) _ _ (fun f => Iff.rfl)
  refine h.trans (congrArg (fun G => _ * √(Matrix.det G)) ?_)
  ext y y'
  show inner ℝ (extG c D.mult Finset.univ (Pi.single y 1))
    (extG c D.mult Finset.univ (Pi.single y' 1)) = _
  rw [extG_single, extG_single]
  rfl

theorem secCovol_glued (S : Finset c.Comp) :
    c.secCovol D.mult D.glued S = Real.exp (c.fiberSum D.H S / 2) := by
  classical
  obtain ⟨_, _, hcovΛ⟩ := D.MΛ_covol S
  obtain ⟨_, _⟩ := D.glued_comap_lat S
  rw [D.secCovol_eq, ← D.sum_fib]
  have hcovM : ZLattice.covolume (D.glued.comap ((D.ψS S).restrictScalars ℤ)) =
      ZLattice.covolume (D.MΛ S) * ∏ y : YS c D.mult S, D.τ y.1.1 y.1.2.1 := by
    rw [covol_comap_equiv (D.inverseScale S) (D.MΛ S) _ (fun f => by rw [D.glued_comap]; rfl),
      inverseScale, det_diagEquiv, Finset.prod_inv_distrib, abs_inv, div_inv_eq_mul,
      abs_of_pos (Finset.prod_pos fun y _ => D.τ_pos _ _)]
  rw [hcovM, hcovΛ]
  have hdet0 : (Matrix.gram ℝ (fun y : YS c D.mult S => vecG c D.mult y.1)).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.2 (vecG_linIndep _ _ S)
  have hdpos : 0 < (Matrix.gram ℝ (fun y : YS c D.mult S => vecG c D.mult y.1)).det :=
    lt_of_le_of_ne (det_gram_nonneg _) (Ne.symm hdet0)
  have hsq : √(Matrix.gram ℝ (fun y : YS c D.mult S => vecG c D.mult y.1)).det =
      Real.exp (∑ y : YS c D.mult S, ψG c D.mult y.1) := by
    rw [← half_log_det_gramG, ← Real.log_sqrt hdpos.le, Real.exp_log (Real.sqrt_pos.2 hdpos)]
  have hMF : ∀ j : Fin c.n, ZLattice.covolume (D.Mj j S) = Real.exp (∑ o : FibIdx c j,
      Real.log (ZLattice.covolume ((D.pieceAt o).coords (secL S o) (secE S o)))) := by
    intro j
    rw [D.covol_Mj, Real.exp_sum]
    refine Finset.prod_congr rfl fun o _ => ?_
    obtain ⟨_, _⟩ := (D.pieceAt o).coords_lat (secL S o) (secE S o)
    rw [Real.exp_log (ZLattice.covolume_pos _ _)]
  simp only [hMF, τ, hsq, ← Real.exp_sum, ← Real.exp_add]
  apply congrArg Real.exp
  have hlog : ∀ y : YS c D.mult S, D.logτ y.1.1 y.1.2.1 =
      ∑ j, D.phiJ j y.1.1 y.1.2.1 - ψG c D.mult y.1 := fun _ => rfl
  simp only [hlog, Finset.sum_sub_distrib]
  have hswap : ∑ y : YS c D.mult S, ∑ j, D.phiJ j y.1.1 y.1.2.1 =
      ∑ j, ∑ y : YS c D.mult S, D.phiJ j y.1.1 y.1.2.1 := Finset.sum_comm
  rw [hswap]
  simp only [sum_phiJ]
  rw [Finset.sum_div]
  have hH : ∀ j : Fin c.n, (∑ o : FibIdx c j, (D.pieceAt o).H (secL S o) (secE S o)) / 2 =
      ∑ o : FibIdx c j, ((∑ pos : D.YFo S o, (D.pieceAt o).weight pos.1) +
        Real.log (ZLattice.covolume ((D.pieceAt o).coords (secL S o) (secE S o)))) := by
    intro j
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [LocalLattice.H_decomp]
    ring
  simp only [hH, Finset.sum_add_distrib]
  ring

theorem isGlued_glued : D.IsGlued D.glued := by
  have hτ : ∀ i κ, D.τ i κ ≠ 0 := fun i κ => (D.τ_pos i κ).ne'
  refine ⟨GammaT_lat D.τ hτ, ?_, GammaT_actV D.τ hτ, D.Λtot, scaleV D.τ hτ,
    Λtot_lat, Λtot_sandwich.1, Λtot_sandwich.2, Λtot_actV, scaleV_actV D.τ hτ,
    scaleV_mem_VS D.τ hτ, rfl⟩
  obtain ⟨_, _⟩ := D.glued_comap_lat Finset.univ
  rw [D.covol_eq_secCovol_univ, D.secCovol_glued, ← D.sum_fib]
  simp [secL, secE, LocalLattice.H_univ]

theorem product_sections :
    ∃ Λ : Submodule ℤ (c.V D.mult), D.IsGlued Λ ∧
      ∀ S, 2 * Real.log (c.secCovol D.mult Λ S) = c.fiberSum D.H S := by
  refine ⟨D.glued, D.isGlued_glued, fun S => ?_⟩
  rw [D.secCovol_glued, Real.log_exp]
  ring

end SpherePack.X.ProductData
