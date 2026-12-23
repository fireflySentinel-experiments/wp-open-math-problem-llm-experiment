module

public import SpherePack.SymmetryLimit

@[expose] public section

open Filter Topology Module MeasureTheory
noncomputable section
namespace SpherePack

theorem shell_integral (M q : ℕ → ℕ)
    (hM : Tendsto (fun d : ℕ => Real.log (M d) / Real.log d) atTop (𝓝 1))
    (hq : Tendsto (fun d : ℕ => Real.log (q d) / Real.log d) atTop (𝓝 2)) :
    ∀ δ > (0 : ℝ), ∀ᶠ d : ℕ in atTop,
      let s := Real.log ((q d : ℝ) * d * M d)
      let ε := 40 * √(d * s / q d)
      let R := 1 + 2 * ε
      ∀ H : Fin (q d) → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d),
        IsDeformFamily H → ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin d)), 0 < finrank ℝ W →
          (∫ w : W in {w : W | 1 < ‖w‖ ∧ ‖w‖ ≤ R},
            if ∑ k, (inner ℝ (H k w) (w : EuclideanSpace ℝ (Fin d))) ^ 2 = 0
            then 0 else Ft s (bval H (w : EuclideanSpace ℝ (Fin d)))) ≤
          (2 + δ) * vball (finrank ℝ W) * Real.exp s := by
  intro δ hδ
  obtain ⟨d₀, hshell⟩ := sharp_shell_integral δ hδ
  filter_upwards [growth_estimates M q hM hq, eventually_ge_atTop d₀] with d hd hd₀
  intro s ε R H hH W hW
  have he : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  have h := hshell (V := EuclideanSpace ℝ (Fin d)) (by rwa [he]) H hH
  rw [he] at h
  have h' := h hd.2.2.1 s hd.2.2.2.1 hd.2.2.2.2 W hW
  let c := fun w : W => ∑ k, (inner ℝ (H k w) (w : EuclideanSpace ℝ (Fin d))) ^ 2
  have hc : Continuous c := continuous_finsetSum _ fun k _ =>
    ((Ell.continuous_cH H k).comp continuous_subtype_val).pow 2
  let A := {w : W | c w ≠ 0}
  have hm : MeasurableSet A := (isOpen_compl_singleton.preimage hc).measurableSet
  have hr : R = 1 + 80 * √(d * s / q d) := by unfold R ε; ring
  have hi : (fun w : W => if c w = 0 then 0 else Ft s (bval H (w : EuclideanSpace ℝ (Fin d)))) =
      A.indicator (fun w : W => Ft s (bval H (w : EuclideanSpace ℝ (Fin d)))) := by
    ext w
    simp [Set.indicator, A, ite_not]
  refine le_trans (le_of_eq ?_) h'
  rw [show (fun w : W =>
      if ∑ k, (inner ℝ (H k w) (w : EuclideanSpace ℝ (Fin d))) ^ 2 = 0
      then 0 else Ft s (bval H (w : EuclideanSpace ℝ (Fin d)))) = _ from hi,
    setIntegral_indicator hm, hr]
  congr 2
  ext w
  simp only [Set.mem_inter_iff, A, Set.mem_ofPred_eq, c, and_assoc]

end SpherePack
