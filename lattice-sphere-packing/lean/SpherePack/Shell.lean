module

public import SpherePack.ShellKernel
public import SpherePack.ShellNum
public import SpherePack.ShellAux

@[expose] public section

open MeasureTheory Real Module Metric Set
open scoped ENNReal
noncomputable section
namespace SpherePack

namespace Ell

open SpherePack.ShellAux

section Defs

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

lemma lipschitz_of_locallyLipschitz' {g : V → ℝ} (hg : LocallyLipschitz g) {R : ℝ}
    (hR : ∀ v, R < ‖v‖ → g v = 0) : ∃ K : NNReal, LipschitzWith K g := by
  have hc : IsCompact (closedBall (0 : V) (R + 1)) := isCompact_closedBall _ _
  obtain ⟨K, hK⟩ := hg.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hg.continuous.continuousOn
  refine ⟨Real.toNNReal (K + max M 0), LipschitzWith.of_dist_le' fun x y => ?_⟩
  have hK0 : (0:ℝ) ≤ K := K.2
  have key : ∀ x y : V, R + 1 < ‖x‖ → dist (g x) (g y) ≤ (K + max M 0) * dist x y := by
    intro x y hx
    rw [hR x (by linarith)]
    by_cases hy : R < ‖y‖
    · rw [hR y hy, dist_self]; positivity
    · replace hy := not_lt.1 hy
      have hdist : 1 ≤ dist x y := by
        rw [dist_eq_norm]
        have := norm_sub_norm_le x y
        linarith
      have hgy : ‖g y‖ ≤ M := hM y (by rw [mem_closedBall_zero_iff]; linarith)
      rw [dist_comm, dist_zero_right]
      calc ‖g y‖ ≤ max M 0 := hgy.trans (le_max_left _ _)
        _ = max M 0 * 1 := (mul_one _).symm
        _ ≤ (K + max M 0) * dist x y := by
          apply mul_le_mul (by linarith) hdist (by norm_num) (by positivity)
  by_cases hx : R + 1 < ‖x‖
  · exact key x y hx
  by_cases hy : R + 1 < ‖y‖
  · rw [dist_comm, dist_comm x]; exact key y x hy
  replace hx := not_lt.1 hx
  replace hy := not_lt.1 hy
  have := hK.dist_le_mul x (by rwa [mem_closedBall_zero_iff]) y (by rwa [mem_closedBall_zero_iff])
  calc dist (g x) (g y) ≤ K * dist x y := this
    _ ≤ (K + max M 0) * dist x y := by
      apply mul_le_mul_of_nonneg_right _ dist_nonneg
      linarith [le_max_right M 0]

variable {m : ℕ} (H : Fin m → V →ₗ[ℝ] V)

def btil (η : ℝ) (v : V) : ℝ :=
  √((m : ℝ) / 2) * max (‖v‖ ^ 2 - 1) 0 / √(∑ k, (inner ℝ (H k v) v) ^ 2 + η)

def gReg (s η : ℝ) (v : V) : ℝ := min (Ft s (btil H η v)) (max 0 (s * (4 - 2 * ‖v‖)))

omit [FiniteDimensional ℝ V] in
lemma btil_nonneg (η : ℝ) (v : V) : 0 ≤ btil H η v := by
  unfold btil
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)) (Real.sqrt_nonneg _)

omit [FiniteDimensional ℝ V] in
lemma gReg_nonneg {s : ℝ} (hs : 0 ≤ s) (η : ℝ) (v : V) : 0 ≤ gReg H s η v :=
  le_min (Ft_nonneg hs (btil_nonneg H η v)) (le_max_left _ _)

omit [FiniteDimensional ℝ V] in
lemma gReg_le_Ft (s η : ℝ) (v : V) : gReg H s η v ≤ Ft s (btil H η v) := min_le_left _ _

omit [FiniteDimensional ℝ V] in
lemma gReg_le {s : ℝ} (hs : 0 ≤ s) (η : ℝ) (v : V) : gReg H s η v ≤ s :=
  (gReg_le_Ft H s η v).trans (Ft_le hs (btil_nonneg H η v))

omit [FiniteDimensional ℝ V] in
lemma gReg_eq_zero {s : ℝ} (hs : 0 ≤ s) (η : ℝ) {v : V} (hv : 2 < ‖v‖) : gReg H s η v = 0 := by
  apply le_antisymm _ (gReg_nonneg H hs η v)
  refine (min_le_right _ _).trans (le_of_eq ?_)
  apply max_eq_left
  nlinarith

lemma btil_locallyLipschitz {η : ℝ} (hη : 0 < η) : LocallyLipschitz (btil H η) := by
  have hH : ∀ k, ContDiff ℝ 1 (H k) := fun k => by
    simpa using (LinearMap.toContinuousLinearMap (H k)).contDiff
  have hc : ContDiff ℝ 1 (fun v : V => ∑ k, (inner ℝ (H k v) v) ^ 2 + η) :=
    (ContDiff.sum fun k _ => ((hH k).inner ℝ contDiff_id).pow 2).add contDiff_const
  have hpos : ∀ v : V, 0 < ∑ k, (inner ℝ (H k v) v) ^ 2 + η := fun v => by positivity
  have hΨ : ContDiff ℝ 1 (fun p : ℝ × V =>
      √((m : ℝ) / 2) * p.1 / √(∑ k, (inner ℝ (H k p.2) p.2) ^ 2 + η)) :=
    (contDiff_const.mul contDiff_fst).div ((hc.comp contDiff_snd).sqrt fun p => (hpos p.2).ne')
      fun p => (Real.sqrt_pos.2 (hpos p.2)).ne'
  have h1 : LocallyLipschitz (fun v : V => max (‖v‖ ^ 2 - 1) 0) :=
    (((contDiff_norm_sq ℝ).sub contDiff_const :
      ContDiff ℝ 1 (fun v : V => ‖v‖ ^ 2 - 1)).locallyLipschitz).max (LocallyLipschitz.const 0)
  exact hΨ.locallyLipschitz.comp (h1.prodMk LocallyLipschitz.id)

lemma gReg_locallyLipschitz {s η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) :
    LocallyLipschitz (gReg H s η) := by
  have hχ : LocallyLipschitz (fun v : V => max 0 (s * (4 - 2 * ‖v‖))) := by
    have : LocallyLipschitz (fun r : ℝ => s * (4 - 2 * r)) :=
      (by fun_prop : ContDiff ℝ 1 (fun r : ℝ => s * (4 - 2 * r))).locallyLipschitz
    exact (LocallyLipschitz.const 0).max (this.comp lipschitzWith_one_norm.locallyLipschitz)
  exact ((Ft_lipschitz hs).locallyLipschitz.comp (btil_locallyLipschitz H hη)).min hχ

omit [FiniteDimensional ℝ V] in
lemma Ft_bval_le_gReg {s η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) {v : V} (hv1 : 1 < ‖v‖)
    (hv2 : ‖v‖ ≤ 3 / 2) (hc : ∑ k, (inner ℝ (H k v) v) ^ 2 ≠ 0) :
    Ft s (bval H v) ≤ gReg H s η v := by
  have hS0 : 0 ≤ ∑ k, (inner ℝ (H k v) v) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSpos : 0 < ∑ k, (inner ℝ (H k v) v) ^ 2 := lt_of_le_of_ne hS0 (Ne.symm hc)
  have hnum : 0 ≤ √((m : ℝ) / 2) * (‖v‖ ^ 2 - 1) := mul_nonneg (Real.sqrt_nonneg _) (by nlinarith)
  have hb0 : 0 ≤ bval H v := div_nonneg hnum (Real.sqrt_nonneg _)
  have hle : btil H η v ≤ bval H v := by
    unfold btil bval
    rw [max_eq_left (by nlinarith)]
    exact div_le_div_of_nonneg_left hnum (Real.sqrt_pos.2 hSpos)
      (Real.sqrt_le_sqrt (by linarith))
  apply le_min
  · exact Ft_antitoneOn hs (Set.mem_Ici.2 (btil_nonneg H η v)) (Set.mem_Ici.2 hb0) hle
  · refine (Ft_le hs hb0).trans (le_max_of_le_right ?_)
    have : 0 ≤ s * (3 - 2 * ‖v‖) := mul_nonneg hs (by linarith)
    nlinarith

lemma continuous_btil {η : ℝ} (hη : 0 < η) : Continuous (btil H η) :=
  (btil_locallyLipschitz H hη).continuous

end Defs

lemma ofReal_Ft {s : ℝ} (hs : 0 ≤ s) (y : ℝ) :
    ENNReal.ofReal (Ft s y) = ∫⁻ t in Ioc 0 s, ENNReal.ofReal (Pt t y) := by
  rw [Ft, intervalIntegral.integral_of_le hs, ofReal_integral_eq_lintegral_ofReal]
  · exact (Pt_intervalIntegrable y s).1
  · exact Filter.Eventually.of_forall fun t => PotAux.Pt_nonneg t y

lemma Pt_le_exp {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) : Pt t y ≤ Real.exp (-(y ^ 2) / (4 * t)) := by
  have h := erfc_le_exp (x := y / (2 * √t)) (by positivity)
  rw [div_pow, mul_pow, Real.sq_sqrt ht.le] at h
  have e : -(y ^ 2 / (2 ^ 2 * t)) = -(y ^ 2) / (4 * t) := by ring
  rw [e] at h
  exact h

lemma measurable_Pt_uncurry : Measurable (fun p : ℝ × ℝ => Pt p.1 p.2) := by
  unfold Pt
  exact erfc_continuous.measurable.comp (measurable_snd.div
    (measurable_const.mul (Real.continuous_sqrt.measurable.comp measurable_fst)))

end Ell
end SpherePack
