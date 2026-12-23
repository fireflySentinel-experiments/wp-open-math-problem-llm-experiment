module

public import SpherePack.Shell

@[expose] public section

open MeasureTheory Real Module Metric Set
open scoped ENNReal
noncomputable section
namespace SpherePack

namespace Ell

open SpherePack.ShellAux

private lemma sharp_kernel_bound {ρ m t ε a : ℝ} {j : ℕ} (hρ : 1000 ≤ ρ) (haρ : 1 ≤ a * ρ) (ha : 0 < a)
    (hε : ε = (ρ ^ 10)⁻¹)
    (hm : ρ ^ 57 ≤ m) (ht0 : 0 < t) (ht : t ≤ 601 * ρ) (hj : (j : ℝ) ≤ ρ ^ 30) :
    2 * t / (m * (1 - ε)) ≤ 1 / 2 ∧
    (1 - 2 * t / (m * (1 - ε))) ^ (-m / 2) *
        Real.exp (t * j / (2 * m * (1 - 2 * t / (m * (1 - ε))))) ≤ Real.exp (t + a) := by
  have hρ0 : 0 < ρ := by linarith
  have hp10 : 0 < ρ ^ 10 := by positivity
  have hεp : ε * ρ ^ 10 = 1 := by rw [hε]; exact inv_mul_cancel₀ hp10.ne'
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε2 : ε ≤ 1 / 2 := by
    have h10 : (1000 : ℝ) ^ 10 ≤ ρ ^ 10 := shx_pow hρ 10
    norm_num at h10
    by_contra h
    have h := not_le.mp h
    have := mul_lt_mul_of_pos_right h hp10
    linarith
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm

  have htε : t * ε ≤ a / 100 := by
    have h8 : (60100 : ℝ) ≤ ρ ^ 8 := by
      have := shx_pow hρ 8
      norm_num at this
      linarith
    apply le_of_mul_le_mul_right _ hp10
    calc t * ε * ρ ^ 10 = t := by rw [mul_assoc, hεp, mul_one]
      _ ≤ 601 * ρ := ht
      _ ≤ ρ ^ 8 * ρ / 100 := by linarith [mul_le_mul_of_nonneg_right h8 hρ0.le]
      _ ≤ (a * ρ) * (ρ ^ 8 * ρ / 100) := le_mul_of_one_le_left (by positivity) haρ
      _ = a / 100 * ρ ^ 10 := by ring
  have htt : 100 * (t * t) ≤ a * m := by
    have h54 : (36120100 : ℝ) ≤ ρ ^ 54 := by
      have := shx_pow hρ 54
      norm_num at this
      linarith
    calc 100 * (t * t) ≤ 100 * ((601 * ρ) * (601 * ρ)) := by
            gcongr
      _ = 36120100 * ρ ^ 2 := by ring
      _ ≤ ρ ^ 54 * ρ ^ 2 := mul_le_mul_of_nonneg_right h54 (sq_nonneg _)
      _ ≤ (a * ρ) * (ρ ^ 54 * ρ ^ 2) := le_mul_of_one_le_left (by positivity) haρ
      _ = a * ρ ^ 57 := by ring
      _ ≤ a * m := mul_le_mul_of_nonneg_left hm ha.le
  have h8t : 8 * t ≤ m := by
    have h56 : (1000 : ℝ) ^ 56 ≤ ρ ^ 56 := shx_pow hρ 56
    have h56' : (4808 : ℝ) ≤ ρ ^ 56 := by norm_num at h56; linarith
    have h2 := mul_le_mul_of_nonneg_left h56' hρ0.le
    calc 8 * t ≤ 8 * (601 * ρ) := by linarith
      _ = 4808 * ρ := by ring
      _ ≤ ρ * ρ ^ 56 := by linarith
      _ = ρ ^ 57 := by ring
      _ ≤ m := hm
  have hjε : (j : ℝ) ≤ ε * m := by
    have e1 : ε * ρ ^ 57 = ρ ^ 47 := by
      calc ε * ρ ^ 57 = (ε * ρ ^ 10) * ρ ^ 47 := by ring
        _ = ρ ^ 47 := by rw [hεp, one_mul]
    have e2 : ε * ρ ^ 57 ≤ ε * m := mul_le_mul_of_nonneg_left hm hε0.le
    have e3 : ρ ^ 30 ≤ ρ ^ 47 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hhalf : 1 / 2 ≤ 1 - ε := by linarith
  have ha0 : 0 < 1 - ε := by linarith
  set x := 2 * t / (m * (1 - ε)) with hx
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hxma : x * m * (1 - ε) = 2 * t := by rw [hx]; field_simp
  have hxm0 : 0 ≤ x * m := mul_nonneg hx0 hm0.le
  have hxm4 : x * m ≤ 4 * t := by nlinarith [mul_nonneg hxm0 (sub_nonneg.2 hhalf)]
  have hxm2 : x * m ≤ 2 * t + 4 * t * ε := by
    have e : x * m * (1 - ε) * (1 + 2 * ε) = 2 * t * (1 + 2 * ε) := by rw [hxma]
    nlinarith [mul_nonneg hxm0 (mul_nonneg hε0.le (by linarith : (0 : ℝ) ≤ 1 - 2 * ε))]
  have hx1 : x ≤ 1 / 2 := by
    have : x * m ≤ (1 / 2) * m := by linarith
    exact le_of_mul_le_mul_right this hm0
  refine ⟨hx1, ?_⟩
  have h1x : 0 < 1 - x := by linarith
  have hlog : -Real.log (1 - x) ≤ (1 - x)⁻¹ - 1 := by
    have := Real.one_sub_inv_le_log_of_pos h1x
    linarith
  have hinv : (1 - x)⁻¹ ≤ 1 + x + 2 * x ^ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ h1x]
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ 1 - 2 * x)]
  have hpow : (1 - x) ^ (-m / 2) = Real.exp (-Real.log (1 - x) * (m / 2)) := by
    rw [Real.rpow_def_of_pos h1x]; congr 1; ring
  have hA : -Real.log (1 - x) * (m / 2) ≤ (x + 2 * x ^ 2) * (m / 2) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  have hxx : m * x ^ 2 ≤ 16 * a / 100 := by
    have h1 : (x * m) ^ 2 ≤ (4 * t) ^ 2 := pow_le_pow_left₀ hxm0 hxm4 2
    have h2 : (m * x ^ 2) * m ≤ (16 * a / 100) * m := by nlinarith
    exact le_of_mul_le_mul_right h2 hm0
  have hsec : t * j / (2 * m * (1 - x)) ≤ a / 100 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : t * j ≤ t * (ε * m) := mul_le_mul_of_nonneg_left hjε ht0.le
    have h2 : t * (ε * m) = (t * ε) * m := by ring
    have h3 : (t * ε) * m ≤ (a / 100) * m := mul_le_mul_of_nonneg_right htε hm0.le
    nlinarith [mul_nonneg (mul_nonneg ha.le hm0.le) (by linarith : (0 : ℝ) ≤ 1 / 2 - x)]
  rw [hpow, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [hA, hxm2, hxx, hsec, htε]

section Integral

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

set_option maxHeartbeats 2000000 in
private theorem integral_gReg_sharp {m : ℕ} (hm : 0 < m) (H : Fin m → V →ₗ[ℝ] V) (hH : IsDeformFamily H)
    (W : Submodule ℝ V) (hW : 0 < finrank ℝ W) {s η ε ρ a : ℝ} (hs : 1 ≤ s) (hη : 0 < η)
    (ha : 0 < a) (ha1 : a ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (hρ : 0 ≤ ρ)
    (hN : ∀ t, 0 < t → t ≤ s + a →
      2 * t / (m * (1 - ε)) ≤ 1 / 2 ∧
      (1 - 2 * t / (m * (1 - ε))) ^ (-(m : ℝ) / 2) *
          Real.exp (t * finrank ℝ W / (2 * m * (1 - 2 * t / (m * (1 - ε))))) ≤
        Real.exp (t + a) ∧
      (2 : ℝ) ^ finrank ℝ W * (2 * 9 ^ finrank ℝ V) * Real.exp (-(ε ^ 2 * m) / (32 * t)) ≤ 1)
    (hN4 : √(1 + ρ) ^ finrank ℝ W +
      (2 : ℝ) ^ finrank ℝ W * Real.exp (-(m * ρ ^ 2) / (8 * s * (4 * s + 1) * η)) ≤ 3) :
    ∫ w : W, gReg H s (a * η) w ≤ vball (finrank ℝ W) * (6 * s + 2 * Real.exp (s + 2 * a)) := by
  classical
  have : Nontrivial W := Module.nontrivial_of_finrank_pos hW
  set j := finrank ℝ W with hj
  set vb := vball j with hvb
  have hvb0 : 0 < vb := Mach.vball_pos j
  have hs0 : 0 ≤ s := by linarith
  have hs0' : 0 < s := by linarith
  set l2 : ℝ := 1 + a / s with hl2
  have hl21 : 1 ≤ l2 := by rw [hl2]; linarith [show (0:ℝ) ≤ a / s by positivity]
  have hl2s : l2 * s = s + a := by rw [hl2]; field_simp
  set e₀ := Real.exp (-(m * ρ ^ 2) / (8 * s * (4 * s + 1) * η)) with he₀
  set ann : Set W := {w | 1 < ‖w‖ ∧ ‖w‖ ≤ 2} with hann
  have hannm : MeasurableSet ann :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hbc : Continuous fun w : W => btil H (a * η) (w : V) :=
    (continuous_btil H (mul_pos ha hη)).comp continuous_subtype_val

  have hball : ∀ r : ℝ, 0 ≤ r → volume (closedBall (0 : W) r) = ENNReal.ofReal (r ^ j * vb) := by
    intro r hr
    rw [InnerProductSpace.volume_closedBall, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow hr]
    rfl

  have hTime : ∀ t ∈ Ioc 0 s, ∫⁻ w : W, ann.indicator (fun w => ENNReal.ofReal (Pt t (btil H (a * η) w))) w
      ≤ ENNReal.ofReal (2 * vb * (Real.exp (l2 * t + a) + 1) + 3 * vb) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hts : t ≤ s := ht.2
    have ht' : 0 < l2 * t := by positivity
    have ht's : l2 * t ≤ s + a := by rw [← hl2s]; exact mul_le_mul_of_nonneg_left hts (by linarith)
    obtain ⟨hx, hG, hB⟩ := hN (l2 * t) ht' ht's
    set h : W → ℝ := fun w => Real.exp (-(m * (‖w‖ ^ 2 - 1) ^ 2) / (8 * t * (4 * s + 1) * η)) with hh
    have hpt : ∀ w : W, ann.indicator (fun w => ENNReal.ofReal (Pt t (btil H (a * η) w))) w ≤
        (shellSet H W).indicator (fun w => ENNReal.ofReal (Pt (l2 * t) (bval H (w : V)))) w +
        ann.indicator (fun w => ENNReal.ofReal (h w)) w := by
      intro w
      by_cases hw : w ∈ ann
      · rw [indicator_of_mem hw, indicator_of_mem hw]
        have hw1 : 1 < ‖(w : V)‖ := hw.1
        set S := ∑ k, (inner ℝ (H k w) (w : V)) ^ 2 with hS
        have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
        set num := √((m : ℝ) / 2) * (‖(w : V)‖ ^ 2 - 1) with hnum
        have hnum0 : 0 ≤ num := mul_nonneg (Real.sqrt_nonneg _) (by nlinarith)
        have hbt : btil H (a * η) w = num / √(S + a * η) := by
          rw [btil, max_eq_left (by nlinarith)]
        by_cases hSK : s * η ≤ S
        ·
          have hSpos : 0 < S := lt_of_lt_of_le (by positivity) hSK
          have hwS : w ∈ shellSet H W := ⟨hw.1, hw.2, hSpos.ne'⟩
          rw [indicator_of_mem hwS]
          refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
          have hbv : bval H w = num / √S := rfl
          unfold Pt
          apply erfc_antitone
          rw [hbt, hbv, Real.sqrt_mul (by linarith) t]
          have hsq : √(S + a * η) ≤ √S * √l2 := by
            rw [← Real.sqrt_mul hS0]
            apply Real.sqrt_le_sqrt
            rw [hl2]
            rw [mul_add, mul_one, ← mul_div_assoc]
            apply add_le_add_right
            rw [le_div_iff₀ hs0']
            nlinarith [mul_le_mul_of_nonneg_left hSK ha.le]
          have hSe : 0 < √(S + a * η) := Real.sqrt_pos.2 (by positivity)
          have hst : 0 < √t := Real.sqrt_pos.2 ht0
          have hl : 0 < √l2 := Real.sqrt_pos.2 (by linarith)
          rw [div_div, div_div]
          apply div_le_div_of_nonneg_left hnum0 (by positivity)
          nlinarith [Real.sqrt_nonneg S]
        ·
          push Not at hSK
          refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
          have hbt0 : 0 ≤ btil H (a * η) w := btil_nonneg H (a * η) w
          refine (Pt_le_exp ht0 hbt0).trans (Real.exp_le_exp.2 ?_)
          set y₀ := num / √((4 * s + 1) * η) with hy₀
          have hy₀b : y₀ ≤ btil H (a * η) w := by
            rw [hbt, hy₀]
            exact div_le_div_of_nonneg_left hnum0 (Real.sqrt_pos.2 (by positivity))
              (Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_right ha1 hη.le]))
          have hy₀0 : 0 ≤ y₀ := by positivity
          have hy2 : y₀ ^ 2 = m * (‖(w : V)‖ ^ 2 - 1) ^ 2 / (2 * ((4 * s + 1) * η)) := by
            rw [hy₀, div_pow, hnum, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            field_simp
          have h1 : y₀ ^ 2 ≤ btil H (a * η) w ^ 2 := pow_le_pow_left₀ hy₀0 hy₀b 2
          have h2 : -(btil H (a * η) w ^ 2) / (4 * t) ≤ -(y₀ ^ 2) / (4 * t) := by
            apply div_le_div_of_nonneg_right (by linarith) (by positivity)
          refine h2.trans (le_of_eq ?_)
          rw [hy2]
          have hnw : ‖(w : V)‖ = ‖w‖ := rfl
          rw [hnw]
          field_simp
          ring
      · rw [indicator_of_notMem hw, indicator_of_notMem hw, add_zero]
        exact bot_le
    have hann_h : ∫⁻ w : W, ann.indicator (fun w => ENNReal.ofReal (h w)) w ≤
        ENNReal.ofReal (vb * (√(1 + ρ) ^ j + 2 ^ j * e₀)) := by
      have hpt2 : ∀ w : W, ann.indicator (fun w => ENNReal.ofReal (h w)) w ≤
          (closedBall (0 : W) √(1 + ρ)).indicator (fun _ => 1) w +
          (closedBall (0 : W) 2).indicator (fun _ => ENNReal.ofReal e₀) w := by
        intro w
        by_cases hw : w ∈ ann
        · rw [indicator_of_mem hw]
          have hw2 : w ∈ closedBall (0 : W) 2 := by rw [mem_closedBall_zero_iff]; exact hw.2
          by_cases hρw : ‖w‖ ^ 2 ≤ 1 + ρ
          · have hwb : w ∈ closedBall (0 : W) √(1 + ρ) := by
              rw [mem_closedBall_zero_iff]; exact Real.le_sqrt_of_sq_le hρw
            rw [indicator_of_mem hwb]
            refine le_add_right ?_
            rw [← ENNReal.ofReal_one]
            apply ENNReal.ofReal_le_ofReal
            rw [hh, Real.exp_le_one_iff]
            have : 0 ≤ m * (‖w‖ ^ 2 - 1) ^ 2 / (8 * t * (4 * s + 1) * η) := by positivity
            rw [neg_div]; linarith
          · push Not at hρw
            rw [indicator_of_mem hw2]
            refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
            rw [hh, he₀]
            apply Real.exp_le_exp.2
            rw [neg_div, neg_div, neg_le_neg_iff]
            have hρ2 : ρ ^ 2 ≤ (‖w‖ ^ 2 - 1) ^ 2 := pow_le_pow_left₀ hρ (by linarith) 2
            have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
            calc m * ρ ^ 2 / (8 * s * (4 * s + 1) * η)
                ≤ m * (‖w‖ ^ 2 - 1) ^ 2 / (8 * s * (4 * s + 1) * η) := by gcongr
              _ ≤ m * (‖w‖ ^ 2 - 1) ^ 2 / (8 * t * (4 * s + 1) * η) := by gcongr
        · rw [indicator_of_notMem hw]; exact bot_le
      calc ∫⁻ w : W, ann.indicator (fun w => ENNReal.ofReal (h w)) w
          ≤ ∫⁻ w : W, ((closedBall (0 : W) √(1 + ρ)).indicator (fun _ => 1) w +
              (closedBall (0 : W) 2).indicator (fun _ => ENNReal.ofReal e₀) w) := lintegral_mono hpt2
        _ = volume (closedBall (0 : W) √(1 + ρ)) + ENNReal.ofReal e₀ * volume (closedBall (0 : W) 2) := by
            rw [lintegral_add_left ((measurable_const.indicator measurableSet_closedBall)),
              lintegral_indicator_const measurableSet_closedBall,
              lintegral_indicator_const measurableSet_closedBall, one_mul]
        _ = ENNReal.ofReal (vb * (√(1 + ρ) ^ j + 2 ^ j * e₀)) := by
            rw [hball _ (Real.sqrt_nonneg _), hball 2 (by norm_num), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring
    have hker := shell_kernel hm H hH W hW ht' hε0 hε hx
    calc ∫⁻ w : W, ann.indicator (fun w => ENNReal.ofReal (Pt t (btil H (a * η) w))) w
        ≤ ∫⁻ w : W, ((shellSet H W).indicator
            (fun w => ENNReal.ofReal (Pt (l2 * t) (bval H (w : V)))) w +
            ann.indicator (fun w => ENNReal.ofReal (h w)) w) := lintegral_mono hpt
      _ = (∫⁻ w : W, (shellSet H W).indicator
            (fun w => ENNReal.ofReal (Pt (l2 * t) (bval H (w : V)))) w) +
          ∫⁻ w : W, ann.indicator (fun w => ENNReal.ofReal (h w)) w := by
          refine lintegral_add_right _ (Measurable.indicator ?_ hannm)
          refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
          simp only [hh]
          fun_prop
      _ ≤ ENNReal.ofReal (2 * vb * (Real.exp (l2 * t + a) + 1)) +
          ENNReal.ofReal (vb * (√(1 + ρ) ^ j + 2 ^ j * e₀)) := by
          refine add_le_add (hker.trans (ENNReal.ofReal_le_ofReal ?_)) hann_h
          gcongr
      _ ≤ ENNReal.ofReal (2 * vb * (Real.exp (l2 * t + a) + 1) + 3 * vb) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have : vb * (√(1 + ρ) ^ j + 2 ^ j * e₀) ≤ vb * 3 := by gcongr
          linarith

  have hexpint : ∫ t in (0:ℝ)..s, Real.exp (l2 * t + a) =
      Real.exp (l2 * s + a) / l2 - Real.exp (l2 * 0 + a) / l2 := by
    have hl20 : l2 ≠ 0 := by linarith
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.exp (l2 * t + a) / l2)
    · intro t _
      refine ((((hasDerivAt_id t).const_mul l2).add_const a).exp.div_const l2).congr_deriv ?_
      simp only [id, mul_one]
      field_simp
    · exact (by fun_prop : Continuous fun t => Real.exp (l2 * t + a)).intervalIntegrable _ _
  have hTint : ∫⁻ t in Ioc 0 s, ENNReal.ofReal (2 * vb * (Real.exp (l2 * t + a) + 1) + 3 * vb) ≤
      ENNReal.ofReal (2 * vb * Real.exp (s + 2 * a) + 5 * vb * s) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous fun t => 2 * vb * (Real.exp (l2 * t + a) + 1) + 3 * vb).integrableOn_Ioc)
      (Filter.Eventually.of_forall fun t => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← intervalIntegral.integral_of_le hs0]
    have hint : ∫ t in (0:ℝ)..s, (2 * vb * (Real.exp (l2 * t + a) + 1) + 3 * vb) =
        2 * vb * (∫ t in (0:ℝ)..s, Real.exp (l2 * t + a)) + 5 * vb * s := by
      have hc : Continuous fun t => Real.exp (l2 * t + a) := by fun_prop
      have i1 : IntervalIntegrable (fun t => 2 * vb * (Real.exp (l2 * t + a) + 1)) volume 0 s :=
        (by fun_prop : Continuous fun t => 2 * vb * (Real.exp (l2 * t + a) + 1)).intervalIntegrable _ _
      have hA := intervalIntegral.integral_add i1 (intervalIntegrable_const (c := 3 * vb))
      have hB : ∫ t in (0:ℝ)..s, 2 * vb * (Real.exp (l2 * t + a) + 1) =
          2 * vb * ∫ t in (0:ℝ)..s, (Real.exp (l2 * t + a) + 1) :=
        intervalIntegral.integral_const_mul _ _
      have hC := intervalIntegral.integral_add (hc.intervalIntegrable (μ := volume) 0 s)
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 s)
      rw [hA, hB, hC]
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
    rw [hint, hexpint]
    have h1 : Real.exp (l2 * s + a) / l2 ≤ Real.exp (s + 2 * a) := by
      rw [div_le_iff₀ (by linarith), hl2s]
      have : Real.exp (s + a + a) = Real.exp (s + 2 * a) := by ring_nf
      rw [this]
      exact le_mul_of_one_le_right (Real.exp_pos _).le hl21
    have h2 : 0 ≤ Real.exp (l2 * 0 + a) / l2 := by positivity
    have h3 := mul_le_mul_of_nonneg_left
      (show Real.exp (l2 * s + a) / l2 - Real.exp (l2 * 0 + a) / l2 ≤ Real.exp (s + 2 * a) by
        linarith) (show (0:ℝ) ≤ 2 * vb by positivity)
    linarith

  have hgc : Continuous fun w : W => gReg H s (a * η) w :=
    (gReg_locallyLipschitz H hs0 (mul_pos ha hη)).continuous.comp continuous_subtype_val
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun w : W => gReg_nonneg H hs0 (a * η) (w : V))
    (hgc.aestronglyMeasurable (μ := volume))]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  have hpt0 : ∀ w : W, ENNReal.ofReal (gReg H s (a * η) w) ≤
      (closedBall (0 : W) 1).indicator (fun _ => ENNReal.ofReal s) w +
      ann.indicator (fun w => ENNReal.ofReal (Ft s (btil H (a * η) w))) w := by
    intro w
    by_cases h1 : ‖w‖ ≤ 1
    · rw [indicator_of_mem (show w ∈ closedBall (0 : W) 1 by rwa [mem_closedBall_zero_iff])]
      exact le_add_right (ENNReal.ofReal_le_ofReal (gReg_le H hs0 (a * η) w))
    · push Not at h1
      by_cases h2 : ‖w‖ ≤ 2
      · rw [indicator_of_mem (show w ∈ ann from ⟨h1, h2⟩)]
        exact le_add_left (ENNReal.ofReal_le_ofReal (gReg_le_Ft H s (a * η) w))
      · push Not at h2
        rw [show gReg H s (a * η) w = 0 from gReg_eq_zero H hs0 (a * η) h2, ENNReal.ofReal_zero]
        exact bot_le
  have hFm : Measurable (Function.uncurry fun (w : W) (t : ℝ) =>
      ann.indicator (fun w => ENNReal.ofReal (Pt t (btil H (a * η) w))) w) := by
    have : (Function.uncurry fun (w : W) (t : ℝ) =>
        ann.indicator (fun w => ENNReal.ofReal (Pt t (btil H (a * η) w))) w) =
        (ann ×ˢ (univ : Set ℝ)).indicator (fun p : W × ℝ => ENNReal.ofReal (Pt p.2 (btil H (a * η) p.1))) := by
      ext ⟨w, t⟩
      by_cases hw : w ∈ ann
      · simp [Function.uncurry, hw]
      · simp [Function.uncurry, hw]
    rw [this]
    refine Measurable.indicator ?_ (hannm.prod MeasurableSet.univ)
    exact ENNReal.measurable_ofReal.comp (measurable_Pt_uncurry.comp
      (measurable_snd.prodMk (hbc.measurable.comp measurable_fst)))
  have hshell : ∫⁻ w : W, ann.indicator (fun w => ENNReal.ofReal (Ft s (btil H (a * η) w))) w ≤
      ENNReal.ofReal (2 * vb * Real.exp (s + 2 * a) + 5 * vb * s) := by
    have e : ∀ w : W, ann.indicator (fun w => ENNReal.ofReal (Ft s (btil H (a * η) w))) w =
        ∫⁻ t in Ioc 0 s, ann.indicator (fun w => ENNReal.ofReal (Pt t (btil H (a * η) w))) w := by
      intro w
      by_cases hw : w ∈ ann
      · simp only [indicator_of_mem hw]; exact ofReal_Ft hs0 _
      · simp only [indicator_of_notMem hw, lintegral_zero]
    simp_rw [e]
    rw [lintegral_lintegral_swap hFm.aemeasurable]
    exact (setLIntegral_mono' measurableSet_Ioc hTime).trans hTint
  calc ∫⁻ w : W, ENNReal.ofReal (gReg H s (a * η) w)
      ≤ ∫⁻ w : W, ((closedBall (0 : W) 1).indicator (fun _ => ENNReal.ofReal s) w +
          ann.indicator (fun w => ENNReal.ofReal (Ft s (btil H (a * η) w))) w) := lintegral_mono hpt0
    _ = (∫⁻ w : W, (closedBall (0 : W) 1).indicator (fun _ => ENNReal.ofReal s) w) +
          ∫⁻ w : W, ann.indicator (fun w => ENNReal.ofReal (Ft s (btil H (a * η) w))) w :=
        lintegral_add_left (measurable_const.indicator measurableSet_closedBall) _
    _ ≤ ENNReal.ofReal (s * vb) + ENNReal.ofReal (2 * vb * Real.exp (s + 2 * a) + 5 * vb * s) := by
        refine add_le_add (le_of_eq ?_) hshell
        rw [lintegral_indicator_const measurableSet_closedBall, hball 1 zero_le_one, one_pow, one_mul,
          ← ENNReal.ofReal_mul hs0]
    _ ≤ ENNReal.ofReal (vb * (6 * s + 2 * Real.exp (s + 2 * a))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        exact le_of_eq (by ring)

end Integral

end Ell

open Ell

theorem sharp_shell_majorant (δ : ℝ) (hδ : 0 < δ) : ∃ d₀ : ℕ, ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V], d₀ ≤ finrank ℝ V →
    ∀ {m : ℕ} (H : Fin m → V →ₗ[ℝ] V), IsDeformFamily H →
    (finrank ℝ V : ℝ) ^ ((19 : ℝ) / 10) ≤ m →
    ∀ s : ℝ, Real.log (finrank ℝ V) ≤ s → s ≤ 20 * Real.log (finrank ℝ V) →
    ∀ κ : ℝ, 0 ≤ κ → κ ≤ (finrank ℝ V : ℝ) ^ (-(1 : ℝ) / 3) →
    ∃ g : V → ℝ, (∀ v, 0 ≤ g v) ∧ (∃ K : NNReal, LipschitzWith K g) ∧
      (∀ v, 2 < ‖v‖ → g v = 0) ∧
      (∀ v, 1 < ‖v‖ → ‖v‖ ≤ 1 + 4 * κ → ∑ k, (inner ℝ (H k v) v) ^ 2 ≠ 0 → Ft s (bval H v) ≤ g v) ∧
      ∫ v, g v ≤ vball (finrank ℝ V) * (2 * Real.exp (s + δ)) ∧
      ∀ W : Submodule ℝ V, 0 < finrank ℝ W →
        ∫ x : W, g x ≤ vball (finrank ℝ W) * (2 * Real.exp (s + δ)) := by
  set a := min (δ / 4) 1 with ha
  have ha0 : 0 < a := lt_min (by positivity) zero_lt_one
  have ha1 : a ≤ 1 := min_le_right _ _
  have haδ : a ≤ δ / 4 := min_le_left _ _
  refine ⟨max (10 ^ 90) ⌈(1 / a) ^ 30⌉₊, ?_⟩
  intro V _ _ _ _ _ hdV m H hH hm s hls hs2 κ _ hκ1
  set d := finrank ℝ V with hd
  have hd90 : 10 ^ 90 ≤ d := le_of_max_le_left hdV
  obtain ⟨r, hr, hdr, hε, hm19, hlog⟩ := shx_rho d hd90
  have hr0 : 0 < r := by linarith
  have hdpos : (0 : ℝ) < d := by rw [hdr]; positivity
  have hpos : 0 < d := Nat.cast_pos.mp hdpos
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
  have har : 1 ≤ a * r := by
    have hpow : (1 / a) ^ 30 ≤ (d : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_of_max_le_right hdV))
    rw [hdr] at hpow
    have hdiv := le_of_pow_le_pow_left₀ (by norm_num : (30 : ℕ) ≠ 0) hr0.le hpow
    rw [div_le_iff₀ ha0, mul_comm] at hdiv
    exact hdiv
  have hs1 : 1 ≤ s := by
    have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
    have hdlog : 1 ≤ Real.log d := by
      rw [Real.le_log_iff_exp_le hdpos]
      linarith [Real.exp_one_lt_d9]
    exact hdlog.trans hls
  have hs0 : 0 ≤ s := by linarith
  have hsr : s ≤ 600 * r := by linarith
  have hmr : r ^ 57 ≤ m := by rw [← hm19]; exact hm
  have hm0 : 0 < m := Nat.cast_pos.mp (lt_of_lt_of_le (pow_pos hr0 _) hmr)
  set ε := (d : ℝ) ^ (-(1 : ℝ) / 3) with he
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hdpos _
  have hε8 : ε ≤ 1 / 8 := by
    rw [hε, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have h := shx_pow hr 10
    norm_num at h
    linarith
  set η : ℝ := 1 / (d : ℝ) ^ 4 with hη
  have hη0 : 0 < η := by positivity
  have hext : 6 * s + 2 * Real.exp (s + 2 * a) ≤ 2 * Real.exp (s + δ) := by
    have hsExp : (d : ℝ) ≤ Real.exp (s + 2 * a) := by
      rw [← Real.log_le_iff_le_exp hdpos]
      linarith
    have hgap : 3 * s ≤ a * Real.exp (s + 2 * a) := by
      have h28 : 1800 ≤ r ^ 28 := by
        have h := shx_pow hr 28
        norm_num at h
        linarith
      calc 3 * s ≤ 1800 * r := by linarith
        _ ≤ r ^ 28 * r := mul_le_mul_of_nonneg_right h28 hr0.le
        _ ≤ a * r * (r ^ 28 * r) := le_mul_of_one_le_left (by positivity) har
        _ = a * d := by rw [hdr]; ring
        _ ≤ a * Real.exp (s + 2 * a) := mul_le_mul_of_nonneg_left hsExp ha0.le
    have hstep : Real.exp (s + 2 * a) * (a + 1) ≤ Real.exp (s + δ) := by
      calc Real.exp (s + 2 * a) * (a + 1) ≤ Real.exp (s + 2 * a) * Real.exp a :=
            mul_le_mul_of_nonneg_left (Real.add_one_le_exp a) (Real.exp_pos _).le
        _ ≤ Real.exp (s + δ) := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    linarith
  have hW : ∀ W : Submodule ℝ V, 0 < finrank ℝ W →
      ∫ x : W, gReg H s (a * η) x ≤ vball (finrank ℝ W) * (2 * Real.exp (s + δ)) := by
    intro W hWpos
    have hjd : finrank ℝ W ≤ d := Submodule.finrank_le W
    refine le_trans (integral_gReg_sharp hm0 H hH W hWpos hs1 hη0 ha0 ha1 hε0 (by linarith)
      (ρ := 1 / (d : ℝ)) (by positivity) ?_ (shx_d hr hmr hs1 hsr hdr hjd))
      (mul_le_mul_of_nonneg_left hext (Mach.vball_pos _).le)
    intro t ht htmax
    have htr : t ≤ 601 * r := by linarith
    have hjr : (finrank ℝ W : ℝ) ≤ r ^ 30 := by rw [← hdr]; exact_mod_cast hjd
    obtain ⟨h1, h2⟩ := sharp_kernel_bound hr har ha0 hε hmr ht htr hjr
    exact ⟨h1, h2, shx_c3 hr hε hmr ht htr hdr hjd⟩
  refine ⟨gReg H s (a * η), gReg_nonneg H hs0 (a * η),
    lipschitz_of_locallyLipschitz' (gReg_locallyLipschitz H hs0 (mul_pos ha0 hη0))
      (fun v hv => gReg_eq_zero H hs0 (a * η) hv),
    fun v hv => gReg_eq_zero H hs0 (a * η) hv, ?_, ?_, hW⟩
  · intro v hv1 hv2 hc
    exact Ft_bval_le_gReg H hs0 (mul_pos ha0 hη0) hv1 (by linarith) hc
  · have htop := hW ⊤ (by rw [finrank_top]; exact hpos)
    rw [finrank_top] at htop
    let e := LinearIsometryEquiv.ofTop (E := V) (⊤ : Submodule ℝ V) rfl
    rw [← (e.measurePreserving).integral_comp e.toHomeomorph.measurableEmbedding]
    simpa [e] using htop

theorem sharp_shell_integral (δ : ℝ) (hδ : 0 < δ) :
    ∃ d₀ : ℕ, ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V], d₀ ≤ finrank ℝ V →
    ∀ {m : ℕ} (H : Fin m → V →ₗ[ℝ] V), IsDeformFamily H →
    (finrank ℝ V : ℝ) ^ ((19 : ℝ) / 10) ≤ m →
    ∀ s : ℝ, Real.log (finrank ℝ V) ≤ s → s ≤ 20 * Real.log (finrank ℝ V) →
    ∀ W : Submodule ℝ V, 0 < finrank ℝ W →
      ∫ w : W in {w : W | 1 < ‖w‖ ∧ ‖w‖ ≤ 1 + 80 * √(finrank ℝ V * s / m) ∧
        ∑ k, (inner ℝ (H k w) (w : V)) ^ 2 ≠ 0}, Ft s (bval H (w : V)) ≤
        (2 + δ) * vball (finrank ℝ W) * Real.exp s := by
  obtain ⟨d₀, hmaj⟩ := sharp_shell_majorant (Real.log (1 + δ / 2)) (Real.log_pos (by linarith))
  refine ⟨max d₀ (10 ^ 90), ?_⟩
  intro V _ _ _ _ _ hdV m H hH hm s hls hsu W hW
  set d := finrank ℝ V
  obtain ⟨r, hr, hdr, hε, hm19, hlog⟩ := shx_rho d (le_of_max_le_right hdV)
  have hr0 : 0 < r := by linarith
  have hd1 : (1 : ℝ) ≤ d := by rw [hdr]; exact one_le_pow₀ (by linarith)
  have hs0 : 0 ≤ s := (Real.log_nonneg hd1).trans hls
  have hm0 : 0 < (m : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith : (0:ℝ) < d) _) hm
  set κ := 20 * √(d * s / m) with hκ
  have hbound : κ ≤ (d : ℝ) ^ (-(1 : ℝ) / 3) := by
    rw [hκ, hε, inv_eq_one_div, mul_comm, ← le_div_iff₀ (by norm_num : (0:ℝ) < 20),
      Real.sqrt_le_left (by positivity), div_le_iff₀ hm0]
    have h6 : (240000 : ℝ) ≤ r ^ 6 := by
      have h := shx_pow hr 6
      norm_num at h
      linarith
    have hmr : r ^ 57 ≤ (m : ℝ) := by rw [← hm19]; exact hm
    have hsr : s ≤ 600 * r := by linarith
    rw [hdr]
    field_simp
    calc
      _ ≤ 400 * r ^ 30 * (600 * r) * r ^ 20 := by
        nlinarith [mul_le_mul_of_nonneg_left hsr (show 0 ≤ r ^ 50 by positivity)]
      _ = 240000 * r ^ 51 := by ring
      _ ≤ r ^ 6 * r ^ 51 := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = r ^ 57 := by ring
      _ ≤ m := hmr
  obtain ⟨g, hg0, ⟨K, hgK⟩, hg2, hgF, -, hgW⟩ := hmaj (le_of_max_le_left hdV) H hH hm s
    hls hsu κ (by positivity) hbound
  let A := {w : W | 1 < ‖w‖ ∧ ‖w‖ ≤ 1 + 80 * √(d * s / m) ∧
    ∑ k, (inner ℝ (H k w) (w : V)) ^ 2 ≠ 0}
  have hc : Continuous fun w : W => ∑ k, (inner ℝ (H k w) (w : V)) ^ 2 :=
    continuous_finsetSum _ fun k _ => ((continuous_cH H k).comp continuous_subtype_val).pow 2
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      ((measurableSet_le continuous_norm.measurable measurable_const).inter
        (isOpen_compl_singleton.preimage hc).measurableSet)
  have hgi : Integrable (fun w : W => g (w : V)) :=
    Mach.integrable_of_vanish (hgK.continuous.comp continuous_subtype_val) 2 (fun w hw => hg2 w hw)
  have hdom : ∀ w ∈ A, Ft s (bval H (w : V)) ≤ g w := by
    intro w hw
    apply hgF w hw.1 _ hw.2.2
    change ‖w‖ ≤ 1 + 4 * κ
    rw [hκ]
    linarith [hw.2.1]
  have hfi : IntegrableOn (fun w : W => Ft s (bval H (w : V))) A := by
    refine hgi.integrableOn.mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      apply (ShellAux.Ft_lipschitz hs0).continuous.measurable.comp
      unfold bval
      exact (measurable_const.mul
        (((continuous_norm.comp continuous_subtype_val).pow 2).measurable.sub measurable_const)).div
          (Real.continuous_sqrt.comp hc).measurable
    · filter_upwards [ae_restrict_mem hA] with w hw
      have hw1 : 1 < ‖(w : V)‖ := hw.1
      have hb : 0 ≤ bval H (w : V) :=
        div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by nlinarith)) (Real.sqrt_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg (Ft_nonneg hs0 hb)]
      exact hdom w hw
  refine (setIntegral_mono_on hfi hgi.integrableOn hA hdom).trans ?_
  refine (setIntegral_le_integral hgi (Filter.Eventually.of_forall fun w => hg0 w)).trans ?_
  refine (hgW W hW).trans (le_of_eq ?_)
  rw [Real.exp_add, Real.exp_log (by positivity : 0 < 1 + δ / 2)]
  ring

end SpherePack
