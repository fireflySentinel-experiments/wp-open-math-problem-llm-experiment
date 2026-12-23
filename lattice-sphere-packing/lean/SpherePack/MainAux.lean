module

public import SpherePack.Defs

@[expose] public section

open Module Real Filter MeasureTheory Metric
noncomputable section
namespace SpherePack

lemma volume_ball_half_toReal (d : ℕ) (hd : 0 < d) :
    (volume (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))).toReal = (1 / 2) ^ d * vball d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal]
  · rfl
  · exact div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
      (Real.Gamma_pos_of_pos (by positivity)).le

lemma vball_pos (d : ℕ) : 0 < vball d :=
  div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _) (Real.Gamma_pos_of_pos (by positivity))

lemma eventually_log_bound (C₁ : ℝ) (hC₁ : 0 ≤ C₁) :
    ∀ᶠ T : ℝ in atTop, Real.log 4 + C₁ * (T ^ ((2:ℝ)/3) * Real.log T ^ ((1:ℝ)/3)) ≤ T / 10 := by
  obtain ⟨δ, hδ0, h3⟩ : ∃ δ : ℝ, 0 < δ ∧ C₁ * δ ≤ 1 / 20 :=
    ⟨1 / (20 * (C₁ + 1)), by positivity, by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith⟩
  have hε := Real.isLittleO_log_id_atTop.def (show (0:ℝ) < δ ^ 3 by positivity)
  filter_upwards [hε, eventually_ge_atTop (max 1 (20 * Real.log 4))] with T hT hT1
  have hT1' : 1 ≤ T := le_trans (le_max_left _ _) hT1
  have hT4 : 20 * Real.log 4 ≤ T := le_trans (le_max_right _ _) hT1
  have hT0 : 0 ≤ T := by linarith
  have hlog0 : 0 ≤ Real.log T := Real.log_nonneg hT1'
  simp only [id, Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg hT0] at hT
  have h1 : Real.log T ^ ((1:ℝ)/3) ≤ δ * T ^ ((1:ℝ)/3) := by
    calc Real.log T ^ ((1:ℝ)/3) ≤ (δ ^ 3 * T) ^ ((1:ℝ)/3) :=
          Real.rpow_le_rpow hlog0 hT (by norm_num)
      _ = (δ ^ 3) ^ ((1:ℝ)/3) * T ^ ((1:ℝ)/3) := Real.mul_rpow (by positivity) hT0
      _ = δ * T ^ ((1:ℝ)/3) := by
        congr 1
        rw [show ((1:ℝ)/3) = ((3:ℕ):ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast hδ0.le (by norm_num)
  have h2 : T ^ ((2:ℝ)/3) * T ^ ((1:ℝ)/3) = T := by
    rw [← Real.rpow_add' hT0 (by norm_num)]; norm_num
  have hA : 0 ≤ T ^ ((2:ℝ)/3) := Real.rpow_nonneg hT0 _
  have h4 : C₁ * (T ^ ((2:ℝ)/3) * Real.log T ^ ((1:ℝ)/3)) ≤
      C₁ * (T ^ ((2:ℝ)/3) * (δ * T ^ ((1:ℝ)/3))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hA) hC₁
  have h5 : C₁ * (T ^ ((2:ℝ)/3) * (δ * T ^ ((1:ℝ)/3))) = (C₁ * δ) * T := by
    calc C₁ * (T ^ ((2:ℝ)/3) * (δ * T ^ ((1:ℝ)/3)))
        = (C₁ * δ) * (T ^ ((2:ℝ)/3) * T ^ ((1:ℝ)/3)) := by ring
      _ = (C₁ * δ) * T := by rw [h2]
  have h6 : (C₁ * δ) * T ≤ 1 / 20 * T := mul_le_mul_of_nonneg_right h3 hT0
  linarith

lemma eventually_m_bound (C₁ : ℝ) (hC₁ : 0 ≤ C₁) :
    ∀ᶠ d : ℕ in atTop, 4 * (d:ℝ) ^ ((19:ℝ)/10) ≤
      (d:ℝ) ^ 2 * Real.exp (-C₁ * Real.log d ^ ((2:ℝ)/3) * Real.log (Real.log d) ^ ((1:ℝ)/3)) := by
  have h := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_log_bound C₁ hC₁)
  filter_upwards [h, eventually_ge_atTop 1] with d hd hd1
  simp only [Function.comp_apply] at hd
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd1
  have h2 : Real.exp (2 * Real.log d) = (d:ℝ) ^ 2 := by
    have := Real.exp_nat_mul (Real.log d) 2
    push_cast at this
    rw [this, Real.exp_log hd0]
  have h4 : Real.exp (Real.log 4) = 4 := Real.exp_log (by norm_num)
  rw [Real.rpow_def_of_pos hd0, ← h2, ← h4, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have : -C₁ * Real.log d ^ ((2:ℝ)/3) * Real.log (Real.log d) ^ ((1:ℝ)/3) =
      -(C₁ * (Real.log d ^ ((2:ℝ)/3) * Real.log (Real.log d) ^ ((1:ℝ)/3))) := by ring
  rw [this]
  linarith

lemma m_bound {d E A M m D : ℝ} (hd : 0 < d) (hMd : M ≤ d) (hprod : d ^ 3 * E ≤ A ^ 2 * M)
    (hm : A ^ 2 / 4 ≤ m) (hE : 4 * D ≤ d ^ 2 * E) : D ≤ m := by
  have h1 : A ^ 2 * M ≤ A ^ 2 * d := mul_le_mul_of_nonneg_left hMd (sq_nonneg A)
  have h2 : d * (d ^ 2 * E) ≤ d * A ^ 2 := by
    calc d * (d ^ 2 * E) = d ^ 3 * E := by ring
      _ ≤ A ^ 2 * M := hprod
      _ ≤ A ^ 2 * d := h1
      _ = d * A ^ 2 := by ring
  have h3 : d ^ 2 * E ≤ A ^ 2 := le_of_mul_le_mul_left h2 hd
  linarith

end SpherePack
