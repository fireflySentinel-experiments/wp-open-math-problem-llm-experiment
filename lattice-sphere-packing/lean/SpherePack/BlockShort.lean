module

public import SpherePack.Blocks

@[expose] public section

open Matrix Filter
namespace SpherePack.Blocks

variable {G : Type} [CommGroup G] [Fintype G]

theorem nonzero_mod {a r : ℕ} (ha : 0 < a) (hr : 2 ≤ r)
    (A : G →* Matrix (Fin a) (Fin a) ℤ)
    (hirr : ∀ x : Fin a → ℤ, x ≠ 0 → ∃ g : Fin a → G,
      (Matrix.of fun j k => ((A (g j)) *ᵥ x) k).det ≠ 0) (C : ℝ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (w : Fin a → ZMod p), w ≠ 0 →
      (∀ g : G, ∃ c : ZMod p, ∀ x : Fin a → ℤ,
        (∑ j, w j * (((A g *ᵥ x) j : ℤ) : ZMod p)) = c * ∑ j, w j * (x j : ZMod p)) →
      ∀ x : Fin a → ℤ, x ≠ 0 →
      (∀ j, |(x j : ℝ)| ≤ C * (p : ℝ) ^ ((1 : ℝ) / (a * r : ℝ))) →
      ∑ j, w j * (x j : ZMod p) ≠ 0 := by
  classical
  let M (g : Fin a → G) (x : Fin a → ℤ) := Matrix.of fun j k => ((A (g j)) *ᵥ x) k
  let d : ℝ := 1 / (a * r : ℝ)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hd : 0 < 1 - d * a := by
    have he : d * a = 1 / (r : ℝ) := by
      have hr0 : (0 : ℝ) < r := by linarith
      unfold d
      field_simp
    rw [he, sub_pos, div_lt_iff₀ (by linarith : (0 : ℝ) < r)]
    linarith
  have hsmall : ∀ᶠ p : ℕ in atTop, ∀ g : Fin a → G, ∀ x : Fin a → ℤ,
      (∀ j, |(x j : ℝ)| ≤ C * (p : ℝ) ^ d) → |((M g x).det : ℝ)| < p := by
    refine eventually_all.mpr fun g => ?_
    let f := Int.castRingHom ℝ
    let T (y : Fin a → ℝ) := Matrix.of fun j k => ((A (g j)).map f *ᵥ y) k
    have hT : Continuous T := by
      apply continuous_matrix
      intro j k
      simp only [T, Matrix.of_apply, Matrix.mulVec, dotProduct]
      fun_prop
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin a → ℝ) |C|).exists_bound_of_continuousOn
      hT.matrix_det.continuousOn
    filter_upwards [(tendsto_rpow_atTop hd |>.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop B), eventually_gt_atTop (0 : ℕ)] with p hp hp0
    intro x hx
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
    change B < (p : ℝ) ^ (1 - d * a) at hp
    let t := (p : ℝ) ^ d
    have ht : 0 < t := Real.rpow_pos_of_pos hp' _
    let y : Fin a → ℝ := fun i => (x i : ℝ) / t
    have hy : y ∈ Metric.closedBall (0 : Fin a → ℝ) |C| := by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (abs_nonneg C)]
      intro i
      rw [Real.norm_eq_abs, show y i = (x i : ℝ) / t from rfl, abs_div, abs_of_pos ht, div_le_iff₀ ht]
      exact (hx i).trans (mul_le_mul_of_nonneg_right (le_abs_self C) ht.le)
    have hty : f ∘ x = t • y := by
      funext i
      change (x i : ℝ) = t * ((x i : ℝ) / t)
      field_simp
    have hm : f.mapMatrix (M g x) = t • T y := by
      ext j k
      change f (((A (g j)) *ᵥ x) k) = t * ((A (g j)).map f *ᵥ y) k
      rw [RingHom.map_mulVec, hty, Matrix.mulVec_smul]
      rfl
    have hdet : ((M g x).det : ℝ) = t ^ a * (T y).det := by
      change f (M g x).det = _
      rw [RingHom.map_det, hm, Matrix.det_smul, Fintype.card_fin]
    rw [hdet, abs_mul, abs_of_pos (pow_pos ht a)]
    have hb : |(T y).det| ≤ B := by simpa only [Real.norm_eq_abs] using hB y hy
    calc
      _ < t ^ a * (p : ℝ) ^ (1 - d * a) :=
        mul_lt_mul_of_pos_left (hb.trans_lt hp) (pow_pos ht _)
      _ = p := by
        unfold t
        rw [← Real.rpow_mul_natCast hp'.le, ← Real.rpow_add hp', add_sub_cancel, Real.rpow_one]
  filter_upwards [hsmall] with p hp
  intro hp' w hw heig x hx hb hzero
  obtain ⟨g, hg⟩ := hirr x hx
  let f := Int.castRingHom (ZMod p)
  have hmul : (f.mapMatrix (M g x)) *ᵥ w = 0 := by
    funext j
    obtain ⟨c, hc⟩ := heig (g j)
    change (∑ k, (((A (g j) *ᵥ x) k : ℤ) : ZMod p) * w k) = 0
    simp_rw [mul_comm _ (w _)]
    rw [hc x, hzero, mul_zero]
  have hdet : f (M g x).det = 0 := by
    rw [RingHom.map_det]
    by_contra hn
    apply hw
    exact Matrix.mulVec_injective_of_det_ne_zero hn (hmul.trans (Matrix.mulVec_zero _).symm)
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (M g x).det p).mp hdet
  have hge : (p : ℤ) ≤ |(M g x).det| := Int.le_abs_of_dvd hg hdvd
  exact (not_le.mpr (hp g x hb)) (by exact_mod_cast hge)

end SpherePack.Blocks
