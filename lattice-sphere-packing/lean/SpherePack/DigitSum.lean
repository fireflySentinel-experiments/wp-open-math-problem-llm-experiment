module

public import SpherePack.DigitSumAux4

@[expose] public section

open Real
noncomputable section
namespace SpherePack
namespace DigitSum

def sigma (p u : ℕ) : ℕ := (Nat.digits p u).sum

open DigitSumAux Finset

private lemma alpha_upper (k : ℕ) (hk : 2 ≤ k) :
    √(Real.log k / k) ≤ 1 / 2 + (2 / 5) / (k : ℝ) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < k / 4)
  rw [Real.log_div hk0.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h
  push_cast at h
  have hlog : Real.log k ≤ (k : ℝ) / 4 + 2 / 5 := by linarith [Real.log_two_lt_d9]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h' := div_le_div_of_nonneg_right hlog hk0.le
  rw [add_div, div_right_comm, div_self hk0.ne'] at h'
  nlinarith [sq_nonneg ((2 / 5) / (k : ℝ))]

private lemma logG_concave (p k : ℕ) (hp : 2 ≤ p) (n : ℕ) (hn : 1 ≤ n) :
    Real.log (G p k (n - 1 : ℕ)) + Real.log (G p k (n + 1 : ℕ)) ≤ 2 * Real.log (G p k n) := by
  have hGpos : ∀ a : ℕ, 0 < G p k a := fun a => lt_of_lt_of_le one_pos (G_pos p k hp (by positivity))
  have h := G_logconcave p hp k n
  have e1 : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by push_cast [hn]; ring
  have e2 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2] at h
  rw [← Real.log_mul (hGpos _).ne' (hGpos _).ne', show 2 * Real.log (G p k n) = Real.log (G p k n ^ 2) by
    rw [Real.log_pow]; norm_num]
  exact Real.log_le_log (mul_pos (hGpos _) (hGpos _)) h

set_option maxHeartbeats 600000 in
private lemma grid_count (p k : ℕ) (hp : 2 ≤ p) (hk : 2 ≤ k) :
    √(Real.log k / k) * (p : ℝ) ^ k ≤ G p k (↑(k * (p - 1) / 2 + (p - 1)) : ℤ) := by
  set z := k * (p - 1) with hz
  set x := z / 2 with hx
  set y := x + (p - 1) with hy
  set N := (p : ℝ) ^ k with hN
  have hN0 : 0 < N := by rw [hN]; positivity
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) - 1 := by linarith
  have hzZ : (z : ℤ) = k * ((p : ℤ) - 1) := by rw [hz]; push_cast [show 1 ≤ p by omega]; rfl
  have hzR : (z : ℝ) = k * ((p : ℝ) - 1) := by rw [hz]; push_cast [show 1 ≤ p by omega]; rfl
  have hxy : x < y := by omega
  have hyx : (y : ℝ) - x = (p : ℝ) - 1 := by rw [hy]; push_cast [show 1 ≤ p by omega]; ring
  have hGx : N / 2 ≤ G p k x := G_half p k hp _ (by rw [← hzZ]; omega)
  have hGz : G p k z = N := by
    have h := G_symm p k hp z
    rw [← hzZ, sub_self, G_neg p k (by norm_num : (0 : ℤ) - 1 < 0), add_zero] at h
    exact h
  have ha := alpha_upper k hk
  by_cases hyz : y < z
  · have hGxy : G p k x ≤ G p k y := G_mono p k (by exact_mod_cast hxy.le)
    have hGy : 0 < G p k y := lt_of_lt_of_le (by positivity : 0 < N / 2) (hGx.trans hGxy)
    have hfx : Real.log (N / 2) ≤ Real.log (G p k x) := Real.log_le_log (by positivity) hGx
    have hfy : Real.log (N / 2) ≤ Real.log (G p k y) := Real.log_le_log (by positivity) (hGx.trans hGxy)
    have hsl := slope (fun n => Real.log (G p k n)) (logG_concave p k hp) x y z hxy hyz
    rw [hGz, hyx] at hsl
    have hzy : (0 : ℝ) ≤ z - (y : ℝ) := sub_nonneg.mpr (by exact_mod_cast hyz.le)
    have hz2 : 2 ≤ z := le_trans (by norm_num : 2 ≤ 2 * 1) (Nat.mul_le_mul hk (by omega))
    have hzx : (z : ℝ) - x ≤ 3 / 4 * k * ((p : ℝ) - 1) := by
      have h1 : 4 * z ≤ 3 * z + 4 * x := by omega
      have h2 : (4 : ℝ) * z ≤ 3 * z + 4 * x := by exact_mod_cast h1
      rw [hzR] at h2 ⊢
      linarith
    have h1 : ((p : ℝ) - 1) * (Real.log N - Real.log (N / 2)) ≤
        3 / 4 * k * ((p : ℝ) - 1) * (Real.log (G p k y) - Real.log (N / 2)) := by
      have hs : (Real.log N - Real.log (G p k y)) * ((p : ℝ) - 1) ≤
          (Real.log (G p k y) - Real.log (N / 2)) * (z - (y : ℝ)) :=
        hsl.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hfx _) hzy)
      apply le_trans _ (mul_le_mul_of_nonneg_right hzx (sub_nonneg.mpr hfy))
      rw [show (z : ℝ) - x = (z - (y : ℝ)) + ((p : ℝ) - 1) by linarith]
      linarith only [hs]
    have h2 : Real.log 2 ≤ 3 / 4 * k * (Real.log (G p k y) - Real.log (N / 2)) := by
      apply le_of_mul_le_mul_left _ hp0
      rw [Real.log_div hN0.ne' (by norm_num)] at h1 ⊢
      linarith only [h1]
    have h3 := Real.log_le_sub_one_of_pos (div_pos hGy (by positivity : 0 < N / 2))
    rw [Real.log_div hGy.ne' (by positivity)] at h3
    have h4 : 1 + (4 / 5) / (k : ℝ) ≤ G p k y / (N / 2) := by
      rw [← le_sub_iff_add_le', div_le_iff₀ hk0]
      linarith only [h2, Real.log_two_gt_d9, mul_le_mul_of_nonneg_left h3 hk0.le]
    rw [le_div_iff₀ (by positivity : 0 < N / 2)] at h4
    apply le_trans (mul_le_mul_of_nonneg_right ha hN0.le)
    convert h4 using 1
    ring
  · have ha1 : √(Real.log k / k) ≤ 1 := by
      have : (2 / 5) / (k : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hk0]; linarith
      linarith
    apply le_trans (mul_le_of_le_one_left hN0.le ha1)
    rw [← hGz]
    exact G_mono p k (by omega)

private lemma grid_card (p k t : ℕ) (hp : 2 ≤ p) :
    (((range (p ^ k)).filter fun u => (sigma p u : ℝ) / (p - 1) ≤ (t : ℝ) / (p - 1)).card : ℝ) =
      G p k t := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hfil : (range (p ^ k)).filter (fun u => (sigma p u : ℝ) / (p - 1) ≤ (t : ℝ) / (p - 1)) =
      (range (p ^ k)).filter (fun u => ((sig p u : ℕ) : ℤ) ≤ ((t : ℕ) : ℤ)) := by
    apply filter_congr
    intro u _
    rw [div_le_div_iff_of_pos_right (by linarith)]
    unfold sigma
    constructor <;> intro h <;> exact_mod_cast h
  rw [G, S_indicator, hfil]

set_option maxHeartbeats 4000000 in
theorem digit_estimate : ∃ k₀ : ℕ, ∀ p : ℕ, 2 ≤ p → ∀ k : ℕ, k₀ ≤ k →
    ∃ θ : ℝ, (∃ m : ℕ, θ = m / (p - 1 : ℝ)) ∧ θ ≤ k / 2 + 1 ∧
      √(Real.log k / k) * (p : ℝ) ^ k ≤
        (((Finset.range (p ^ k)).filter fun u => (sigma p u : ℝ) / (p - 1) ≤ θ).card : ℝ) ∧
      (∑ u ∈ Finset.range (p ^ k), max 0 (θ + Real.log k + 2 - (sigma p u : ℝ) / (p - 1))) /
        (p : ℝ) ^ k ≤ 17 := by
  classical
  obtain ⟨k₀, hk₀⟩ := asymK
  refine ⟨k₀, fun p hp2 k hk => ?_⟩
  obtain ⟨hl64, hq100, hqk, hk4, hqlog, hq4⟩ := hk₀ k hk
  set lk := Real.log k with hlk
  set q := √(lk / k) with hq
  have hq8 : q ≤ 1 / 8 := by linarith
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hp1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1R : (1 : ℝ) ≤ k := by linarith
  have hl0 : 0 < lk := by linarith
  set N : ℝ := (p : ℝ) ^ k with hNdef
  have hN : 0 < N := by positivity
  have hc : 2 * cc p = (p : ℝ) - 1 := by unfold cc; ring
  set μ : ℝ := k * cc p with hμ
  set sk : ℝ := √(k * lk) with hskdef
  have hsk2 : sk ^ 2 = k * lk := Real.sq_sqrt (by positivity)
  have hsk0 : 0 < sk := Real.sqrt_pos.2 (by positivity)
  have hsk1 : 2 ≤ sk := by
    have hl : (4 : ℝ) ≤ k * lk := by nlinarith only [hl64, hk4]
    nlinarith only [hsk2, hsk0, hl]
  have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hqsk : lk / sk = q := by
    have h1 : (lk / sk) ^ 2 = q ^ 2 := by
      rw [div_pow, hsk2, hq, Real.sq_sqrt (by positivity)]; field_simp
    exact (pow_left_inj₀ (by positivity) hq0.le (by norm_num : 2 ≠ 0)).1 h1
  have hq2 : q ^ 2 = lk / k := Real.sq_sqrt (by positivity)
  have hkq : (k : ℝ) * q ^ 2 = lk := by rw [hq2]; field_simp
  have hqs : q * sk = lk := by rw [← hqsk]; field_simp
  set Q := q * N with hQ

  set t₂ : ℕ := (k * (p - 1) + 1) / 2 with ht₂def
  have hpm1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have ht₂a : (k : ℤ) * ((p : ℤ) - 1) ≤ 2 * (t₂ : ℤ) + 1 := by
    have h1 : k * (p - 1) ≤ 2 * t₂ + 1 := by omega
    have h2 : ((k * (p - 1) : ℕ) : ℤ) ≤ ((2 * t₂ + 1 : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast [show 1 ≤ p by omega] at h2
    linarith
  have ht₂b : (t₂ : ℝ) ≤ μ + 1 / 2 := by
    have h1 : 2 * t₂ ≤ k * (p - 1) + 1 := by omega
    have h2 : ((2 * t₂ : ℕ) : ℝ) ≤ ((k * (p - 1) + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    rw [hpm1] at h2
    have e : (k : ℝ) * ((p : ℝ) - 1) = 2 * (k * cc p) := by rw [← hc]; ring
    rw [hμ]; linarith
  have hGt₂ : N / 2 ≤ G p k t₂ := G_half p k hp2 t₂ ht₂a

  have hQN : Q ≤ N / 2 := by rw [hQ]; nlinarith only [hq8, hN]
  have hex : ∃ t : ℕ, Q ≤ G p k t := ⟨t₂, by linarith⟩
  set t₀ := Nat.find hex with ht₀def
  have ht₀ : Q ≤ G p k t₀ := Nat.find_spec hex
  have ht₀min : ∀ t < t₀, G p k t < Q := fun t ht => not_le.1 (Nat.find_min hex ht)
  have ht₀t₂ : t₀ ≤ t₂ := Nat.find_min' hex (by linarith)

  have hexp2 : Real.exp (-(2 * lk)) = 1 / (k : ℝ) ^ 2 := by
    rw [Real.exp_neg, show 2 * lk = ((2 : ℕ) : ℝ) * lk by norm_num, Real.exp_nat_mul,
      hlk, Real.exp_log hk0]; ring
  have hhoeff : ∀ t : ℤ, (t : ℝ) ≤ μ - ((p : ℝ) - 1) * sk → G p k t < Q := by
    intro t ht
    have h1 := G_markov p hp2 k (4 * q) sk (by positivity) t (by rw [hμ] at ht; exact ht)
    have h2 := mgf_le p hp2 k (4 * q)
    have h3 : Real.exp (-(4 * q * sk)) * ((p : ℝ) ^ k * Real.exp (k * (4 * q) ^ 2 / 8)) =
        N * Real.exp (-(2 * lk)) := by
      have e : -(4 * q * sk) + k * (4 * q) ^ 2 / 8 = -(2 * lk) := by
        linear_combination (-4) * hqs + 2 * hkq
      rw [← e, Real.exp_add, hNdef]; ring
    calc G p k t ≤ Real.exp (-(4 * q * sk)) * mgf p k (4 * q) := h1
      _ ≤ Real.exp (-(4 * q * sk)) * ((p : ℝ) ^ k * Real.exp (k * (4 * q) ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = N * (1 / (k : ℝ) ^ 2) := by rw [h3, hexp2]
      _ < N * q := mul_lt_mul_of_pos_left hqk hN
      _ = Q := by rw [hQ]; ring
  have ht₀low : μ - ((p : ℝ) - 1) * sk < t₀ := by
    by_contra hcon
    have := hhoeff t₀ (by push_cast; linarith)
    linarith

  set t₁' : ℤ := ⌊μ - 2 * ((p : ℝ) - 1) * sk⌋ with ht₁'def
  have ht₁up : (t₁' : ℝ) ≤ μ - 2 * ((p : ℝ) - 1) * sk := Int.floor_le _
  have ht₁lo : μ - 2 * ((p : ℝ) - 1) * sk < (t₁' : ℝ) + 1 := Int.lt_floor_add_one _
  have hGt₁ : N * Real.exp (-(4376 * lk)) ≤ G p k t₁' := by
    have ht : (100 * q) ^ 2 ≤ 1 := by nlinarith only [hq100, hq0]
    have hlo := mgf_ge p hp2 k (100 * q) ht
    have hup := mgf_le p hp2 k (2 * (100 * q))
    rw [← hNdef] at hlo hup
    have e1 : (k : ℝ) * (100 * q) ^ 2 / 32 = 625 / 2 * lk := by linear_combination (625 / 2) * hkq
    have e2 : 100 * q * (2 * sk) = 200 * lk := by linear_combination 200 * hqs
    have e3 : (k : ℝ) * (2 * (100 * q)) ^ 2 / 8 = 5000 * lk := by linear_combination 5000 * hkq
    rw [e1] at hlo
    rw [e3] at hup
    have hAB : 2 * Real.exp (200 * lk) ≤ Real.exp (625 / 2 * lk) := by
      have h1 : Real.exp (625 / 2 * lk) = Real.exp (200 * lk) * Real.exp (225 / 2 * lk) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : 2 ≤ Real.exp (225 / 2 * lk) := by linarith [Real.add_one_le_exp (225 / 2 * lk)]
      rw [h1]
      have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (200 * lk)).le
      linarith
    have hNAB := mul_le_mul_of_nonneg_left hAB hN.le
    have hBpos : 0 < N * Real.exp (200 * lk) := by positivity
    have hcs := G_cs p hp2 k (100 * q) (2 * sk) (by positivity) t₁' (by rw [← hμ]; linarith)
      (by rw [e2, ← hNdef]; linarith)
    rw [e2, ← hNdef] at hcs
    have hM : N * Real.exp (625 / 2 * lk) / 2 ≤ mgf p k (100 * q) - N * Real.exp (200 * lk) := by
      linarith
    have h4 : (N * Real.exp (625 / 2 * lk) / 2) ^ 2 ≤ G p k t₁' * (N * Real.exp (5000 * lk)) := by
      calc (N * Real.exp (625 / 2 * lk) / 2) ^ 2
          ≤ (mgf p k (100 * q) - N * Real.exp (200 * lk)) ^ 2 := pow_le_pow_left₀ (by positivity) hM 2
        _ ≤ G p k t₁' * mgf p k (2 * (100 * q)) := hcs
        _ ≤ G p k t₁' * (N * Real.exp (5000 * lk)) := mul_le_mul_of_nonneg_left hup (G_nonneg _ _ _)
    have h5 : (N * Real.exp (625 / 2 * lk) / 2) ^ 2 =
        N * Real.exp (-(4376 * lk)) * (N * Real.exp (5000 * lk)) * (Real.exp lk / 4) := by
      have h6 : Real.exp (625 / 2 * lk) ^ 2 = Real.exp (-(4376 * lk)) * Real.exp (5000 * lk) * Real.exp lk := by
        rw [← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add]; congr 1; ring
      calc (N * Real.exp (625 / 2 * lk) / 2) ^ 2 = N ^ 2 * Real.exp (625 / 2 * lk) ^ 2 / 4 := by ring
        _ = _ := by rw [h6]; ring
    have hk4' : (1 : ℝ) ≤ Real.exp lk / 4 := by rw [hlk, Real.exp_log hk0]; linarith
    have h7 : 0 ≤ N * Real.exp (-(4376 * lk)) * (N * Real.exp (5000 * lk)) := by positivity
    have h8 := mul_le_mul_of_nonneg_left hk4' h7
    have hND : 0 < N * Real.exp (5000 * lk) := by positivity
    have h9 : N * Real.exp (-(4376 * lk)) * (N * Real.exp (5000 * lk)) ≤
        G p k t₁' * (N * Real.exp (5000 * lk)) := by linarith
    exact le_of_mul_le_mul_right h9 hND
  have ht₁pos : 0 ≤ t₁' := by
    by_contra hcon
    have := G_neg p k (not_le.1 hcon)
    have hpos : 0 < N * Real.exp (-(4376 * lk)) := by positivity
    linarith
  set t₁ : ℕ := t₁'.toNat with ht₁def
  have ht₁eq : (t₁ : ℤ) = t₁' := Int.toNat_of_nonneg ht₁pos
  have ht₁R : (t₁ : ℝ) = t₁' := by exact_mod_cast ht₁eq

  set f : ℕ → ℝ := fun n => Real.log (G p k n) with hfdef
  have hGpos : ∀ n : ℕ, 0 < G p k n := fun n => lt_of_lt_of_le one_pos (G_pos p k hp2 (by positivity))
  have hfconc : ∀ n, 1 ≤ n → f (n - 1) + f (n + 1) ≤ 2 * f n := logG_concave p k hp2

  have hpsk : 2 ≤ ((p : ℝ) - 1) * sk := by nlinarith only [hp1, hsk1]
  have hμpos : 2 * ((p : ℝ) - 1) * sk ≤ μ := by
    have : (0 : ℝ) ≤ t₁' := by exact_mod_cast ht₁pos
    linarith
  have ht₀1 : 1 ≤ t₀ := by
    have : (1 : ℝ) ≤ t₀ := by linarith
    exact_mod_cast this
  have ht₀m1 : ((t₀ - 1 : ℕ) : ℝ) = (t₀ : ℝ) - 1 := by rw [Nat.cast_sub ht₀1]; simp
  have hdistL : ((p : ℝ) - 1) * sk / 2 ≤ ((t₀ - 1 : ℕ) : ℝ) - t₁ := by
    rw [ht₀m1, ht₁R]; linarith
  have hxy : t₁ < t₀ - 1 := by
    have : (t₁ : ℝ) < ((t₀ - 1 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  set W : ℝ := t₀ + ((p : ℝ) - 1) * (lk + 2) with hWdef
  set Tw : ℕ := ⌊W⌋₊ with hTwdef
  have hW0 : 0 ≤ W := by positivity
  have hTw1 : t₀ ≤ Tw := by
    apply Nat.le_floor; rw [hWdef]
    have : 0 ≤ ((p : ℝ) - 1) * (lk + 2) := by positivity
    linarith
  have hTw2 : (Tw : ℝ) ≤ W := Nat.floor_le hW0
  have hTw3 : W < (Tw : ℝ) + 1 := Nat.lt_floor_add_one W

  have hL := slope f hfconc t₁ (t₀ - 1) Tw hxy (by omega)
  have hf1 : f (t₀ - 1) < Real.log Q :=
    Real.log_lt_log (hGpos _) (ht₀min (t₀ - 1) (by omega))
  have hf2 : Real.log N - 4376 * lk ≤ f t₁ := by
    have h1 : N * Real.exp (-(4376 * lk)) ≤ G p k t₁ := by
      rw [show ((t₁ : ℕ) : ℤ) = t₁' from ht₁eq]; exact hGt₁
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_mul hN.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    simp only [hfdef]; linarith
  have hlogQ : Real.log Q = Real.log q + Real.log N := by rw [hQ, Real.log_mul hq0.ne' hN.ne']
  have hlogq : Real.log q ≤ 0 := Real.log_nonpos hq0.le (by linarith)
  have hdiffL : f (t₀ - 1) - f t₁ ≤ 4376 * lk := by linarith
  have hTwd : ((Tw : ℝ) - ((t₀ - 1 : ℕ) : ℝ)) ≤ ((p : ℝ) - 1) * (lk + 3) := by
    rw [ht₀m1]
    have : ((p : ℝ) - 1) * (lk + 2) + 1 ≤ ((p : ℝ) - 1) * (lk + 3) := by linarith only [hp1]
    linarith
  have hTwd0 : 0 ≤ ((Tw : ℝ) - ((t₀ - 1 : ℕ) : ℝ)) := by
    have : ((t₀ - 1 : ℕ) : ℝ) ≤ Tw := by exact_mod_cast (show t₀ - 1 ≤ Tw by omega)
    linarith
  have hfTw : f Tw ≤ Real.log (2 * Q) := by
    have h1 : f Tw - f (t₀ - 1) ≤ (4376 * lk) * (((p : ℝ) - 1) * (lk + 3)) / (((p : ℝ) - 1) * sk / 2) :=
      chord_bound _ _ _ _ _ _ _ hTwd0 hL (by positivity) hdistL hdiffL hTwd (by positivity)
    have h5 : (4376 * lk) * (((p : ℝ) - 1) * (lk + 3)) / (((p : ℝ) - 1) * sk / 2) =
        8752 * (lk / sk) * (lk + 3) := by
      field_simp; ring
    rw [h5, hqsk] at h1
    have h6 : 8752 * q * (lk + 3) ≤ Real.log 2 := by linarith
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hGTw : G p k Tw ≤ 2 * Q := by
    have := Real.exp_le_exp.2 hfTw
    rwa [Real.exp_log (hGpos _), Real.exp_log (by positivity)] at this

  have hTwt₂ : Tw < t₂ := by
    by_contra hcon
    have h1 : G p k t₂ ≤ G p k Tw := G_mono p k (by exact_mod_cast (not_lt.1 hcon))
    have : 2 * Q < N / 2 := by rw [hQ]; nlinarith only [hq8, hN]
    linarith
  have hdistR : (t₂ : ℝ) - Tw ≤ 2 * ((p : ℝ) - 1) * sk := by
    have : (t₀ : ℝ) ≤ Tw := by exact_mod_cast hTw1
    linarith
  have hdistR0 : 0 < (t₂ : ℝ) - Tw := by
    have : (Tw : ℝ) < t₂ := by exact_mod_cast hTwt₂
    linarith
  have hdiffR : 1 / 4 * lk ≤ f t₂ - f Tw := by
    have h1 : Real.log (N / 2) ≤ f t₂ := Real.log_le_log (by positivity) hGt₂
    have h2 : Real.log (N / 2) - Real.log (2 * Q) = Real.log (1 / (4 * q)) := by
      rw [← Real.log_div (by positivity) (by positivity), hQ]; congr 1; field_simp; ring
    linarith
  set sR := (f t₂ - f Tw) / ((t₂ : ℝ) - Tw) with hsRdef
  have hsR : q / (8 * ((p : ℝ) - 1)) ≤ sR := by
    rw [hsRdef, le_div_iff₀ hdistR0]
    have h1 : q / (8 * ((p : ℝ) - 1)) * ((t₂ : ℝ) - Tw) ≤ q / (8 * ((p : ℝ) - 1)) * (2 * ((p : ℝ) - 1) * sk) :=
      mul_le_mul_of_nonneg_left hdistR (by positivity)
    have h2 : q / (8 * ((p : ℝ) - 1)) * (2 * ((p : ℝ) - 1) * sk) = 1 / 4 * (q * sk) := by field_simp; ring
    linarith [hqs]
  have hsR0 : 0 < sR := lt_of_lt_of_le (by positivity) hsR
  have hft : ∀ t : ℕ, t ≤ Tw → f t ≤ f Tw - ((Tw : ℝ) - t) * sR := by
    intro t ht
    rcases lt_or_eq_of_le ht with ht' | ht'
    · have h := slope f hfconc t Tw t₂ ht' hTwt₂
      rw [hsRdef]
      have : (f t₂ - f Tw) / ((t₂ : ℝ) - Tw) * ((Tw : ℝ) - t) ≤ f Tw - f t := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hdistR0]; linarith
      linarith
    · rw [ht']; simp
  have hGt : ∀ t : ℕ, t ≤ Tw → G p k t ≤ 2 * Q * Real.exp (-(((Tw : ℝ) - t) * sR)) := by
    intro t ht
    have h1 := hft t ht
    have h2 : G p k t = Real.exp (f t) := (Real.exp_log (hGpos t)).symm
    rw [h2]
    calc Real.exp (f t) ≤ Real.exp (f Tw - ((Tw : ℝ) - t) * sR) := Real.exp_le_exp.2 h1
      _ = G p k Tw * Real.exp (-(((Tw : ℝ) - t) * sR)) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (hGpos _)]
      _ ≤ 2 * Q * Real.exp (-(((Tw : ℝ) - t) * sR)) :=
          mul_le_mul_of_nonneg_right hGTw (Real.exp_pos _).le
  have hsumG : ∑ t ∈ range (Tw + 1), G p k t ≤ 2 * Q * (1 + 1 / sR) := by
    have h1 : ∑ t ∈ range (Tw + 1), G p k t ≤ ∑ t ∈ range (Tw + 1), 2 * Q * Real.exp (-(((Tw : ℝ) - t) * sR)) :=
      sum_le_sum (fun t ht => hGt t (by have := mem_range.1 ht; omega))
    have h2 : ∑ t ∈ range (Tw + 1), 2 * Q * Real.exp (-(((Tw : ℝ) - t) * sR)) =
        2 * Q * ∑ j ∈ range (Tw + 1), Real.exp (-sR) ^ j := by
      rw [mul_sum, ← sum_range_reflect]
      apply sum_congr rfl; intro j hj
      have hj' := mem_range.1 hj
      congr 1
      rw [← Real.exp_nat_mul]; congr 1
      push_cast [show j ≤ Tw by omega]; ring
    have h34 := geom_exp_le sR hsR0 (Tw + 1)
    have hQ0 : 0 ≤ 2 * Q := by positivity
    calc ∑ t ∈ range (Tw + 1), G p k t ≤ 2 * Q * ∑ j ∈ range (Tw + 1), Real.exp (-sR) ^ j := by rw [← h2]; exact h1
      _ ≤ 2 * Q * (1 + 1 / sR) := mul_le_mul_of_nonneg_left h34 hQ0

  refine ⟨(t₀ : ℝ) / ((p : ℝ) - 1), ⟨t₀, rfl⟩, ?_, ?_, ?_⟩
  · have : (t₀ : ℝ) ≤ μ + 1 / 2 := le_trans (by exact_mod_cast ht₀t₂) ht₂b
    rw [div_le_iff₀ (by linarith)]
    have e : ((k : ℝ) / 2 + 1) * ((p : ℝ) - 1) = k * cc p + ((p : ℝ) - 1) := by rw [← hc]; ring
    rw [e, ← hμ]; linarith
  · rw [grid_card p k t₀ hp2]
    exact ht₀
  ·
    have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hmax : ∀ u ∈ range (p ^ k), max 0 ((t₀ : ℝ) / ((p : ℝ) - 1) + Real.log k + 2 - (sigma p u : ℝ) / (p - 1)) ≤
        (∑ t ∈ range (Tw + 1), if ((sig p u : ℕ) : ℤ) ≤ (t : ℤ) then (1 : ℝ) else 0) / ((p : ℝ) - 1) := by
      intro u _
      have e : (t₀ : ℝ) / ((p : ℝ) - 1) + Real.log k + 2 - (sigma p u : ℝ) / (p - 1) = (W - sig p u) / ((p : ℝ) - 1) := by
        rw [hWdef]; unfold sigma sig; field_simp; ring
      rw [e]
      rw [le_div_iff₀ hpm, max_mul_of_nonneg _ _ hpm.le, zero_mul, div_mul_cancel₀ _ hpm.ne']
      have hcount : (∑ t ∈ range (Tw + 1), if ((sig p u : ℕ) : ℤ) ≤ (t : ℤ) then (1 : ℝ) else 0) =
          ((Tw + 1 - sig p u : ℕ) : ℝ) := by
        rw [sum_boole]
        have : (range (Tw + 1)).filter (fun t : ℕ => ((sig p u : ℕ) : ℤ) ≤ ((t : ℕ) : ℤ)) =
            Ico (sig p u) (Tw + 1) := by
          ext t; simp only [mem_filter, mem_range, mem_Ico, Nat.cast_le]; omega
        rw [this, Nat.card_Ico]
      rw [hcount]
      apply max_le (by positivity)
      by_cases hs : sig p u ≤ Tw
      · rw [Nat.cast_sub (by omega)]; push_cast; linarith
      · have : (Tw : ℝ) + 1 ≤ sig p u := by exact_mod_cast (show Tw + 1 ≤ sig p u by omega)
        have : W - sig p u ≤ 0 := by linarith
        linarith [Nat.cast_nonneg (α := ℝ) (Tw + 1 - sig p u)]
    have hswap : ∑ u ∈ range (p ^ k), (∑ t ∈ range (Tw + 1), if ((sig p u : ℕ) : ℤ) ≤ (t : ℤ) then (1 : ℝ) else 0) =
        ∑ t ∈ range (Tw + 1), G p k t := by
      rw [sum_comm]; rfl
    calc (∑ u ∈ range (p ^ k), max 0 ((t₀ : ℝ) / ((p : ℝ) - 1) + Real.log k + 2 - (sigma p u : ℝ) / (p - 1))) / N
        ≤ (∑ u ∈ range (p ^ k), (∑ t ∈ range (Tw + 1),
            if ((sig p u : ℕ) : ℤ) ≤ (t : ℤ) then (1 : ℝ) else 0) / ((p : ℝ) - 1)) / N :=
          div_le_div_of_nonneg_right (sum_le_sum hmax) hN.le
      _ = (∑ t ∈ range (Tw + 1), G p k t) / ((p : ℝ) - 1) / N := by rw [← sum_div, hswap]
      _ ≤ 2 * Q * (1 + 1 / sR) / ((p : ℝ) - 1) / N := by
          apply div_le_div_of_nonneg_right _ hN.le
          exact div_le_div_of_nonneg_right hsumG hpm.le
      _ = 2 * q * (1 + 1 / sR) / ((p : ℝ) - 1) := by rw [hQ]; field_simp
      _ ≤ 17 := final_arith q ((p : ℝ) - 1) sR hq0 hq8 hp1 hsR hsR0

theorem quantile : ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, 2 ≤ p → ∀ k : ℕ,
    ∃ θ : ℝ, (∃ m : ℕ, θ = m / (p - 1 : ℝ)) ∧ θ ≤ k / 2 + 1 ∧
      √(Real.log k / k) * (p : ℝ) ^ k ≤
        (((Finset.range (p ^ k)).filter fun u => (sigma p u : ℝ) / (p - 1) ≤ θ).card : ℝ) ∧
      (∑ u ∈ Finset.range (p ^ k), max 0 (θ + Real.log k + 2 - (sigma p u : ℝ) / (p - 1))) /
        (p : ℝ) ^ k ≤ C := by
  obtain ⟨k₀, h⟩ := digit_estimate
  set C : ℝ := max 17 (2 * k₀ + 3) with hC
  have h17 : 17 ≤ C := le_max_left _ _
  refine ⟨C, by linarith, fun p hp k => ?_⟩
  rcases le_or_gt k₀ k with hk | hk
  · obtain ⟨θ, hθ, hθk, hc, hs⟩ := h p hp k hk
    exact ⟨θ, hθ, hθk, hc, hs.trans h17⟩
  set m := k * (p - 1) / 2 + (p - 1) with hm
  set θ := (m : ℝ) / ((p : ℝ) - 1) with hθ
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p - (1 : ℝ) := by linarith
  have hθk : θ ≤ k / 2 + 1 := by
    rw [hθ, div_le_iff₀ hp0]
    have h1 : 2 * m ≤ k * (p - 1) + 2 * (p - 1) := by omega
    have h2 : (2 : ℝ) * m ≤ (k : ℝ) * ((p - 1 : ℕ) : ℝ) + 2 * ((p - 1 : ℕ) : ℝ) :=
      by exact_mod_cast h1
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h2
    linarith
  refine ⟨θ, ⟨m, rfl⟩, hθk, ?_, ?_⟩
  · rw [hθ, grid_card p k m hp]
    rcases le_or_gt 2 k with h2 | h2
    · exact grid_count p k hp h2
    · interval_cases k <;> simp <;> exact G_nonneg _ _ _
  · have hlk : Real.log k ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · simp [h0]
      · linarith [Real.log_le_sub_one_of_pos (by exact_mod_cast h0 : (0 : ℝ) < k)]
    have hkR : (k : ℝ) < k₀ := by exact_mod_cast hk
    have hCk : 2 * (k₀ : ℝ) + 3 ≤ C := le_max_right _ _
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ ∑ _u ∈ range (p ^ k), C := by
            apply sum_le_sum
            intro u _
            exact max_le (by linarith) (by
              have : 0 ≤ (sigma p u : ℝ) / (p - 1) := by positivity
              linarith)
      _ = _ := by simp [mul_comm]

end DigitSum
end SpherePack
