module

public import SpherePack.SPXBAux15
public import SpherePack.SPAuxUnsplit

@[expose] public section

open Module Real
noncomputable section
namespace SpherePack
namespace SPX

variable (p k : ℕ) [Fact p.Prime]

open Classical in

def fibLatQB (u v : ℕ) (fp : FibPar) : Submodule ℤ (FibE p k u v) :=
  if h : SPXBAux.Good p k u v fp.s then (SPXBAux.bdOf h).Γ else fibR p k u v

open Classical in

def fibScaleB (u v : ℕ) (fp : FibPar) : FibX p k u v → ℝ :=
  if h : SPXBAux.Good p k u v fp.s then SPXBAux.sc p k u v ((SPXBAux.bdOf h).μB fp.z) fp.z
  else fun _ => 1

lemma fibLatQB_sandwich (u v : ℕ) (fp : FibPar) :
    (∀ x ∈ fibR p k u v, ((p : ℝ) ^ k) • x ∈ fibLatQB p k u v fp) ∧
    (∀ x ∈ fibLatQB p k u v fp, ((p : ℝ) ^ k) • x ∈ fibR p k u v) := by
  unfold fibLatQB
  split_ifs with h
  · exact ⟨(SPXBAux.bdOf h).sandwich1, (SPXBAux.bdOf h).sandwich2⟩
  · exact ⟨SPXBAux.fibR_smul_pk p k u v, SPXBAux.fibR_smul_pk p k u v⟩

lemma fibLatQB_transl (u v : ℕ) (fp : FibPar) (a : Fin k → ZMod p) (x : FibE p k u v)
    (hx : x ∈ fibLatQB p k u v fp) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (fibTransl p k u v a) x ∈ fibLatQB p k u v fp := by
  unfold fibLatQB at hx ⊢
  split_ifs at hx ⊢ with h
  · exact (SPXBAux.bdOf h).transl_mem a x hx
  · exact SPXBAux.fibR_transl p k u v a x hx

lemma fibScaleB_pos (u v : ℕ) (fp : FibPar) (y : FibX p k u v) : 0 < fibScaleB p k u v fp y := by
  unfold fibScaleB
  split_ifs with h
  · rcases y with _ | _
    · exact Real.exp_pos _
    · exact Real.rpow_pos_of_pos SPAux.p_pos' _
  · exact one_pos

lemma fibScaleB_inl (u v : ℕ) (fp : FibPar) (ℓ : Line p k) (κ : Fin u) (t t' : ZMod p) :
    fibScaleB p k u v fp (Sum.inl (ℓ, κ, t)) = fibScaleB p k u v fp (Sum.inl (ℓ, κ, t')) := by
  unfold fibScaleB
  split_ifs <;> rfl

set_option maxHeartbeats 1000000 in
theorem ideal_bound : ∃ p₀ k₀ : ℕ, ∀ (p k : ℕ) [Fact p.Prime], p₀ ≤ p →
    k₀ ≤ k → (k : ℝ) ≤ (p : ℝ) ^ ((2 : ℝ) / 3) →
    ∀ (u v : ℕ) (fp : FibPar) (β : ℝ), 1 ≤ u → fp.L ≤ Real.log p → Real.log p ≤ 2 * fp.L →
    2 ≤ fp.l → 2 ≤ fp.s ∧ (fp.s : ℝ) ≤ Real.log k ∧ fp.s ∣ k ∧ k ∣ v ∧
      fp.z = 2 * fp.s - fp.δ ∧ 0 ≤ fp.δ ∧ fp.δ ≤ 1 / 4 ∧ β ≤ 1 / 4 ∧
      (v : ℝ) ≤ β * u * (p : ℝ) ^ (k - fp.s) * √(Real.log k / k) ∧ (k : ℝ) ≤ β * u →
    (Hsec p k u v (scaled p k u v (fibLatQB p k u v fp) (fibScaleB p k u v fp)) Finset.univ true = 0) ∧
    ∀ 𝓛 e, rhs9 p k u v fp β 412 𝓛 e ≤
      Hsec p k u v (scaled p k u v (fibLatQB p k u v fp) (fibScaleB p k u v fp)) 𝓛 e := by
  obtain ⟨pU, hUB⟩ := SPAux.unsplit_bound2
  refine ⟨max pU 16, max SPXBAux.kD 16, ?_⟩
  intro p k _ hp hk hkp u v fp β hu hLp hpL hl2 hcond
  obtain ⟨hs2, hslog, hsk, hkv, hz, hδ0, hδ1, hββ, hv, hkβ⟩ := hcond
  have hpU : pU ≤ p := (le_max_left _ _).trans hp
  have hp16 : 16 ≤ p := (le_max_right _ _).trans hp
  have hk16 : 16 ≤ k := (le_max_right _ _).trans hk
  have hp16R : (16 : ℝ) ≤ p := by exact_mod_cast hp16
  have hk1 : 1 ≤ k := by omega
  have hDOK : SPXBAux.DOK k fp.s := ⟨(le_max_left _ _).trans hk, hs2, hslog, hsk⟩
  have hm := SPXBAux.datOf_m p hDOK
  have hmpos := SPXBAux.DOK_m p hDOK
  have hmR : (0 : ℝ) < (SPXBAux.datOf p hDOK).m := by exact_mod_cast hmpos
  have hskk := SPXBAux.DOK_sk hDOK
  set X : ℝ := (p : ℝ) ^ (k - fp.s) * √(Real.log k / k) with hX
  have hkR : (1 : ℝ) < k := by exact_mod_cast SPXBAux.DOK_k hDOK
  have hlogk : 0 < Real.log k := Real.log_pos hkR
  have hXpos : 0 < X := mul_pos (pow_pos SPAux.p_pos' _) (Real.sqrt_pos.2 (div_pos hlogk (by linarith)))
  have hu0 : (0 : ℝ) < u := by exact_mod_cast hu
  have hβu : 0 ≤ β * u := (Nat.cast_nonneg k).trans hkβ
  have hv' : (v : ℝ) ≤ β * u * X := by rw [hX, ← mul_assoc]; exact hv
  have hN1 : (v : ℝ) / (SPXBAux.datOf p hDOK).m ≤ 2 * β * u := by
    have h1 : X ≤ 2 * (SPXBAux.datOf p hDOK).m := by rw [hX]; linarith only [hm]
    rw [div_le_iff₀ hmR]
    linarith only [hv', mul_le_mul_of_nonneg_left h1 hβu]
  have hN2 : (k : ℝ) * SPXBAux.ngr v k (SPXBAux.datOf p hDOK).m ≤ β * u * 3 := by
    linarith only [SPXBAux.ngr_le v k _ (by omega) hkv hmpos, hN1, hkβ]
  have hgood : k * SPXBAux.ngr v k (SPXBAux.datOf p hDOK).m ≤ u := by
    have : ((k * SPXBAux.ngr v k (SPXBAux.datOf p hDOK).m : ℕ) : ℝ) ≤ u := by
      push_cast
      linarith only [hN2, mul_le_mul_of_nonneg_right hββ hu0.le, hu0]
    exact_mod_cast this
  have hGood : SPXBAux.Good p k u v fp.s := ⟨hDOK, hgood, hkv⟩
  set B := SPXBAux.bdOf hGood with hB
  have hLat : fibLatQB p k u v fp = B.Γ := by unfold fibLatQB; rw [dite_eq_left hGood]
  have hSc : fibScaleB p k u v fp = SPXBAux.sc p k u v (B.μB fp.z) fp.z := by
    unfold fibScaleB; rw [dite_eq_left hGood]
  rw [hLat, hSc]
  refine ⟨B.Hsec_B_univ hu hk1 fp.z, fun 𝓛 e => ?_⟩

  have hlog16 : 2 < Real.log p := by
    have h1 : Real.log 16 ≤ Real.log p := Real.log_le_log (by norm_num) hp16R
    have h2 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have h3 := Real.log_two_gt_d9
    linarith
  have hL1 : 1 ≤ fp.L := by linarith
  have hs2R : (2 : ℝ) ≤ fp.s := by exact_mod_cast hs2
  have hz0 : 0 ≤ fp.z := by rw [hz]; linarith
  have hA'0 : 0 ≤ (p : ℝ) ^ k - 1 := by
    have : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ (by linarith)
    linarith
  have hrel : (((B.D.J.relIndex (Digit.Bk p k)) : ℕ) : ℝ) ≤
      (p : ℝ) ^ (34 * k * ((p : ℝ) ^ k - 1)) := SPXBAux.datOf_rel p hDOK
  have hN3 : (fp.s : ℝ) * v ≤ β * u * ((p : ℝ) ^ k - 1) := by
    have hsq : √(Real.log k / k) ≤ 1 := by
      rw [Real.sqrt_le_one]
      rw [div_le_one (by linarith)]
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < k)]
    have hp1 : (1 : ℝ) ≤ p := by linarith
    have hXle : X ≤ (p : ℝ) ^ (k - 2) := by
      rw [hX]
      calc (p : ℝ) ^ (k - fp.s) * √(Real.log k / k) ≤ (p : ℝ) ^ (k - fp.s) * 1 :=
            mul_le_mul_of_nonneg_left hsq (pow_nonneg (by linarith) _)
        _ = (p : ℝ) ^ (k - fp.s) := mul_one _
        _ ≤ (p : ℝ) ^ (k - 2) := pow_le_pow_right₀ hp1 (by omega)
    have hkp' : (k : ℝ) ≤ p := by
      refine le_trans hkp ?_
      calc (p : ℝ) ^ ((2 : ℝ) / 3) ≤ (p : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
        _ = p := Real.rpow_one _
    have hsp : (fp.s : ℝ) ≤ p := le_trans (by exact_mod_cast hskk) hkp'
    have hsX : (fp.s : ℝ) * X ≤ (p : ℝ) ^ k - 1 := by
      have h1 : (fp.s : ℝ) * X ≤ p * (p : ℝ) ^ (k - 2) :=
        mul_le_mul hsp hXle hXpos.le (by linarith)
      have h2 : (p : ℝ) * (p : ℝ) ^ (k - 2) = (p : ℝ) ^ (k - 1) := by
        rw [← pow_succ']; congr 1; omega
      have h3 : (p : ℝ) ^ k = p * (p : ℝ) ^ (k - 1) := by
        rw [← pow_succ']; congr 1; omega
      have h4 : (1 : ℝ) ≤ (p : ℝ) ^ (k - 1) := one_le_pow₀ hp1
      have h5 : (1 : ℝ) * (p : ℝ) ^ (k - 1) ≤ ((p : ℝ) - 1) * (p : ℝ) ^ (k - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have hs0 : (0 : ℝ) ≤ fp.s := Nat.cast_nonneg _
    calc (fp.s : ℝ) * v ≤ fp.s * (β * u * X) := mul_le_mul_of_nonneg_left hv' hs0
      _ = β * u * (fp.s * X) := by ring
      _ ≤ β * u * ((p : ℝ) ^ k - 1) := mul_le_mul_of_nonneg_left hsX hβu
  have hNG : (B.nG : ℝ) * k ≤ β * u * 3 := by
    rw [mul_comm]
    exact hN2
  have hc1 : 4 * (B.nG * 34 * k) * ((p : ℝ) ^ k - 1) + 4 * (fp.s * v) ≤
      412 * β * u * ((p : ℝ) ^ k - 1) := by
    linarith only [mul_le_mul_of_nonneg_right hNG hA'0, hN3]
  have hc3 : (B.nG * k : ℝ) ≤ 412 * β * u := by linarith only [hNG, hβu]
  have hmain := B.main_B hu hk1 fp.z fp.δ fp.L β 412 34 (by norm_num) hrel hz hz0 hδ0 hLp hpL
    hL1 hc1 hc3 (fun S hS h0 => hUB p hpU k hk16 hkp S hS h0) 𝓛 e
  have hl1 : fp.l ≠ 1 := by omega
  simp only [rhs9, hl1, ite_false, neg_mul, ← sub_eq_add_neg]
  exact hmain

theorem lemma3B : ∃ (p₀ k₀ : ℕ) (Cerr β₀ : ℝ), 0 ≤ Cerr ∧ 0 < β₀ ∧ ∀ (p k : ℕ) [Fact p.Prime], p₀ ≤ p →
    16 ≤ k → k₀ ≤ k → (k : ℝ) ≤ (p : ℝ) ^ ((2 : ℝ) / 3) →
    ∀ (u v : ℕ) (fp : FibPar) (β : ℝ), 1 ≤ u → 1 ≤ fp.l → 0 < fp.L → fp.L ≤ Real.log p →
    Real.log p ≤ 2 * fp.L →
    2 ≤ fp.l → 2 ≤ fp.s ∧ (fp.s : ℝ) ≤ Real.log k / 10 ∧ fp.s ∣ k ∧ k ∣ v ∧
      fp.z = 2 * fp.s - fp.δ ∧ 0 < fp.δ ∧ fp.δ ≤ 1 / 16 ∧ u ≤ v ∧ 0 < β ∧ β ≤ β₀ ∧
      (v : ℝ) ≤ β * u * (p : ℝ) ^ (k - fp.s) * √(Real.log k / k) ∧ (k : ℝ) ≤ β * u →
    (Hsec p k u v (scaled p k u v (fibLatQB p k u v fp) (fibScaleB p k u v fp)) Finset.univ true = 0) ∧
    ∀ 𝓛 e, rhs9 p k u v fp β Cerr 𝓛 e ≤
      Hsec p k u v (scaled p k u v (fibLatQB p k u v fp) (fibScaleB p k u v fp)) 𝓛 e := by
  obtain ⟨p₀, k₀, h⟩ := ideal_bound
  refine ⟨p₀, k₀, 412, 1 / 4, by norm_num, by norm_num, ?_⟩
  intro p k _ hp _ hk hkp u v fp β hu _ _ hLp hpL hl hcond
  obtain ⟨hs2, hslog, hsk, hkv, hz, hδ0, hδ1, _, _, hββ, hv, hkβ⟩ := hcond
  have hs : (0 : ℝ) ≤ fp.s := Nat.cast_nonneg _
  exact h p k hp hk hkp u v fp β hu hLp hpL hl
    ⟨hs2, by linarith, hsk, hkv, hz, hδ0.le, by linarith, hββ, hv, hkβ⟩

end SPX
end SpherePack
