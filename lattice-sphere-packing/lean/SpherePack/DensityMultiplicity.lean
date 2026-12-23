module

public import SpherePack.DensityFn
public import SpherePack.PrimeEstimates
public import SpherePack.AsyX
public import SpherePack.Deformations
public import SpherePack.CommX
public import SpherePack.MachAux

@[expose] public section

open Module Real Filter
noncomputable section
namespace SpherePack.X

private lemma forms_card {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {G : Type} [CommGroup G] (act : G →* (V ≃ₗᵢ[ℝ] V))
    {n : ℕ} {H : Fin n → V →ₗ[ℝ] V} (hH : IsDeformFamily H)
    (he : ∀ k g x, H k (act g x) = act g (H k x)) :
    n ≤ finrank ℝ (Blocks.commutingForms act) := by
  let W := Blocks.commutingForms act
  let F : Fin n → W := fun k => ⟨H k, hH.symm k, hH.trace_zero k, he k⟩
  have hi : LinearIndependent ℝ F :=
    LinearIndependent.of_comp W.subtype (Mach.IsDeformFamily.linearIndependent hH)
  simpa using hi.fintype_card_le_finrank

lemma Config.forms_lower (c : Config) (m : c.Comp → ℕ) (hm : 2 ≤ m c.allTriv) :
    (m c.allTriv : ℝ) ^ 2 / 4 ≤ finrank ℝ (Blocks.commutingForms (c.actV m)) := by
  obtain ⟨n, H, hH, he, hn⟩ := c.deform_exists m hm
  exact hn.trans (by exact_mod_cast forms_card (c.actV m) hH he)

namespace PX
open PrimesX6Aux PrimesX6Aux.PXc
variable {P : PX} {d : ℕ}

private lemma product_bound (h : PrimesXAux.RegU P) (hn : 1 ≤ P.c.n) :
    (P.c.M : ℝ) ≤ 3 * ∏ j, P.Aj j := by
  have hn1 : (1 : ℝ) ≤ P.c.n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < P.c.n := by linarith
  have hD : 0 ≤ P.D := by
    rw [← Real.one_le_exp_iff]
    exact (one_le_pow₀ hn1).trans h.nD
  have hlog : Real.log P.c.n ≤ P.D / 3 := by
    have h1 := Real.log_le_log (pow_pos hn0 3) h.nD
    rw [Real.log_pow, Real.log_exp] at h1
    push_cast at h1
    linarith
  have hA (j : Fin P.c.n) : (P.c.n : ℝ) ≤ P.Aj j :=
    (Real.log_le_log_iff hn0 (by linarith [h.A1 j])).mp (by linarith [h.Alow j, h.E3])
  have hfac (j : Fin P.c.n) :
      (P.c.p j : ℝ) ^ P.c.k j ≤ Real.exp (1 / P.c.n) * P.Aj j := by
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1 / P.c.n)) (by linarith [h.A1 j] : 0 ≤ P.Aj j)
    have h2 : 1 ≤ 1 / (P.c.n : ℝ) * P.Aj j := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hn0, one_mul]
      exact hA j
    have h3 : (P.c.p j : ℝ) ^ P.c.k j = P.Aj j + 1 := by unfold Aj; ring
    linarith
  calc (P.c.M : ℝ) = ∏ j, (P.c.p j : ℝ) ^ P.c.k j := by simp [Config.M]
    _ ≤ ∏ j, (Real.exp (1 / P.c.n) * P.Aj j) :=
      Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j _ => hfac j)
    _ = Real.exp 1 * ∏ j, P.Aj j := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_nat_mul, mul_one_div, div_self hn0.ne']
    _ ≤ 3 * ∏ j, P.Aj j := mul_le_mul_of_nonneg_right
      (by linarith [Real.exp_one_lt_d9]) (Finset.prod_nonneg (fun j _ => by linarith [h.A1 j]))

private lemma copies_floor (hg : GoodFacts P d) (h : PrimesXAux.RegU P)
    (hCpos : 0 < (P.Cb P.c.n le_rfl : ℝ)) (h2C : 2 * (P.Cb P.c.n le_rfl : ℝ) ≤ d) :
    (d : ℝ) / (6 * P.U * P.c.M) ≤ P.R P.c.n := by
  set C := P.Cb P.c.n le_rfl
  have hcn : (C : ℝ) ≤ 3 * P.U * P.c.M := by
    rw [show C = P.Cb P.c.n le_rfl from rfl, PrimesXAux.Cb_eq]
    exact h.Cn_le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _))
  have hcn0 : 0 < C := by exact_mod_cast hCpos
  calc (d : ℝ) / (6 * P.U * P.c.M) ≤ d / (2 * (C : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
    _ ≤ P.R P.c.n := by
      rw [hg.hR, div_le_iff₀ (by positivity)]
      have h1 : (C : ℝ) * ((d / C : ℕ) : ℝ) + ((d % C : ℕ) : ℝ) = d := by
        exact_mod_cast Nat.div_add_mod d C
      have h2 : ((d % C : ℕ) : ℝ) < C := by exact_mod_cast Nat.mod_lt d hcn0
      change (d : ℝ) ≤ ((d / C : ℕ) : ℝ) * (2 * C)
      linarith

private lemma fixed_multiplicity (hg : GoodFacts P d) (h : PrimesXAux.RegU P)
    (hn : 2 ≤ P.c.n) (hR : (d : ℝ) / (6 * P.U * P.c.M) ≤ P.R P.c.n)
    (hfl : 2 ≤ Real.exp (-P.F P.c.n * P.L) * ∏ j, P.Aj j) :
    (d : ℝ) * Real.exp (-P.F P.c.n * P.L) / 36 ≤ P.mult P.c.allTriv := by
  let X := Real.exp (-P.F P.c.n * P.L) * ∏ j, P.Aj j
  have hX : 2 ≤ X := hfl
  have hu : (P.U : ℝ) * X / 2 ≤ P.u Finset.univ := by
    rw [u_univ P hn]
    push_cast
    have hfloor : X / 2 ≤ (⌊X⌋₊ : ℝ) := by linarith [Nat.sub_one_lt_floor X]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg _)
  have hApos : 0 < ∏ j, P.Aj j := Finset.prod_pos fun j _ => by linarith [h.A1 j]
  have hUpos : (0 : ℝ) < P.U := by exact_mod_cast h.U1
  have hMpos : (0 : ℝ) < P.c.M := by
    unfold Config.M
    exact_mod_cast Finset.prod_pos fun j _ => pow_pos (P.c.prime j).pos _
  have hM := product_bound h hg.hn
  calc (d : ℝ) * Real.exp (-P.F P.c.n * P.L) / 36
      = d / (6 * P.U * (3 * ∏ j, P.Aj j)) * (P.U * X / 2) := by
          unfold X; field_simp; ring
    _ ≤ d / (6 * P.U * P.c.M) * (P.U * X / 2) := by
      have hX0 : 0 < X := by linarith
      gcongr
    _ ≤ (P.R P.c.n : ℝ) * P.u Finset.univ :=
      mul_le_mul hR hu (by have : 0 < X := by linarith
                           positivity) (Nat.cast_nonneg _)
    _ ≤ P.mult P.c.allTriv := mult_allTriv_ge P hg.hn

lemma density_multiplicity {e : ℝ} (he : 0 < e) (hg : P.Good d) (hep : P.eps = e)
    (h : PrimesXAux.RegU P) (hp : PFacts P e (max 1 1)) (hb : HBig P.H e (max 1 1))
    (hM : (P.c.M : ℝ) * P.Q ^ 10 ≤ d) (hUQ : (P.U : ℝ) ≤ P.Q ^ 2)
    (hm : 2 ≤ P.mult P.c.allTriv) :
    P.Q ^ 8 / 6 ≤ (P.R P.c.n : ℝ) ∧
      (d : ℝ) ^ 2 * Real.exp (-2 * P.F P.c.n * P.L - Real.log 5184) ≤
        finrank ℝ (Blocks.commutingForms (P.c.actV P.mult)) := by
  have g := goodFacts hg
  obtain ⟨hCp, hCd, _⟩ := hp.Cn_le g hb h.rh he hep.ge
  have hR := copies_floor g h hCp hCd
  have hn : 2 ≤ P.c.n := by have := hp.bstar_range hb; omega
  have hf := fixed_multiplicity g h hn hR (hp.floor_arg g hb h.rh he hep.ge)
  constructor
  · apply le_trans _ hR
    have hUp : (0 : ℝ) < P.U := by exact_mod_cast h.U1
    have hMp : (0 : ℝ) < P.c.M := by
      unfold Config.M
      exact_mod_cast Finset.prod_pos fun j _ => pow_pos (P.c.prime j).pos _
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ hM
    have h1 := mul_le_mul_of_nonneg_left hUQ (show 0 ≤ (P.c.M : ℝ) * P.Q ^ 8 by positivity)
    linarith
  · apply le_trans _ (P.c.forms_lower P.mult hm)
    rw [Real.exp_sub, Real.exp_log (by norm_num),
      show -2 * P.F P.c.n * P.L = 2 * (-P.F P.c.n * P.L) by ring, two_mul, Real.exp_add]
    have h1 := pow_le_pow_left₀ (by positivity) hf 2
    linarith

end PX
end SpherePack.X
