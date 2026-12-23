module

public import SpherePack.EntXSum
public import SpherePack.AvgBasisX
public import SpherePack.ProductSections

@[expose] public section

open Finset Real Module

noncomputable section
namespace SpherePack.X.SectionGap

open SpherePack.EntAux EntXAux

variable {c : Config}

def total (c : Config) (m : Finset (Fin c.n) → ℝ) : ℝ :=
  ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I

def loss {n : ℕ} (h : Fin n → Finset (Fin n) → ℝ) (I : Finset (Fin n)) : ℝ :=
  ∑ j ∈ univ \ I, h j I

def B (c : Config) (m : Finset (Fin c.n) → ℝ)
    (a b h : Fin c.n → Finset (Fin c.n) → ℝ) (I : Finset (Fin c.n)) : ℝ :=
  loss h I + ∑ j ∈ univ \ I, wI c m (insert j I) / wI c m I *
    max (a j (insert j I)) (b j (insert j I))

def localBound (c : Config) (m : Finset (Fin c.n) → ℝ)
    (a b h : Fin c.n → Finset (Fin c.n) → ℝ) (ρ : ℝ) (j : Fin c.n)
    (I : Finset (Fin c.n)) (𝓛 : Finset (Line (c.p j) (c.k j))) (e : Bool) : ℝ :=
  let J := I.erase j
  let t : ℝ := 𝓛.card / Fintype.card (Line (c.p j) (c.k j))
  let y : ℝ := if e then 1 else 0
  m J * Aj c j * (t * Real.log (1 / t)) +
    m I * (a j I * y * (1 - t) + b j I * (1 - y) * t) +
    m J * Aj c j * (if J = ∅ then ρ * (t * (1 - t)) else -h j J * min t (1 - t))

variable (m : Finset (Fin c.n) → ℝ) (a b h : Fin c.n → Finset (Fin c.n) → ℝ) (ρ : ℝ)
  (S : Finset c.Comp)

private def variance (S : Finset c.Comp) := th S ∅ * (1 - th S ∅)

private def edge (I : Finset (Fin c.n)) (j : Fin c.n) :=
  wI c m I * (a j I * St.dP (LnC c) S I + b j I * St.dM (LnC c) S I)

private def cost (I : Finset (Fin c.n)) (j : Fin c.n) :=
  wI c m I * max (a j I) (b j I) * Dl S (I.erase j)

private def remainder (J : Finset (Fin c.n)) (j : Fin c.n) :=
  if J = ∅ then
    ρ * wI c m J * St.EI (LnC c) J (fun x => St.tj (LnC c) S j x * (1 - St.tj (LnC c) S j x))
  else -(wI c m J * h j J * (Dl S J + 2 * variance S))

private lemma local_at (j : Fin c.n) (I : Finset (Fin c.n)) (x : c.Comp) :
    localBound c m a b h ρ j I (univ.filter (fun ℓ => Function.update x j (some ℓ) ∈ S))
        (decide (x ∈ S)) =
      m (I.erase j) * Aj c j * negMulLog (St.tj (LnC c) S j x) +
      m I * (a j I * St.ind S x * (1 - St.tj (LnC c) S j x) +
        b j I * (1 - St.ind S x) * St.tj (LnC c) S j x) +
      m (I.erase j) * Aj c j * (if I.erase j = ∅ then
          ρ * (St.tj (LnC c) S j x * (1 - St.tj (LnC c) S j x))
        else -h j (I.erase j) * min (St.tj (LnC c) S j x) (1 - St.tj (LnC c) S j x)) := by
  simp only [localBound, St.tj, St.ind, St.NL, negMulLog, one_div, Real.log_inv, decide_eq_true_eq]
  ring

private lemma local_estimate (hm : ∀ I, 0 < m I) (I : Finset (Fin c.n)) (j : Fin c.n)
    (hj : j ∈ I) (ha : 0 ≤ a j I) (hb : 0 ≤ b j I)
    (hh : I.erase j ≠ ∅ → 0 ≤ h j (I.erase j)) :
    wI c m (I.erase j) * St.EI (LnC c) I (fun x => negMulLog (St.tj (LnC c) S j x)) +
      edge m a b S I j - cost m a b S I j + remainder m h ρ S (I.erase j) j ≤
      (∏ i ∈ univ \ I, Aj c i) * St.EI (LnC c) I (fun x =>
        localBound c m a b h ρ j I (univ.filter (fun ℓ => Function.update x j (some ℓ) ∈ S))
          (decide (x ∈ S))) := by
  have hJ : j ∉ I.erase j := Finset.notMem_erase j I
  have hIJ := insert_erase hj
  have hw : 0 < wI c m I := mul_pos (hm I) (prodA_pos c I)
  have hwJ : 0 < wI c m (I.erase j) := mul_pos (hm _) (prodA_pos c _)
  have he := wI_erase c m I j hj
  have hw' : (∏ i ∈ univ \ I, Aj c i) * m I = wI c m I := mul_comm _ _
  simp only [local_at]
  rw [St.EI_add, St.EI_add, St.EI_mul_left, St.EI_mul_left, St.EI_mul_left,
    mul_add (∏ i ∈ univ \ I, Aj c i), mul_add (∏ i ∈ univ \ I, Aj c i),
    ← mul_assoc _ (m (I.erase j) * Aj c j), he, ← mul_assoc _ (m I), hw',
    ← mul_assoc _ (m (I.erase j) * Aj c j), he]
  rw [add_sub_assoc]
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · have hbr := St.bracket_bound (LnC c) S (I.erase j) j hJ (a j I) (b j I) ha hb
    rw [hIJ] at hbr
    unfold edge cost
    rw [mul_assoc (wI c m I) (max _ _), ← mul_sub]
    exact mul_le_mul_of_nonneg_left hbr.1 hw.le
  · unfold remainder
    by_cases h0 : I.erase j = ∅
    · simp only [ite_eq_left h0, St.EI_mul_left]
      have hv := St.EI_insert (LnC c) (I.erase j) j
        (fun x => St.tj (LnC c) S j x * (1 - St.tj (LnC c) S j x))
        (fun x v => by simp only [St.tj_update])
      rw [hIJ] at hv
      rw [hv]
      exact le_of_eq (by ring)
    · simp only [ite_eq_right h0, St.EI_mul_left]
      have hmin := EI_min_le S (I.erase j) j hJ
      rw [hIJ] at hmin
      have key := mul_le_mul_of_nonneg_left hmin (mul_nonneg hwJ.le (hh h0))
      unfold variance
      linarith

private def offset (I : Finset (Fin c.n)) :=
  if I = ∅ then ρ * wI c m ∅ * variance S
  else -(2 * variance S * (wI c m I * loss h I))

private lemma per_index (hm : ∀ I, 0 < m I) (hρ : 0 < ρ)
    (hmargin : ∀ I, I ≠ ∅ → B c m a b h I + ρ ≤
      min ((∑ j ∈ I, a j I) - Real.log (total c m / wI c m I)) ((∑ j ∈ I, b j I) - 1))
    (I : Finset (Fin c.n)) :
    wI c m I * (St.dM (LnC c) S I + Real.log (total c m / wI c m I) * St.dP (LnC c) S I) +
        ρ * (wI c m I * Dl S I) + offset m h ρ S I ≤
      (∑ j ∈ I, edge m a b S I j) - (∑ j ∈ univ \ I, cost m a b S (insert j I) j) +
        ∑ j ∈ univ \ I, remainder m h ρ S I j := by
  have hw : 0 < wI c m I := mul_pos (hm I) (prodA_pos c I)
  by_cases hi : I = ∅
  · subst I
    simp only [St.dM_empty, St.dP_empty, Dl, St.Dl_empty, offset, cost, remainder, ite_true,
      Finset.sdiff_empty, Finset.erase_insert (Finset.notMem_empty _), mul_zero, zero_add,
      Finset.sum_empty, Finset.sum_const_zero, sub_zero, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (St.var_empty (LnC c) S) (mul_pos hρ hw).le
  have he : (∑ j ∈ I, edge m a b S I j) =
      wI c m I * ((∑ j ∈ I, a j I) * St.dP (LnC c) S I +
        (∑ j ∈ I, b j I) * St.dM (LnC c) S I) := by
    unfold edge
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have hc : (∑ j ∈ univ \ I, cost m a b S (insert j I) j) =
      wI c m I * (B c m a b h I - loss h I) * Dl S I := by
    rw [B, add_sub_cancel_left, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [cost, erase_insert (Finset.mem_sdiff.mp hj).2, ← mul_assoc _ (_ / _),
      mul_div_cancel₀ _ hw.ne']
  have hr : (∑ j ∈ univ \ I, remainder m h ρ S I j) =
      -(wI c m I * loss h I * (Dl S I + 2 * variance S)) := by
    simp only [remainder, ite_eq_right hi, Finset.sum_neg_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, loss]
  have hma := mul_le_mul_of_nonneg_right ((le_min_iff.mp (hmargin I hi)).1)
    (St.dP_nonneg (LnC c) S I)
  have hmb := mul_le_mul_of_nonneg_right ((le_min_iff.mp (hmargin I hi)).2)
    (St.dM_nonneg (LnC c) S I)
  have hk := mul_le_mul_of_nonneg_left (add_le_add hma hmb) hw.le
  rw [he, hc, hr, offset, ite_eq_right hi, Dl, ← St.dP_add_dM]
  linarith only [hk]

private lemma variance_nonneg : 0 ≤ variance S :=
  mul_nonneg (St.θ_nonneg (LnC c) S ∅) (sub_nonneg.mpr (St.θ_le_one (LnC c) S ∅))

private lemma sum_offset (hsum : ∑ I ∈ (univ : Finset (Fin c.n)).powerset.erase ∅,
      wI c m I * loss h I ≤ 1 / 4 * ρ * wI c m ∅) :
    ρ / 2 * wI c m ∅ * variance S ≤
      ∑ I ∈ (univ : Finset (Fin c.n)).powerset, offset m h ρ S I := by
  have hrest : ∑ I ∈ (univ : Finset (Fin c.n)).powerset.erase ∅, offset m h ρ S I =
      -(2 * variance S * ∑ I ∈ (univ : Finset (Fin c.n)).powerset.erase ∅,
        wI c m I * loss h I) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun I hi => ?_)
    rw [offset, ite_eq_right (Finset.mem_erase.mp hi).1]
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _), hrest, offset, ite_eq_left rfl]
  linarith only [mul_le_mul_of_nonneg_left hsum (variance_nonneg S)]

private lemma final_bound (hm : ∀ I, 0 < m I) (hρ : 0 < ρ) (hW : total c m ≤ 2 * wI c m ∅) :
    ρ / 8 * min (∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I * th S I)
      (total c m - ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I * th S I) ≤
    ρ * (∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I * Dl S I) +
      ρ / 2 * wI c m ∅ * variance S := by
  have hw : ∀ I, 0 < wI c m I := fun I => mul_pos (hm I) (prodA_pos c I)
  have hW0 : 0 ≤ total c m := Finset.sum_nonneg (fun I _ => (hw I).le)
  set C := ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I * th S I with hC
  set D := ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I * Dl S I with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg (fun I _ =>
    mul_nonneg (hw I).le (St.Dl_nonneg (LnC c) S I))
  have hdev : |C - total c m * th S ∅| ≤ D := by
    have e : C - total c m * th S ∅ =
        ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I * (th S I - th S ∅) := by
      rw [hC, total, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun I _ => (mul_sub _ _ _).symm)
    rw [e, hD]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun I _ => ?_))
    rw [abs_mul, abs_of_pos (hw I)]
    exact mul_le_mul_of_nonneg_left (St.abs_θ_sub_le_Dl (LnC c) S I) (hw I).le
  have ha : min (th S ∅) (1 - th S ∅) ≤ 2 * variance S := by
    have hmin := min_le_aux (th S ∅) (th S ∅)
      (St.θ_nonneg (LnC c) S ∅) (St.θ_le_one (LnC c) S ∅)
    rw [sub_self, abs_zero, zero_add, mul_assoc] at hmin
    exact hmin
  have hmin : min C (total c m - C) ≤ D + 4 * wI c m ∅ * variance S := by
    have hv := mul_le_mul_of_nonneg_right hW (variance_nonneg S)
    rcases le_total (th S ∅) (1 - th S ∅) with hle | hle
    · rw [min_eq_left hle] at ha
      refine (min_le_left _ _).trans ?_
      linarith only [(abs_le.mp hdev).2, mul_le_mul_of_nonneg_left ha hW0, hv]
    · rw [min_eq_right hle] at ha
      refine (min_le_right _ _).trans ?_
      linarith only [(abs_le.mp hdev).1, mul_le_mul_of_nonneg_left ha hW0, hv]
  linarith only [mul_le_mul_of_nonneg_left hmin hρ.le, mul_nonneg hρ.le hD0]

private lemma sum_remainder :
    ∑ I ∈ (univ : Finset (Fin c.n)).powerset, ∑ j ∈ I, remainder m h ρ S (I.erase j) j =
    ∑ J ∈ (univ : Finset (Fin c.n)).powerset, ∑ j ∈ univ \ J, remainder m h ρ S J j := by
  refine (St.reindex (fun I j => remainder m h ρ S (I.erase j) j)).trans ?_
  refine Finset.sum_congr rfl (fun J _ => Finset.sum_congr rfl (fun j hj => ?_))
  rw [erase_insert (Finset.mem_sdiff.mp hj).2]

private lemma fiber_bound (hm : ∀ I, 0 < m I) (hρ : 0 < ρ) (hW : total c m ≤ 2 * wI c m ∅)
    (ha : ∀ j I, j ∈ I → 0 ≤ a j I) (hb : ∀ j I, j ∈ I → 0 ≤ b j I)
    (hh : ∀ j J, j ∉ J → J ≠ ∅ → 0 ≤ h j J)
    (hmargin : ∀ I, I ≠ ∅ → B c m a b h I + ρ ≤
      min ((∑ j ∈ I, a j I) - Real.log (total c m / wI c m I)) ((∑ j ∈ I, b j I) - 1))
    (hsum : ∑ I ∈ (univ : Finset (Fin c.n)).powerset.erase ∅,
      wI c m I * loss h I ≤ 1 / 4 * ρ * wI c m ∅)
    (Hs : (j : Fin c.n) → Finset (Fin c.n) → Finset (Line (c.p j) (c.k j)) → Bool → ℝ)
    (hHs : ∀ j I 𝓛 e, j ∈ I → localBound c m a b h ρ j I 𝓛 e ≤ Hs j I 𝓛 e) :
    (∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I * th S I) *
      Real.log (total c m / ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I * th S I) +
    ρ / 8 * min (∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I * th S I)
      (total c m - ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I * th S I) ≤
      c.fiberSum Hs S := by
  rw [fiberSum_eq]
  have hfl : ∑ I ∈ (univ : Finset (Fin c.n)).powerset, ∑ j ∈ I,
      (wI c m (I.erase j) * St.EI (LnC c) I (fun x => negMulLog (St.tj (LnC c) S j x)) +
        edge m a b S I j - cost m a b S I j + remainder m h ρ S (I.erase j) j) ≤
      ∑ I ∈ (univ : Finset (Fin c.n)).powerset, ∑ j ∈ I, (∏ i ∈ univ \ I, Aj c i) *
        St.EI (LnC c) I (fun x =>
          Hs j I (univ.filter (fun ℓ => Function.update x j (some ℓ) ∈ S)) (decide (x ∈ S))) := by
    refine Finset.sum_le_sum (fun I _ => Finset.sum_le_sum (fun j hj => ?_))
    refine (local_estimate m a b h ρ S hm I j hj (ha j I hj) (hb j I hj)
      (hh j _ (Finset.notMem_erase j I))).trans ?_
    exact mul_le_mul_of_nonneg_left (St.EI_mono (LnC c) I (fun x _ => hHs j I _ _ hj))
      (prodA_pos c I).le
  refine le_trans ?_ hfl
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_P1, St.reindex (cost m a b S), sum_remainder]
  have hp := Finset.sum_le_sum (fun I (_ : I ∈ (univ : Finset (Fin c.n)).powerset) =>
    per_index m a b h ρ S hm hρ hmargin I)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hp
  have ho := sum_offset m h ρ S hsum
  have hf := final_bound m ρ S hm hρ hW
  have ht := St.lemma4 (LnC c) (wI c m) (fun I => mul_pos (hm I) (prodA_pos c I)) S
  simp only [total, th] at hp hf ⊢
  linarith only [hp, ho, hf, ht]

end SpherePack.X.SectionGap

namespace SpherePack.X.ProductData

open SpherePack.EntAux EntXAux SectionGap

variable {c : Config} {u : Finset (Fin c.n) → ℕ}

local notation "μ" => (fun I => (u I : ℝ))

private lemma full_dimension (D : ProductData c u) :
    (finrank ℝ (c.V D.mult) : ℝ) = total c μ := by
  rw [Config.finrank_V, dS_eq c μ D.mult (fun _ => rfl), total]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  have e : St.ind (univ : Finset (St.Cp (LnC c))) = fun _ => (1 : ℝ) := by
    funext x
    simp [St.ind]
  rw [St.θ, e, St.EI_const, mul_one]

theorem section_gap (D : ProductData c u) (a b h : Fin c.n → Finset (Fin c.n) → ℝ) (ρ : ℝ)
    (hW : total c μ ≤ 2 * wI c μ ∅) (hρ : 0 < ρ)
    (ha : ∀ j I, j ∈ I → 0 ≤ a j I) (hb : ∀ j I, j ∈ I → 0 ≤ b j I)
    (hh : ∀ j J, j ∉ J → J ≠ ∅ → 0 ≤ h j J)
    (hlocal : ∀ j I 𝓛 e, j ∈ I → localBound c μ a b h ρ j I 𝓛 e ≤ D.H j I 𝓛 e)
    (hmargin : ∀ I, I ≠ ∅ → B c μ a b h I + ρ ≤
      min ((∑ j ∈ I, a j I) - Real.log (total c μ / wI c μ I)) ((∑ j ∈ I, b j I) - 1))
    (hsum : ∑ I ∈ (univ : Finset (Fin c.n)).powerset.erase ∅,
      wI c μ I * loss h I ≤ 1 / 4 * ρ * wI c μ ∅) :
    D.IsGlued D.glued ∧
      ∀ S : Finset c.Comp,
        let d : ℝ := finrank ℝ (c.VS D.mult S)
        let W : ℝ := finrank ℝ (c.V D.mult)
        d * Real.log (W / d) + ρ / 8 * min d (W - d) ≤ 2 * Real.log (c.secCovol D.mult D.glued S) := by
  refine ⟨D.isGlued_glued, ?_⟩
  intro S
  dsimp only
  rw [D.secCovol_glued, Real.log_exp, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    full_dimension, AvgAux.finrank_VS, dS_eq c μ D.mult (fun _ => rfl)]
  exact SectionGap.fiber_bound μ a b h ρ S (fun I => by exact_mod_cast D.positive I)
    hρ hW ha hb hh hmargin hsum D.H hlocal

end SpherePack.X.ProductData
