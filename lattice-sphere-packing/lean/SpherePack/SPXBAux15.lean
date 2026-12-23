module

public import SpherePack.SPXBAux14

@[expose] public section

open Module Real
noncomputable section
namespace SpherePack
namespace SPXBAux
open SPX LatGen Digit

def kD : ℕ := Classical.choose digit_quotient

def DOK (k s : ℕ) : Prop := kD ≤ k ∧ 2 ≤ s ∧ (s : ℝ) ≤ Real.log k ∧ s ∣ k

lemma DOK_k {k s : ℕ} (h : DOK k s) : 1 < k := by
  have hl : 2 ≤ Real.log k := le_trans (by exact_mod_cast h.2.1) h.2.2.1
  by_contra hk
  push Not at hk
  interval_cases k <;> simp at hl <;> linarith

lemma DOK_sk {k s : ℕ} (h : DOK k s) : s ≤ k :=
  Nat.le_of_dvd (lt_trans zero_lt_one (DOK_k h)) h.2.2.2

lemma dq_ex (p : ℕ) [hp : Fact p.Prime] {k s : ℕ} (h : DOK k s) :
    ∃ D : DQ p k s, 1 / 2 * (p : ℝ) ^ (k - s) * √(Real.log k / k) ≤ D.m ∧
    ((D.J.relIndex (Bk p k) : ℕ) : ℝ) ≤ (p : ℝ) ^ (34 * k * ((p : ℝ) ^ k - 1)) := by
  classical
  obtain ⟨m, J, ψ, hpk, htr, hmul, hJB, _, hsurj, hm, hidxfin, hidx, hψpk, hψtr, hker⟩ :=
    Classical.choose_spec digit_quotient p k h.1 s h.2.1 h.2.2.1 h.2.2.2
  let Ψ : (Fin k → Fld p k → ℤ) → (Fin m → Fin k → ZMod (p ^ s)) :=
    fun x => if hx : x ∈ J then ψ ⟨x, hx⟩ else 0
  have app (x) (hx : x ∈ J) : Ψ x = ψ ⟨x, hx⟩ := by simp [Ψ, hx]
  let D : DQ p k s :=
    { m := m
      J := J
      ψ := Ψ
      JB := hJB
      pJ := hpk
      pψ := fun x hx => (app _ (hpk x hx)).trans (hψpk x hx)
      add := by
        intro x hx y hy
        rw [app _ (J.add_mem hx hy), app x hx, app y hy]
        exact map_add ψ ⟨x, hx⟩ ⟨y, hy⟩
      surj := by
        intro y
        obtain ⟨x, hx⟩ := hsurj y
        exact ⟨x, x.property, (app x x.property).trans hx⟩
      tr := fun a x hx => ⟨htr a x hx, (app _ (htr a x hx)).trans
        ((hψtr a ⟨x, hx⟩).trans (app x hx).symm)⟩
      mul := hmul
      ker := by
        intro I c f hf hI i hi
        rw [app _ (hmul c f hf)]
        simp only [app _ hf] at hI
        exact hker (I : Set (Fin m)) c ⟨f, hf⟩ hI i hi }
  refine ⟨D, ?_, (Real.logb_le_iff_le_rpow (by exact_mod_cast hp.out.one_lt)
    (by exact_mod_cast Nat.pos_of_ne_zero hidxfin.relIndex_ne_zero)).mp hidx⟩
  rw [mul_right_comm]
  exact hm

def datOf (p : ℕ) [Fact p.Prime] {k s : ℕ} (h : DOK k s) : DQ p k s :=
  Classical.choose (dq_ex p h)

lemma datOf_m (p : ℕ) [Fact p.Prime] {k s : ℕ} (h : DOK k s) :
    1 / 2 * (p : ℝ) ^ (k - s) * √(Real.log k / k) ≤ (datOf p h).m :=
  (Classical.choose_spec (dq_ex p h)).1

lemma datOf_rel (p : ℕ) [Fact p.Prime] {k s : ℕ} (h : DOK k s) :
    (((datOf p h).J.relIndex (Bk p k) : ℕ) : ℝ) ≤ (p : ℝ) ^ (34 * k * ((p : ℝ) ^ k - 1)) :=
  (Classical.choose_spec (dq_ex p h)).2

lemma DOK_m (p : ℕ) [Fact p.Prime] {k s : ℕ} (h : DOK k s) : 0 < (datOf p h).m := by
  have hk : (1 : ℝ) < k := by exact_mod_cast DOK_k h
  have hlk : 0 < Real.log k := Real.log_pos hk
  have hp : (0 : ℝ) < p := SPAux.p_pos'
  have hpos : 0 < 1 / 2 * (p : ℝ) ^ (k - s) * √(Real.log k / k) :=
    mul_pos (by positivity) (Real.sqrt_pos.2 (div_pos hlk (by linarith)))
  exact_mod_cast (hpos.trans_le (datOf_m p h))

def ngr (v k m : ℕ) : ℕ := ((v + k - 1) / k + m - 1) / m

lemma ngr_cap (v k m : ℕ) (hm : 0 < m) : (v + k - 1) / k ≤ ngr v k m * m := by
  unfold ngr
  set a := (v + k - 1) / k
  have h1 := Nat.div_add_mod (a + m - 1) m
  have h2 := Nat.mod_lt (a + m - 1) hm
  rw [mul_comm]
  generalize m * ((a + m - 1) / m) = N at h1 ⊢
  omega

lemma ngr_le (v k m : ℕ) (hk : 0 < k) (hkv : k ∣ v) (hm : 0 < m) :
    (k : ℝ) * ngr v k m ≤ v / m + k := by
  obtain ⟨c, rfl⟩ := hkv
  have ha : (k * c + k - 1) / k = c := by
    rw [show k * c + k - 1 = (k - 1) + c * k by
      rcases Nat.eq_zero_or_pos c with hc | hc
      · subst hc; omega
      · rw [mul_comm]; omega]
    rw [Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (by omega), zero_add]
  unfold ngr
  rw [ha]
  have h1 := Nat.div_mul_le_self (c + m - 1) m
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (((c + m - 1) / m : ℕ) : ℝ) * m ≤ c + m := by
    have : ((c + m - 1) / m) * m ≤ c + m := le_trans h1 (by omega)
    exact_mod_cast this
  have h3 : (((c + m - 1) / m : ℕ) : ℝ) ≤ c / m + 1 := by
    rw [div_add_one hmR.ne', le_div_iff₀ hmR]; linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left h3 hk0
  push_cast
  calc (k : ℝ) * (((c + m - 1) / m : ℕ) : ℝ) ≤ k * (c / m + 1) := this
    _ = k * c / m + k := by ring

def Good (p k u v s : ℕ) [Fact p.Prime] : Prop :=
  ∃ h : DOK k s, k * ngr v k (datOf p h).m ≤ u ∧ k ∣ v

def bdOf {p k : ℕ} [Fact p.Prime] {u v s : ℕ} (h : Good p k u v s) : BD p k u v s where
  D := datOf p h.1
  nG := ngr v k (datOf p h.1).m
  hk := lt_trans zero_lt_one (DOK_k h.1)
  hs := DOK_sk h.1
  hm := DOK_m p h.1
  hcap := ngr_cap v k _ (DOK_m p h.1)
  hu := h.2.1
  hkv := h.2.2

section FibR
variable (p k : ℕ) [Fact p.Prime]

lemma fibR_smul_pk (u v : ℕ) (x : FibE p k u v) (hx : x ∈ fibR p k u v) :
    ((p : ℝ) ^ k) • x ∈ fibR p k u v := by
  refine ⟨fun ℓ κ => ?_, fun y => ?_⟩
  · simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx.1 ℓ κ, mul_zero]
  · obtain ⟨m, hm⟩ := hx.2 y
    exact ⟨p ^ k * m, by simp [hm]⟩

lemma fibR_transl (u v : ℕ) (a : Fin k → ZMod p) (x : FibE p k u v) (hx : x ∈ fibR p k u v) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (fibTransl p k u v a) x ∈ fibR p k u v := by
  refine ⟨fun ℓ κ => ?_, fun y => ?_⟩
  · simp only [SPAux.piLpCongrLeft_apply']
    rw [← hx.1 ℓ κ]
    exact Fintype.sum_equiv (Equiv.subRight (lin ℓ a)) _ _ (fun t => rfl)
  · rw [SPAux.piLpCongrLeft_apply']
    exact hx.2 _

end FibR

end SPXBAux
end SpherePack
