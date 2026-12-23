module

public import SpherePack.ConfigRatBlocks
public import SpherePack.AvgBasisX
public import SpherePack.ConstrData
public import SpherePack.RationalBlocks

@[expose] public section

open Module
noncomputable section
namespace SpherePack
namespace X
namespace Config

lemma lin_single {q k : ℕ} (ℓ : Line q k) (m : Fin k) (y : ZMod q) :
    lin ℓ (Pi.single m y) = ℓ.1 m * y := by
  simp [lin, Pi.single_apply, Finset.sum_ite_eq']

lemma lin_sub {q k : ℕ} (ℓ : Line q k) (a a' : Fin k → ZMod q) :
    lin ℓ (a - a') = lin ℓ a - lin ℓ a' := by
  simp only [lin, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

def valO {q k : ℕ} : Option (Line q k) → (Fin k → ZMod q) → ZMod q
  | none, _ => 0
  | some ℓ, v => lin ℓ v

lemma valO_single_ne {q k : ℕ} (ℓ : Line q k) (hq : 1 < q) : ∃ v : Fin k → ZMod q, lin ℓ v ≠ 0 := by
  obtain ⟨m, hm, _⟩ := ℓ.2
  refine ⟨Pi.single m 1, ?_⟩
  rw [lin_single, hm, one_mul]
  have : Fact (1 < q) := ⟨hq⟩
  exact one_ne_zero

lemma line_sep {q k : ℕ} [Fact (1 < q)] (ℓ ℓ' : Line q k) (h : ℓ ≠ ℓ') :
    ∃ v : Fin k → ZMod q,
      (lin ℓ v = 0 ∧ lin ℓ' v ≠ 0) ∨ (lin ℓ v ≠ 0 ∧ lin ℓ' v = 0) := by
  obtain ⟨a, ha1, ha0⟩ := ℓ.2
  obtain ⟨a', ha1', ha0'⟩ := ℓ'.2
  rcases lt_trichotomy a a' with hlt | heq | hgt
  · refine ⟨Pi.single a 1, Or.inr ?_⟩
    rw [lin_single, lin_single, ha1, ha0' a hlt]
    simp
  · subst heq
    have : ∃ m, ℓ.1 m ≠ ℓ'.1 m := by
      by_contra hcon
      push Not at hcon
      exact h (Subtype.ext (funext hcon))
    obtain ⟨m, hm⟩ := this
    refine ⟨Pi.single a (ℓ.1 m) - Pi.single m 1, Or.inl ?_⟩
    rw [lin_sub, lin_sub, lin_single, lin_single, lin_single, lin_single, ha1, ha1']
    simp only [one_mul, mul_one, sub_self, true_and]
    intro h0
    exact hm (by linear_combination h0)
  · refine ⟨Pi.single a' 1, Or.inl ?_⟩
    rw [lin_single, lin_single, ha1', ha0 a' hgt]
    simp

variable (c : Config) (mult : c.Comp → ℕ)

lemma exists_sep (i i' : c.Comp) (h : i ≠ i') :
    ∃ (j₀ : Fin c.n) (v : Fin (c.k j₀) → ZMod (c.p j₀)),
      (valO (i j₀) v = 0 ∧ i' j₀ ≠ none ∧ valO (i' j₀) v ≠ 0) ∨
      (valO (i' j₀) v = 0 ∧ i j₀ ≠ none ∧ valO (i j₀) v ≠ 0) := by
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 h
  have : Fact (1 < c.p j₀) := ⟨(c.prime j₀).one_lt⟩
  cases hi : i j₀ with
  | none =>
    cases hi' : i' j₀ with
    | none => exact absurd (by rw [hi, hi']) hj
    | some ℓ' =>
      obtain ⟨v, hv⟩ := valO_single_ne ℓ' (c.prime j₀).one_lt
      exact ⟨j₀, v, Or.inl ⟨by simp [valO, hi], by simp [hi'], by simpa [valO, hi'] using hv⟩⟩
  | some ℓ =>
    cases hi' : i' j₀ with
    | none =>
      obtain ⟨v, hv⟩ := valO_single_ne ℓ (c.prime j₀).one_lt
      exact ⟨j₀, v, Or.inr ⟨by simp [valO, hi'], by simp [hi], by simpa [valO, hi] using hv⟩⟩
    | some ℓ' =>
      have hne : ℓ ≠ ℓ' := fun e => hj (by rw [hi, hi', e])
      obtain ⟨v, hv | hv⟩ := line_sep ℓ ℓ' hne
      · exact ⟨j₀, v, Or.inl ⟨by simpa [valO, hi] using hv.1, by simp [hi'], by simpa [valO, hi'] using hv.2⟩⟩
      · exact ⟨j₀, v, Or.inr ⟨by simpa [valO, hi'] using hv.2, by simp [hi], by simpa [valO, hi] using hv.1⟩⟩

lemma shift_single (i : c.Comp) (j₀ : Fin c.n) (v : Fin (c.k j₀) → ZMod (c.p j₀)) :
    c.shift i (Pi.single j₀ v : c.Grp) = Pi.single j₀ (valO (i j₀) v) := by
  funext j
  by_cases hj : j = j₀
  · subst hj
    cases hi : i j <;> simp [shift, hi, valO]
  · have : (Pi.single j₀ v : c.Grp) j = 0 := Pi.single_eq_of_ne hj _
    rw [Pi.single_eq_of_ne hj]
    simp only [shift, this]
    cases i j <;> simp [lin_zero]

lemma actE_apply (a : c.Grp) (F : c.E mult) (i : c.Comp) (κ : Fin (mult i)) (t : c.Pt) :
    c.actE mult a F ⟨i, κ, t⟩ = F ⟨i, κ, t - c.shift i a⟩ := rfl

lemma mem_VS_iff' (S : Finset c.Comp) (x : c.V mult) :
    x ∈ c.VS mult S ↔ ∀ (i : c.Comp), i ∉ S → ∀ κ t, (x : c.E mult) ⟨i, κ, t⟩ = 0 := by
  show (∀ i ∉ S, c.cproj mult i (x : c.E mult) = 0) ↔ _
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  exact AvgAux.cproj_eq_zero_iff c mult i _

lemma fixed_of_shift_zero (a : c.Grp) (i : c.Comp) (h : c.shift i a = 0) (x : c.V mult)
    (hx : x ∈ c.VS mult {i}) : c.actV mult (Multiplicative.ofAdd a) x = x := by
  apply Subtype.ext
  ext ⟨j, κ, t⟩
  rw [actV_apply, actE_apply]
  by_cases hj : j = i
  · subst hj
    simp [h]
  · have h1 := (mem_VS_iff' c mult {i} x).1 hx j (by simpa using hj)
    rw [h1 κ t, h1 κ _]

lemma not_fixed_of_shift_single (hmult : ∀ i, 1 ≤ mult i) (i : c.Comp) (j₀ : Fin c.n)
    (v : Fin (c.k j₀) → ZMod (c.p j₀)) (hj₀ : i j₀ ≠ none) (hv : valO (i j₀) v ≠ 0) :
    ∃ x ∈ c.VS mult {i},
      c.actV mult (Multiplicative.ofAdd (Pi.single j₀ v : c.Grp)) x ≠ x := by
  by_contra H
  push Not at H
  have hfin : 0 < finrank ℝ (c.VS mult {i}) := by
    rw [AvgAux.finrank_VS]
    simp only [Config.dS, Finset.sum_singleton]
    exact Nat.mul_pos (AvgAux.adim_pos c i) (hmult i)
  obtain ⟨y, hy0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hfin
  apply hy0
  have hy := y.2
  apply Subtype.ext
  apply Subtype.ext
  ext ⟨j, κ, t⟩
  by_cases hj : j = i
  · subst hj
    have hinv : ∀ κ t, (y : c.E mult) ⟨j, κ, t - c.shift j (Pi.single j₀ v : c.Grp)⟩ =
        (y : c.E mult) ⟨j, κ, t⟩ := by
      intro κ t
      have := congrArg (fun z : c.V mult => (z : c.E mult) ⟨j, κ, t⟩) (H y hy)
      simpa [actV_apply, actE_apply] using this
    rw [shift_single] at hinv
    set s := valO (j j₀) v with hs
    have hp : ((c.p j₀ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (c.prime j₀).ne_zero
    have : Fact (c.p j₀).Prime := ⟨c.prime j₀⟩
    let g : ZMod (c.p j₀) → ℝ := fun z => (y : c.E mult) ⟨j, κ, Function.update t j₀ z⟩
    have hper : ∀ z, g (z - s) = g z := by
      intro z
      have := hinv κ (Function.update t j₀ z)
      have e : Function.update t j₀ z - Pi.single j₀ s = Function.update t j₀ (z - s) := by
        funext l
        by_cases hl : l = j₀
        · subst hl; simp
        · simp [Function.update_of_ne hl, Pi.single_eq_of_ne hl]
      rw [e] at this
      exact this
    have hk : ∀ k : ℕ, g (-(k : ZMod (c.p j₀)) * s) = g 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have e : -((k + 1 : ℕ) : ZMod (c.p j₀)) * s = -(k : ZMod (c.p j₀)) * s - s := by
          push_cast; ring
        rw [e, hper, ih]
    have hconst : ∀ z, g z = g 0 := by
      intro z
      have hs0 : s ≠ 0 := hv
      have e : -((((-z) * s⁻¹ : ZMod (c.p j₀)).val : ℕ) : ZMod (c.p j₀)) * s = z := by
        rw [ZMod.natCast_zmod_val]
        field_simp
      rw [← hk ((-z) * s⁻¹).val, e]
    have hsum : ∑ z, g z = 0 := ((AvgAux.mem_V_iff c mult _).1 y.1.2 j κ t j₀).1 hj₀
    have hg0 : g 0 = 0 := by
      simp only [hconst, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
      exact (mul_eq_zero.1 hsum).resolve_left hp
    have := hconst (t j₀)
    simp only [g, Function.update_eq_self] at this
    exact this.trans hg0
  · have h1 := (mem_VS_iff' c mult {i} y).1 hy j (by simpa using hj) κ t
    simpa using h1

theorem NIg_of_config (hmult : ∀ i, 1 ≤ mult i) {Γ : Submodule ℤ (c.V mult)}
    (b : RationalBlocks (c.actV mult) Γ c.Comp) (hpart : ∀ S, b.part S = c.VS mult S) :
    Bridge.NIg b := by
  intro i j hij
  obtain ⟨j₀, v, h | h⟩ := exists_sep c i j hij
  · refine ⟨Multiplicative.ofAdd (Pi.single j₀ v : c.Grp), Or.inl ⟨fun x hx => ?_, ?_⟩⟩
    · rw [hpart] at hx
      refine fixed_of_shift_zero c mult _ i ?_ x hx
      rw [shift_single, h.1]
      simp
    · obtain ⟨x, hx, hx'⟩ := not_fixed_of_shift_single c mult hmult j j₀ v h.2.1 h.2.2
      exact ⟨x, by rw [hpart]; exact hx, hx'⟩
  · refine ⟨Multiplicative.ofAdd (Pi.single j₀ v : c.Grp), Or.inr ⟨fun x hx => ?_, ?_⟩⟩
    · rw [hpart] at hx
      refine fixed_of_shift_zero c mult _ j ?_ x hx
      rw [shift_single, h.1]
      simp
    · obtain ⟨x, hx, hx'⟩ := not_fixed_of_shift_single c mult hmult i j₀ v h.2.1 h.2.2
      exact ⟨x, by rw [hpart]; exact hx, hx'⟩

end Config
end X
end SpherePack
