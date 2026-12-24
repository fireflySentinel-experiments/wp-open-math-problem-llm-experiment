module

public import Challenge.Defs
public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality

@[expose] public section

open Matrix

namespace Lander

lemma bracket_mul (a b : GGroup) : bracket a * bracket b = bracket (a + b) := by
  simp [bracket, AddMonoidAlgebra.single_mul_single]

lemma bracket_zero : bracket 0 = 1 := rfl

lemma bracket_pow (a : GGroup) (n : ℕ) : bracket a ^ n = bracket (n • a) := by
  induction n with
  | zero => simp [bracket_zero]
  | succ n ih => rw [pow_succ, ih, bracket_mul, succ_nsmul]

lemma invol_bracket (g : GGroup) : invol (bracket g) = bracket (-g) := by
  simp [invol, bracket, AddMonoidAlgebra.mapDomain_single]

lemma coeff_bracket (p g : GGroup) : (bracket p).coeff g = if p = g then 1 else 0 := by
  simp [bracket, Finsupp.single_apply]

lemma coeff_mul_bracket (X : GroupRing) (p g : GGroup) :
    (X * bracket p).coeff g = X.coeff (g - p) := by
  rw [bracket, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, sub_eq_add_neg]

def sign (x : ZMod 2) : ℤˣ := (-1) ^ x.val

lemma sign_zero : sign 0 = 1 := rfl

lemma sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  revert a b
  decide

lemma sign_injective : Function.Injective sign := by
  unfold Function.Injective
  decide

def four (h : ZMod 2) : ZMod 8 := 4 * (h.val : ZMod 8)

lemma four_add (a b : ZMod 2) : four (a + b) = four a + four b := by
  revert a b
  decide

lemma two_nsmul_four (a : ZMod 2) : 2 • four a = 0 := by
  revert a
  decide

def quarter (x : ZMod 8) : ZMod 2 := ((x.val / 4 : ℕ) : ZMod 2)

lemma quarter_four (a : ZMod 2) : quarter (four a) = a := by
  revert a
  decide

lemma four_quarter (x : ZMod 8) (h : 2 • x = 0) : four (quarter x) = x := by
  revert x
  decide

lemma mem_A {h : HGroup} : h ∈ A ↔ 2 • h = 0 := Iff.rfl

def labelEquiv : Label ≃+ A where
  toFun x := ⟨(fun i => four (x.1 i), x.2), by
    refine mem_A.2 (Prod.ext (funext fun i => two_nsmul_four _) (funext fun j => ?_))
    exact (by decide : ∀ y : ZMod 2, 2 • y = 0) (x.2 j)⟩
  invFun a := (fun i => quarter (a.1.1 i), a.1.2)
  left_inv x := Prod.ext (funext fun i => quarter_four _) rfl
  right_inv a := by
    refine Subtype.ext (Prod.ext (funext fun i => four_quarter _ ?_) rfl)
    exact congrFun (congrArg Prod.fst (mem_A.1 a.2)) i
  map_add' x y := Subtype.ext (Prod.ext (funext fun i => four_add _ _) rfl)

def pairing (l x : Label) : ZMod 2 := l.1 ⬝ᵥ x.1 + l.2 ⬝ᵥ x.2

lemma pairing_comm (l x : Label) : pairing l x = pairing x l := by
  simp only [pairing, dotProduct_comm]

lemma pairing_add_right (l x y : Label) : pairing l (x + y) = pairing l x + pairing l y := by
  simp only [pairing, Prod.fst_add, Prod.snd_add, dotProduct_add]
  abel

lemma pairing_add_left (l m x : Label) : pairing (l + m) x = pairing l x + pairing m x := by
  rw [pairing_comm, pairing_add_right, pairing_comm x l, pairing_comm x m]

lemma pairing_zero_right (l : Label) : pairing l 0 = 0 := by
  simp [pairing]

def charL (l : Label) : AddChar A ℤˣ where
  toFun a := sign (pairing l (labelEquiv.symm a))
  map_zero_eq_one' := by rw [map_zero, pairing_zero_right, sign_zero]
  map_add_eq_mul' a b := by rw [map_add, pairing_add_right, sign_add]

lemma charL_apply (l : Label) (a : A) : charL l a = sign (pairing l (labelEquiv.symm a)) := rfl

lemma charL_add (l m : Label) : charL (l + m) = charL l + charL m := by
  ext1 a
  rw [AddChar.add_apply, charL_apply, charL_apply, charL_apply, pairing_add_left, sign_add]

lemma charL_zero : charL 0 = 0 := by
  ext1 a
  simp [charL_apply, pairing, sign_zero]

lemma eq_of_pairing_eq {l m : Label} (h : ∀ x, pairing l x = pairing m x) : l = m := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · simpa [pairing] using h (Pi.single i 1, 0)
  · simpa [pairing] using h (0, Pi.single j 1)

lemma charL_injective : Function.Injective charL := by
  intro l m h
  refine eq_of_pairing_eq fun x => sign_injective ?_
  have := DFunLike.congr_fun h (labelEquiv x)
  simpa [charL_apply] using this

lemma card_A : Fintype.card A = 256 := by
  rw [← Fintype.card_congr labelEquiv.toEquiv]
  simp

lemma charL_bijective : Function.Bijective charL := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨charL_injective, ?_⟩
  refine le_antisymm (Fintype.card_le_of_injective _ charL_injective) ?_
  let c : ℤˣ →* ℂ := (Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)
  have hc : Function.Injective c := by
    intro a b h
    have h' : ((a : ℤ) : ℂ) = ((b : ℤ) : ℂ) := h
    exact Units.ext (Int.cast_injective h')
  have h1 : Fintype.card (AddChar A ℤˣ) ≤ Fintype.card (AddChar A ℂ) := by
    refine Fintype.card_le_of_injective (fun ν => c.compAddChar ν) fun ν μ h => ?_
    ext1 a
    exact hc (DFunLike.congr_fun h a)
  have h2 := h1.trans (AddChar.card_addChar_le A ℂ)
  rwa [card_A, show (256 : ℕ) = Fintype.card Label by simp] at h2

noncomputable def charEquiv : Label ≃ AddChar A ℤˣ := Equiv.ofBijective charL charL_bijective

def signChar (l : Label) : AddChar Label ℤ where
  toFun x := (sign (pairing l x) : ℤ)
  map_zero_eq_one' := by rw [pairing_zero_right, sign_zero, Units.val_one]
  map_add_eq_mul' a b := by rw [pairing_add_right, sign_add, Units.val_mul]

lemma sum_sign_pairing (l : Label) :
    ∑ x : Label, (sign (pairing l x) : ℤ) = if l = 0 then 256 else 0 := by
  classical
  have h := AddChar.sum_eq_ite (signChar l)
  have hz : signChar l = 0 ↔ l = 0 := by
    constructor
    · intro h0
      refine eq_of_pairing_eq fun x => sign_injective (Units.ext ?_)
      have := DFunLike.congr_fun h0 x
      have h1 : (sign (pairing 0 x) : ℤ) = 1 := by simp [pairing, sign_zero]
      rw [h1]
      exact this
    · rintro rfl
      ext1 x
      change (sign (pairing 0 x) : ℤ) = 1
      simp [pairing, sign_zero]
  simp only [hz] at h
  have hc : Fintype.card Label = 256 := by simp
  rw [hc] at h
  exact h

lemma sum_char_apply (ν : AddChar A ℤˣ) :
    ∑ a : A, (ν a : ℤ) = if ν = 0 then 256 else 0 := by
  obtain ⟨l, rfl⟩ := charL_bijective.2 ν
  have hz : charL l = 0 ↔ l = 0 := by
    rw [← charL_zero, charL_injective.eq_iff]
  simp only [hz]
  rw [← sum_sign_pairing l]
  refine (Fintype.sum_equiv labelEquiv.toEquiv _ _ fun x => ?_).symm
  simp [charL_apply]

lemma sum_apply_char (a : A) :
    ∑ ν : AddChar A ℤˣ, (ν a : ℤ) = if a = 0 then 256 else 0 := by
  obtain ⟨x, rfl⟩ := labelEquiv.surjective a
  have hz : labelEquiv x = 0 ↔ x = 0 := map_eq_zero_iff _ labelEquiv.injective
  simp only [hz]
  rw [← sum_sign_pairing x]
  refine (Fintype.sum_equiv charEquiv _ _ fun l => ?_).symm
  simp [charEquiv, charL_apply, pairing_comm]

lemma bracket_A_mul_E (ν : AddChar A ℤˣ) (b : A) :
    bracket (0, (b : HGroup)) * E ν = (ν b : ℤ) • E ν := by
  unfold E
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft b) _ _ fun a => ?_
  rw [mul_smul_comm, bracket_mul, smul_smul, Equiv.coe_addLeft]
  have h1 : ((0, (b : HGroup)) : GGroup) + (0, (a : HGroup)) = (0, ((b + a : A) : HGroup)) := by
    simp
  have h2 : (ν b : ℤ) * (ν (b + a) : ℤ) = (ν a : ℤ) := by
    rw [AddChar.map_add_eq_mul, Units.val_mul, ← mul_assoc, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_mul]
  rw [h1, h2]

lemma neg_A (a : A) : -a = a := by
  refine neg_eq_of_add_eq_zero_left (Subtype.ext ?_)
  have := mem_A.1 a.2
  rwa [two_nsmul] at this

lemma invol_E (ν : AddChar A ℤˣ) : invol (E ν) = E ν := by
  unfold E
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_zsmul, invol_bracket]
  have : (-((0, (a : HGroup)) : GGroup)) = (0, (a : HGroup)) := by
    refine Prod.ext neg_zero ?_
    exact congrArg Subtype.val (neg_A a)
  rw [this]

lemma E_mul_E (ν μ : AddChar A ℤˣ) : E ν * E μ = if ν = μ then (256 : ℤ) • E ν else 0 := by
  have h1 : E ν * E μ = (∑ a : A, ((ν + μ) a : ℤ)) • E μ := by
    conv_lhs => arg 1; unfold E
    rw [Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_mul_assoc, bracket_A_mul_E, smul_smul, AddChar.add_apply, Units.val_mul]
  have h2 : ν + μ = 0 ↔ ν = μ := by
    have h3 : μ + μ = 0 := by
      ext1 a
      rw [AddChar.add_apply, Int.units_mul_self, AddChar.zero_apply]
    constructor
    · intro h
      exact add_right_cancel (h.trans h3.symm)
    · rintro rfl
      exact h3
  rw [h1, sum_char_apply]
  simp only [h2]
  split_ifs with h
  · rw [h]
  · exact zero_smul ℤ _

lemma sum_E : ∑ ν : AddChar A ℤˣ, E ν = 256 := by
  unfold E
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, sum_apply_char, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq' Finset.univ (0 : A)]
  have h : ((0, ((0 : A) : HGroup)) : GGroup) = 0 := rfl
  rw [ite_eq_left (Finset.mem_univ _), h, bracket_zero, zsmul_one]
  norm_cast

noncomputable def augHom : GroupRing →ₐ[ℤ] ℤ :=
  AddMonoidAlgebra.lift ℤ ℤ GGroup 1

lemma augHom_bracket (g : GGroup) : augHom (bracket g) = 1 := by
  simp [augHom, bracket, AddMonoidAlgebra.lift_single]

lemma aug_eq (Y : GroupRing) : aug Y = augHom Y := by
  rw [augHom, AddMonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [aug]

lemma augHom_E (ν : AddChar A ℤˣ) : augHom (E ν) = if ν = 0 then 256 else 0 := by
  rw [E, map_sum, ← sum_char_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_zsmul, augHom_bracket, zsmul_one, Int.cast_id]

lemma coeff_mul_invol (X Y : GroupRing) (g : GGroup) :
    (X * invol Y).coeff g = ∑ x : GGroup, X.coeff x * Y.coeff (x - g) := by
  induction Y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add Y Z hY hZ =>
    simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hY, hZ,
      Finset.sum_add_distrib]
  | single m r =>
    have h1 : invol (AddMonoidAlgebra.single m r) = AddMonoidAlgebra.single (-m) r := by
      simp [invol, AddMonoidAlgebra.mapDomain_single]
    rw [h1, AddMonoidAlgebra.coeff_mul_single_apply, neg_neg,
      Finset.sum_eq_single (g + m)]
    · simp
    · intro x _ hx
      have : m ≠ x - g := by
        intro h
        apply hx
        rw [h]
        abel
      simp [this]
    · simp

def HadFn {X : Type*} [AddCommGroup X] [Fintype X] (f : X → ℤ) (u : ℕ) : Prop :=
  (∀ x, f x = 1 ∨ f x = -1) ∧ ∑ x, f x = 2 * u ∧
    (∀ g, g ≠ 0 → ∑ x, f x * f (x - g) = 0) ∧ Fintype.card X = 4 * u ^ 2

section

variable {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]

lemma inter_image_eq (D : Finset X) (g : X) :
    D ∩ D.image (· + g) = Finset.univ.filter fun x => x ∈ D ∧ x - g ∈ D := by
  ext x
  have : (∃ a ∈ D, a + g = x) ↔ x - g ∈ D := by
    constructor
    · rintro ⟨a, ha, rfl⟩
      rwa [add_sub_cancel_right]
    · intro h
      exact ⟨x - g, h, sub_add_cancel _ _⟩
  simp only [Finset.mem_inter, Finset.mem_image, this, Finset.mem_filter, Finset.mem_univ, true_and]

omit [AddCommGroup X] in
lemma sum_indicator (D : Finset X) :
    ∑ x : X, (if x ∈ D then (1 : ℤ) else 0) = D.card := by
  simp

lemma sum_indicator_sub (D : Finset X) (g : X) :
    ∑ x : X, (if x - g ∈ D then (1 : ℤ) else 0) = D.card := by
  rw [← sum_indicator D]
  exact Fintype.sum_equiv (Equiv.subRight g) _ _ fun x => rfl

lemma corr_indicator (D : Finset X) (f : X → ℤ) (hf : ∀ x, f x = if x ∈ D then -1 else 1) (g : X) :
    ∑ x, f x * f (x - g) =
      Fintype.card X - 4 * D.card + 4 * (D ∩ D.image (· + g)).card := by
  have h : ∀ x, f x * f (x - g) = 1 - 2 * (if x ∈ D then (1 : ℤ) else 0)
      - 2 * (if x - g ∈ D then (1 : ℤ) else 0)
      + 4 * (if x ∈ D ∧ x - g ∈ D then (1 : ℤ) else 0) := by
    intro x
    rw [hf, hf]
    by_cases h1 : x ∈ D <;> by_cases h2 : x - g ∈ D <;> simp [h1, h2]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_indicator, sum_indicator_sub, Finset.sum_boole,
    inter_image_eq]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

omit [AddCommGroup X] in
lemma sum_of_indicator (D : Finset X) (f : X → ℤ) (hf : ∀ x, f x = if x ∈ D then -1 else 1) :
    ∑ x, f x = Fintype.card X - 2 * D.card := by
  have h : ∀ x, f x = 1 - 2 * (if x ∈ D then (1 : ℤ) else 0) := by
    intro x
    rw [hf]
    split_ifs <;> rfl
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_indicator]
  simp

lemma le_two_mul_sq (u : ℕ) : u ≤ 2 * u ^ 2 := by
  nlinarith [Nat.le_self_pow two_ne_zero u]

lemma HadFn.isHadamard {f : X → ℤ} {u : ℕ} (hf : HadFn f u) :
    IsHadamardDifferenceSet (Finset.univ.filter fun x => f x = -1) u := by
  obtain ⟨hpm, hsum, hcorr, hcard⟩ := hf
  set D := Finset.univ.filter fun x => f x = -1 with hD
  have hf' : ∀ x, f x = if x ∈ D then -1 else 1 := by
    intro x
    rcases hpm x with h | h <;> simp [hD, h]
  have h1 := sum_of_indicator D f hf'
  rw [hsum, hcard] at h1
  have hk : D.card = 2 * u ^ 2 - u := by
    have := le_two_mul_sq u
    have h2 : (D.card : ℤ) = 2 * u ^ 2 - u := by
      push_cast at h1
      linarith
    zify [this]
    exact h2
  refine ⟨hcard, hk, fun g hg => ?_⟩
  have h3 := corr_indicator D f hf' g
  rw [hcorr g hg, hcard, hk] at h3
  have := le_two_mul_sq u
  have h4 : u ≤ u ^ 2 := Nat.le_self_pow two_ne_zero u
  zify [h4]
  push_cast [Nat.cast_sub this] at h3
  linarith

lemma hadFn_of_isHadamard {D : Finset X} {u : ℕ} (h : IsHadamardDifferenceSet D u) :
    HadFn (fun x => if x ∈ D then -1 else 1) u := by
  obtain ⟨hcard, hk, hl⟩ := h
  have h1 := le_two_mul_sq u
  have h2 : u ≤ u ^ 2 := Nat.le_self_pow two_ne_zero u
  refine ⟨fun x => by dsimp only; split_ifs <;> simp, ?_, fun g hg => ?_, hcard⟩
  · rw [sum_of_indicator D _ fun x => rfl, hcard, hk]
    push_cast [Nat.cast_sub h1]
    ring
  · rw [corr_indicator D _ (fun x => rfl), hcard, hk, hl g hg]
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
    ring

end

theorem lem_sum (Y : AddChar A ℤˣ → GroupRing) (hY : ∀ ν, E ν * Y ν * invol (Y ν) = 9 • E ν)
    (haug : aug (Y 0) = 3)
    (hF : ∀ g, (∑ ν, E ν * Y ν).coeff g = 2 ∨ (∑ ν, E ν * Y ν).coeff g = -2) :
    IsHadamardDifferenceSet (Finset.univ.filter fun g => (∑ ν, E ν * Y ν).coeff g < 0) 192 := by
  classical
  set F := ∑ ν, E ν * Y ν with hFdef
  have hFF : F * invol F = (589824 : ℤ) • 1 := by
    have h1 : ∀ ν μ, E ν * Y ν * invol (E μ * Y μ) = (E ν * E μ) * (Y ν * invol (Y μ)) := by
      intro ν μ
      rw [map_mul, invol_E]
      ring
    have h2 : ∀ ν, ∑ μ, (E ν * E μ) * (Y ν * invol (Y μ)) = (2304 : ℤ) • E ν := by
      intro ν
      simp_rw [E_mul_E, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), smul_mul_assoc, ← mul_assoc, hY,
        ← Nat.cast_smul_eq_nsmul ℤ, smul_smul]
      norm_num
    rw [hFdef, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, h1, h2]
    rw [← Finset.smul_sum, sum_E, zsmul_eq_mul, zsmul_eq_mul]
    norm_num
  have haugF : augHom F = 768 := by
    rw [hFdef, map_sum]
    simp_rw [map_mul, augHom_E, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ (0 : AddChar A ℤˣ), ite_eq_left (Finset.mem_univ _),
      ← aug_eq, haug]
    norm_num
  let f : GGroup → ℤ := fun g => if F.coeff g < 0 then -1 else 1
  have hf : ∀ g, F.coeff g = 2 * f g := by
    intro g
    rcases hF g with h | h <;> simp [f, h]
  have hcardG : Fintype.card GGroup = 4 * 192 ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  have hHad : HadFn f 192 := by
    refine ⟨fun x => by simp only [f]; split_ifs <;> simp, ?_, fun g hg => ?_, hcardG⟩
    · have h1 : ∑ x, F.coeff x = 768 := by rw [← haugF, ← aug_eq]; rfl
      simp_rw [hf, ← Finset.mul_sum] at h1
      push_cast
      linarith
    · have h1 : (F * invol F).coeff g = 0 := by
        have hg' : (0 : GGroup) ≠ g := Ne.symm hg
        rw [hFF, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, ← bracket_zero, coeff_bracket,
          ite_eq_right hg', smul_zero]
      rw [coeff_mul_invol] at h1
      have h2 : ∀ x, F.coeff x * F.coeff (x - g) = 4 * (f x * f (x - g)) := by
        intro x
        rw [hf, hf]
        ring
      simp_rw [h2, ← Finset.mul_sum] at h1
      linarith
  have h := hHad.isHadamard
  have hD : (Finset.univ.filter fun x => f x = -1) = Finset.univ.filter fun g => F.coeff g < 0 := by
    refine Finset.filter_congr fun x _ => ?_
    simp only [f]
    split_ifs with h <;> simp [h]
  rwa [hD] at h

lemma T_eq : T = 1 + bracket (3, 0) + bracket (3, 0) ^ 2 := by
  have h : bracket (3, 0) ^ 2 = bracket (6, 0) := by
    rw [bracket_pow]
    congr 1
  rw [h, T, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    ← add_assoc]
  rfl

lemma bracket_three_pow_three : bracket (3, 0) ^ 3 = 1 := by
  rw [bracket_pow, ← bracket_zero]
  congr 1

lemma invol_T : invol T = T := by
  have h : invol (bracket (3, 0)) = bracket (3, 0) ^ 2 := by
    rw [invol_bracket, bracket_pow]
    exact congrArg bracket (by decide)
  rw [T_eq, map_add, map_add, map_one, map_pow, h]
  linear_combination bracket (3, 0) * bracket_three_pow_three

lemma T_mul_T : T * T = 3 * T := by
  rw [T_eq]
  linear_combination (bracket (3, 0) + 2) * bracket_three_pow_three

lemma bracket_mul_invol (g : GGroup) : bracket g * invol (bracket g) = 1 := by
  rw [invol_bracket, bracket_mul, add_neg_cancel, bracket_zero]

theorem lem_identities (ν : AddChar A ℤˣ) :
    (∀ (g h : GGroup) (ε δ : ℤ), (ε = 1 ∨ ε = -1) → (δ = 1 ∨ δ = -1) →
      E ν * (ε • (bracket g * T) + δ • (bracket h * (3 - T))) *
        invol (ε • (bracket g * T) + δ • (bracket h * (3 - T))) = 9 • E ν) ∧
    (∀ (g : GGroup) (z : HGroup), (∃ a : A, (a : HGroup) = 4 • z ∧ ν a = -1) →
      E ν * (bracket g * (-1 + 2 * bracket (0, z) + 2 * bracket (0, 3 • z))) *
        invol (bracket g * (-1 + 2 * bracket (0, z) + 2 * bracket (0, 3 • z))) = 9 • E ν) := by
  constructor
  · intro g h ε δ hε hδ
    have hε2 : (ε : GroupRing) ^ 2 = 1 := by rcases hε with rfl | rfl <;> simp
    have hδ2 : (δ : GroupRing) ^ 2 = 1 := by rcases hδ with rfl | rfl <;> simp
    have ha := bracket_mul_invol g
    have hb := bracket_mul_invol h
    have hT := T_mul_T
    rw [mul_assoc, nsmul_eq_mul, Nat.cast_ofNat, mul_comm 9 (E ν)]
    congr 1
    simp only [zsmul_eq_mul, map_add, map_mul, map_intCast, map_sub, map_ofNat, invol_T]
    set a := bracket g
    set b := bracket h
    set a' := invol (bracket g)
    set b' := invol (bracket h)
    linear_combination (a * a' * T ^ 2) * hε2 + (b * b' * (3 - T) ^ 2) * hδ2 + T ^ 2 * ha
      + (3 - T) ^ 2 * hb
      + (2 - (ε : GroupRing) * δ * (a * b' + b * a')) * hT
  · rintro g z ⟨a, ha, hν⟩
    set Z := bracket (0, z) with hZ
    have h8 : Z ^ 8 = 1 := by
      rw [hZ, bracket_pow, ← bracket_zero]
      congr 1
      refine Prod.ext (by simp) (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
      · exact (by decide : ∀ x : ZMod 8, 8 • x = 0) (z.1 i)
      · exact (by decide : ∀ x : ZMod 2, 8 • x = 0) (z.2 j)
    have h3 : bracket (0, 3 • z) = Z ^ 3 := by
      rw [hZ, bracket_pow]
      congr 1
    have hZ' : invol Z = Z ^ 7 := by
      have h1 : invol Z * Z = 1 := by rw [mul_comm]; exact bracket_mul_invol _
      linear_combination Z ^ 7 * h1 - invol Z * h8
    have hE4 : E ν * Z ^ 4 = -E ν := by
      have h4 : Z ^ 4 = bracket (0, (a : HGroup)) := by
        rw [hZ, bracket_pow, ha]
        congr 1
      rw [h4, mul_comm, bracket_A_mul_E, hν, Units.val_neg, Units.val_one, neg_one_zsmul]
    have hW : (-1 + 2 * Z + 2 * Z ^ 3) * invol (-1 + 2 * Z + 2 * Z ^ 3) =
        9 + (1 + Z ^ 4) * (4 * Z ^ 2 - 2 * Z - 2 * Z ^ 3) := by
      have h5 : (Z ^ 7) ^ 3 = Z ^ 5 := by linear_combination (Z ^ 13 + Z ^ 5) * h8
      simp only [map_add, map_neg, map_one, map_mul, map_pow, map_ofNat, hZ', h5]
      linear_combination (8 + 4 * Z ^ 2) * h8
    rw [h3, map_mul]
    have hg := bracket_mul_invol g
    calc E ν * (bracket g * (-1 + 2 * Z + 2 * Z ^ 3)) *
          (invol (bracket g) * invol (-1 + 2 * Z + 2 * Z ^ 3))
        = (bracket g * invol (bracket g)) * (E ν *
          ((-1 + 2 * Z + 2 * Z ^ 3) * invol (-1 + 2 * Z + 2 * Z ^ 3))) := by ring
      _ = 9 • E ν := by
        rw [hg, one_mul, hW, nsmul_eq_mul]
        push_cast
        linear_combination (4 * Z ^ 2 - 2 * Z - 2 * Z ^ 3) * hE4

end Lander
