module

public import Lander.GroupRing

@[expose] public section

open Matrix

namespace Lander

def mod3 : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide) (ZMod 3)

lemma mem_triple {p P : Point} : p ∈ triple P ↔ p.2 = P.2 ∧ mod3 p.1 = mod3 P.1 := by
  have h : ∀ a b : ZMod 9, (a = b ∨ a = b + 3 ∨ a = b + 6) ↔ mod3 a = mod3 b := by decide
  obtain ⟨a, x⟩ := p
  obtain ⟨b, y⟩ := P
  simp only [triple, Finset.mem_insert, Finset.mem_singleton, Prod.mk_add_mk, Prod.mk.injEq,
    add_zero, ← h]
  tauto

lemma self_mem_triple (P : Point) : P ∈ triple P := Finset.mem_insert_self _ _

lemma triple_eq_of_mem {p P : Point} (h : p ∈ triple P) : triple p = triple P := by
  rw [mem_triple] at h
  ext q
  rw [mem_triple, mem_triple, h.1, h.2]

def rep (x : U) : HGroup := (fun i => ((x i).val : ZMod 8), 0)

def tilde (P : Point) : GGroup := (P.1, rep P.2)

def cast4 : ZMod 8 →+* ZMod 4 := ZMod.castHom (by decide) (ZMod 4)

def proj : GGroup →+ Point where
  toFun g := (g.1, fun i => cast4 (g.2.1 i))
  map_zero' := Prod.ext rfl (funext fun _ => map_zero cast4)
  map_add' _ _ := Prod.ext rfl (funext fun _ => map_add cast4 _ _)

lemma proj_apply (g : GGroup) : proj g = (g.1, fun i => cast4 (g.2.1 i)) := rfl

lemma cast4_rep (x : ZMod 4) : cast4 (x.val : ZMod 8) = x := by
  revert x
  decide

lemma proj_tilde (P : Point) : proj (tilde P) = P :=
  Prod.ext rfl (funext fun _ => cast4_rep _)

lemma proj_zero_left (b : ZMod 9) : proj (b, 0) = (b, 0) :=
  Prod.ext rfl (funext fun _ => map_zero cast4)

lemma proj_rep (x : U) : proj (0, rep x) = (0, x) :=
  Prod.ext rfl (funext fun _ => cast4_rep _)

def ev (l : Label) (h : HGroup) : ℤ := (sign (pairing l (fun i => quarter (h.1 i), h.2)) : ℤ)

lemma ev_pm (l : Label) (h : HGroup) : ev l h = 1 ∨ ev l h = -1 := by
  rcases Int.units_eq_one_or (sign (pairing l (fun i => quarter (h.1 i), h.2))) with e | e
  · exact Or.inl (by rw [ev, e, Units.val_one])
  · exact Or.inr (by rw [ev, e, Units.val_neg, Units.val_one])

lemma ev_zero (h : HGroup) : ev 0 h = 1 := by
  simp [ev, pairing, sign_zero]

lemma ev_add (l m : Label) (h : HGroup) : ev (l + m) h = ev l h * ev m h := by
  rw [ev, ev, ev, pairing_add_left, sign_add, Units.val_mul]

lemma prod_ev {α : Type*} (S : Finset α) (l : α → Label) (h : HGroup) :
    ∏ j ∈ S, ev (l j) h = ev (∑ j ∈ S, l j) h := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ev_zero]
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ev_add]

lemma signed_sum {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.card = 4) (e : α → ℤ)
    (he : ∀ j ∈ S, e j = 1 ∨ e j = -1) (l : α → Label) (hl : ∑ j ∈ S, l j = 0)
    (hp : ∏ j ∈ S, e j = -1) (h : HGroup) :
    ∑ j ∈ S, e j * ev (l j) h = 2 ∨ ∑ j ∈ S, e j * ev (l j) h = -2 := by
  have hf : ∀ j ∈ S, e j * ev (l j) h = 1 ∨ e j * ev (l j) h = -1 := by
    intro j hj
    rcases he j hj with a | a <;> rcases ev_pm (l j) h with b | b <;> simp [a, b]
  have hprod : ∏ j ∈ S, e j * ev (l j) h = -1 := by
    rw [Finset.prod_mul_distrib, hp, prod_ev, hl, ev_zero, mul_one]
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.1 hS
  have ha := hf a (by simp)
  have hb := hf b (by simp)
  have hc := hf c (by simp)
  have hd := hf d (by simp)
  rw [Finset.prod_insert (by simp [hab, hac, had]), Finset.prod_insert (by simp [hbc, hbd]),
    Finset.prod_insert (by simp [hcd]), Finset.prod_singleton] at hprod
  rw [Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_insert (by simp [hcd]), Finset.sum_singleton]
  generalize e a * ev (l a) h = x at *
  generalize e b * ev (l b) h = y at *
  generalize e c * ev (l c) h = z at *
  generalize e d * ev (l d) h = w at *
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> omega

lemma marked_sum (l₀ : Label) (l : Fin 3 → Label) (hl : ∑ k, l k = l₀) (h : HGroup) :
    ev l₀ h - ∑ k, ev (l k) h = 2 ∨ ev l₀ h - ∑ k, ev (l k) h = -2 := by
  have h2 : l₀ + l₀ = 0 := ZModModule.add_self l₀
  have := signed_sum (Finset.univ : Finset (Fin 4)) rfl ![1, -1, -1, -1] (by decide)
    ![l₀, l 0, l 1, l 2] (by
      rw [Fin.sum_univ_four]
      change l₀ + l 0 + l 1 + l 2 = 0
      rw [← h2]
      conv_rhs => arg 2; rw [← hl]
      rw [Fin.sum_univ_three, ← add_assoc, ← add_assoc]) (by decide) h
  have e : ∑ j : Fin 4, ![1, -1, -1, -1] j * ev (![l₀, l 0, l 1, l 2] j) h =
      ev l₀ h - ∑ k, ev (l k) h := by
    rw [Fin.sum_univ_four, Fin.sum_univ_three]
    change 1 * ev l₀ h + (-1) * ev (l 0) h + (-1) * ev (l 1) h + (-1) * ev (l 2) h = _
    ring
  rwa [e] at this

lemma coeff_E (l : Label) (y : GGroup) :
    (E (charL l)).coeff y = if proj y = 0 then ev l y.2 else 0 := by
  have hA : ∀ h : HGroup, h ∈ A ↔ ∀ i, cast4 (h.1 i) = 0 := by
    intro h
    have h8 : ∀ x : ZMod 8, 2 • x = 0 ↔ cast4 x = 0 := by decide
    have h2 : ∀ x : ZMod 2, 2 • x = 0 := by decide
    constructor
    · intro hh i
      exact (h8 _).1 (congrFun (congrArg Prod.fst (mem_A.1 hh)) i)
    · intro hh
      exact mem_A.2 (Prod.ext (funext fun i => (h8 _).2 (hh i)) (funext fun j => h2 _))
  have hcoeff : (E (charL l)).coeff y =
      ∑ a : A, (charL l a : ℤ) * if ((0, (a : HGroup)) : GGroup) = y then 1 else 0 := by
    rw [E, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_bracket, smul_eq_mul]
  rw [hcoeff]
  split_ifs with h
  · have h1 : y.1 = 0 := congrArg Prod.fst h
    have h2 : y.2 ∈ A := (hA _).2 fun i => congrFun (congrArg Prod.snd h) i
    rw [Finset.sum_eq_single (⟨y.2, h2⟩ : A)]
    · have h3 : ((0, ((⟨y.2, h2⟩ : A) : HGroup)) : GGroup) = y := Prod.ext h1.symm rfl
      rw [ite_eq_left h3, mul_one]
      rfl
    · intro a _ ha
      rw [ite_eq_right, mul_zero]
      intro e
      exact ha (Subtype.ext (congrArg Prod.snd e))
    · simp
  · refine Finset.sum_eq_zero fun a _ => ?_
    rw [ite_eq_right, mul_zero]
    rintro rfl
    exact h (Prod.ext rfl (funext fun i => (hA _).1 a.2 i))

lemma coeff_E_bracket (l : Label) (x g : GGroup) :
    (E (charL l) * bracket x).coeff g = if proj g = proj x then ev l (g.2 - x.2) else 0 := by
  rw [coeff_mul_bracket, coeff_E, map_sub]
  simp only [sub_eq_zero, Prod.snd_sub]

def off (g : GGroup) : HGroup := g.2 - rep (proj g).2

lemma coeff_E_tilde (l : Label) (P : Point) (g : GGroup) :
    (E (charL l) * bracket (tilde P)).coeff g = if proj g = P then ev l (off g) else 0 := by
  rw [coeff_E_bracket, proj_tilde]
  split_ifs with h
  · rw [off, h]
    rfl
  · rfl

lemma T_three : T = 1 + bracket (3, 0) + bracket (6, 0) := by
  rw [T, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    ← add_assoc]
  rfl

lemma bracket_tilde_shift (P : Point) (b : ZMod 9) :
    bracket (tilde P) * bracket (b, 0) = bracket (tilde (P + (b, 0))) := by
  rw [bracket_mul]
  refine congrArg bracket (Prod.ext rfl ?_)
  change rep P.2 + 0 = rep (P.2 + 0)
  rw [add_zero, add_zero]

lemma coeff_E_tilde_T (l : Label) (P : Point) (g : GGroup) :
    (E (charL l) * (bracket (tilde P) * T)).coeff g =
      if proj g ∈ triple P then ev l (off g) else 0 := by
  have h3 : P + (3, 0) ≠ P := fun h => by
    have := congrArg Prod.fst h
    simp only [Prod.fst_add, add_eq_left] at this
    exact absurd this (by decide)
  have h6 : P + (6, 0) ≠ P := fun h => by
    have := congrArg Prod.fst h
    simp only [Prod.fst_add, add_eq_left] at this
    exact absurd this (by decide)
  have h36 : P + (6, 0) ≠ P + (3, 0) := fun h => by
    have := congrArg Prod.fst (add_left_cancel h)
    exact absurd this (by decide)
  rw [T_three]
  simp only [mul_add, mul_one]
  rw [bracket_tilde_shift, bracket_tilde_shift, AddMonoidAlgebra.coeff_add,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, coeff_E_tilde, coeff_E_tilde,
    coeff_E_tilde]
  simp only [triple, Finset.mem_insert, Finset.mem_singleton]
  by_cases a : proj g = P
  · simp [a, h3.symm, h6.symm]
  · by_cases b : proj g = P + (3, 0)
    · simp [b, h3, h36.symm]
    · simp [a, b]

noncomputable def termOne (P : Point) : GroupRing := bracket (tilde P) * (3 - 2 * T)

noncomputable def termTwo (Q R : Point) (e : ℤ) : GroupRing :=
  bracket (tilde R) * (T - 3) + e • (bracket (tilde Q) * T)

noncomputable def termPair (M : Point) (d : U) : GroupRing :=
  bracket (tilde M) * (-1 + 2 * bracket (0, rep d) + 2 * bracket (0, 3 • rep d))

lemma coeff_termOne (l : Label) (P : Point) (g : GGroup) :
    (E (charL l) * termOne P).coeff g =
      if proj g ∈ triple P then (if proj g = P then 1 else -2) * ev l (off g) else 0 := by
  have h : E (charL l) * termOne P = (3 : ℤ) • (E (charL l) * bracket (tilde P)) -
      (2 : ℤ) • (E (charL l) * (bracket (tilde P) * T)) := by
    simp only [termOne, zsmul_eq_mul, Int.cast_ofNat]
    ring
  rw [h, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_smul,
    AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, Finsupp.smul_apply, coeff_E_tilde,
    coeff_E_tilde_T]
  by_cases a : proj g = P
  · simp only [a, self_mem_triple, ite_true, smul_eq_mul]
    ring
  · split_ifs <;> simp

lemma coeff_termTwo (l : Label) (Q R : Point) (e : ℤ) (g : GGroup) :
    (E (charL l) * termTwo Q R e).coeff g =
      (if proj g ∈ triple R then (if proj g = R then -2 else 1) * ev l (off g) else 0) +
      (if proj g ∈ triple Q then e * ev l (off g) else 0) := by
  have h : E (charL l) * termTwo Q R e = E (charL l) * (bracket (tilde R) * T) -
      (3 : ℤ) • (E (charL l) * bracket (tilde R)) + e • (E (charL l) * (bracket (tilde Q) * T)) := by
    simp only [termTwo, zsmul_eq_mul, Int.cast_ofNat]
    ring
  rw [h, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
    Finsupp.sub_apply, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, Finsupp.smul_apply, coeff_E_tilde, coeff_E_tilde_T, coeff_E_tilde_T]
  congr 1
  · by_cases a : proj g = R
    · simp only [a, self_mem_triple, ite_true, smul_eq_mul]
      ring
    · split_ifs <;> simp
  · split_ifs <;> simp

lemma coeff_termPair (l : Label) (M : Point) (d : U) (g : GGroup) :
    (E (charL l) * termPair M d).coeff g =
      (if proj g = M then -ev l (off g) else 0) +
      (if proj g = M + (0, d) then 2 * ev l (g.2 - (rep M.2 + rep d)) else 0) +
      (if proj g = M - (0, d) then 2 * ev l (g.2 - (rep M.2 + 3 • rep d)) else 0) := by
  have h : E (charL l) * termPair M d = -(E (charL l) * bracket (tilde M)) +
      (2 : ℤ) • (E (charL l) * bracket (tilde M + (0, rep d))) +
      (2 : ℤ) • (E (charL l) * bracket (tilde M + (0, 3 • rep d))) := by
    simp only [termPair, ← bracket_mul, zsmul_eq_mul, Int.cast_ofNat]
    ring
  have h1 : proj (tilde M + (0, rep d)) = M + (0, d) := by
    rw [map_add, proj_tilde, proj_rep]
  have h3 : proj (tilde M + (0, 3 • rep d)) = M - (0, d) := by
    have e : ((0, 3 • rep d) : GGroup) = 3 • (0, rep d) :=
      Prod.ext (by simp) rfl
    have e4 : (3 : ℕ) • ((0, d) : Point) = -(0, d) := by
      refine Prod.ext (by simp) (funext fun i => ?_)
      exact (by decide : ∀ x : ZMod 4, 3 • x = -x) (d i)
    rw [map_add, proj_tilde, e, map_nsmul, proj_rep, e4, sub_eq_add_neg]
  rw [h, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg,
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.neg_apply, AddMonoidAlgebra.coeff_smul,
    AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, Finsupp.smul_apply, coeff_E_tilde,
    coeff_E_bracket, coeff_E_bracket, h1, h3]
  congr 1
  · congr 1
    · split_ifs <;> simp
    · split_ifs
      · rfl
      · exact smul_zero _
  · split_ifs
    · rfl
    · exact smul_zero _

lemma augHom_T : augHom T = 3 := by
  rw [T_three, map_add, map_add, map_one, augHom_bracket, augHom_bracket]
  rfl

lemma norm_termOne (l : Label) (P : Point) :
    E (charL l) * termOne P * invol (termOne P) = 9 • E (charL l) := by
  have h : termOne P = (-1 : ℤ) • (bracket (tilde P) * T) +
      (1 : ℤ) • (bracket (tilde P) * (3 - T)) := by
    simp only [termOne, neg_smul, one_smul]
    ring
  rw [h]
  exact (lem_identities (charL l)).1 _ _ _ _ (Or.inr rfl) (Or.inl rfl)

lemma norm_termTwo (l : Label) (Q R : Point) (e : ℤ) (he : e = 1 ∨ e = -1) :
    E (charL l) * termTwo Q R e * invol (termTwo Q R e) = 9 • E (charL l) := by
  have h : termTwo Q R e = e • (bracket (tilde Q) * T) +
      (-1 : ℤ) • (bracket (tilde R) * (3 - T)) := by
    simp only [termTwo, neg_smul, one_smul]
    ring
  rw [h]
  exact (lem_identities (charL l)).1 _ _ _ _ he (Or.inr rfl)

lemma norm_termPair (l : Label) (M : Point) (d : U) (hd : l.1 ⬝ᵥ red d = 1) :
    E (charL l) * termPair M d * invol (termPair M d) = 9 • E (charL l) := by
  refine (lem_identities (charL l)).2 _ _ ⟨labelEquiv (red d, 0), ?_, ?_⟩
  · refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · exact (by decide : ∀ x : ZMod 4, four (x.val : ZMod 2) = 4 • (x.val : ZMod 8)) (d i)
    · exact (nsmul_zero _).symm
  · have h1 : pairing l (red d, 0) = 1 := by simp [pairing, hd]
    rw [charL_apply, AddEquiv.symm_apply_apply, h1]
    rfl

lemma partition_pm2 {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (P : I → Point) (Q R : J → Point) (ε : J → ℤ)
    (νI : I → Label) (νJ : J → Label)
    (νpair : (I ⊕ J × Fin 2) × Fin 3 → Label) (d : (I ⊕ J × Fin 2) × Fin 3 → U)
    (hdistinct : Function.Injective (Sum.elim (fun i => triple (P i)) fun j => triple (R j)))
    (haux : ∀ j, (∀ i, triple (Q j) ≠ triple (P i)) ∧ ∀ j', triple (Q j) ≠ triple (R j'))
    (hfour : ∀ j,
      (Finset.univ.filter fun j' => triple (Q j') = triple (Q j)).card = 4 ∧
      (∑ j' ∈ Finset.univ.filter (fun j' => triple (Q j') = triple (Q j)), νJ j') = 0 ∧
      (∏ j' ∈ Finset.univ.filter (fun j' => triple (Q j') = triple (Q j)), ε j') = -1)
    (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (horder : ∀ m, addOrderOf (d m) = 4)
    (hdisjoint : Pairwise (Function.onFun Disjoint fun m => pair (markedPoint P R m.1) (0, d m)))
    (hcover : Finset.univ.biUnion (fun m => pair (markedPoint P R m.1) (0, d m)) =
      (Finset.univ.biUnion (fun i => triple (P i)) ∪ Finset.univ.biUnion (fun j => triple (R j)) ∪
        Finset.univ.biUnion (fun j => triple (Q j)))ᶜ)
    (hsum : ∀ M, ∑ k, νpair (M, k) = Sum.elim νI (fun m => νJ m.1) M)
    (p : Point) (o : HGroup) (w₁ w₃ : (I ⊕ J × Fin 2) × Fin 3 → HGroup) (s : ℤ)
    (hs : s =
      (∑ i, if p ∈ triple (P i) then (if p = P i then 1 else -2) * ev (νI i) o else 0) +
      (∑ j, ((if p ∈ triple (R j) then (if p = R j then -2 else 1) * ev (νJ j) o else 0) +
        (if p ∈ triple (Q j) then ε j * ev (νJ j) o else 0))) +
      ∑ m, ((if p = markedPoint P R m.1 then -ev (νpair m) o else 0) +
        (if p = markedPoint P R m.1 + (0, d m) then 2 * ev (νpair m) (w₁ m) else 0) +
        (if p = markedPoint P R m.1 - (0, d m) then 2 * ev (νpair m) (w₃ m) else 0))) :
    s = 2 ∨ s = -2 := by
  rw [hs]
  have hmI : ∀ i, markedPoint P R (Sum.inl i) = P i := fun _ => rfl
  have hmJ : ∀ j n, markedPoint P R (Sum.inr (j, n)) = R j + (![3, 6] n, 0) := fun _ _ => rfl
  have hmJmem : ∀ j n, markedPoint P R (Sum.inr (j, n)) ∈ triple (R j) := by
    intro j n
    rw [hmJ, mem_triple]
    refine ⟨add_zero _, ?_⟩
    change mod3 ((R j).1 + ![3, 6] n) = mod3 (R j).1
    rw [map_add, (by decide : ∀ n : Fin 2, mod3 (![3, 6] n) = 0) n, add_zero]
  have hPP : ∀ i i', p ∈ triple (P i) → p ∈ triple (P i') → i = i' := by
    intro i i' h h'
    exact Sum.inl_injective (hdistinct ((triple_eq_of_mem h).symm.trans (triple_eq_of_mem h')))
  have hRR : ∀ j j', p ∈ triple (R j) → p ∈ triple (R j') → j = j' := by
    intro j j' h h'
    exact Sum.inr_injective (hdistinct ((triple_eq_of_mem h).symm.trans (triple_eq_of_mem h')))
  have hPR : ∀ i j, p ∈ triple (P i) → p ∉ triple (R j) := by
    intro i j h h'
    exact Sum.inl_ne_inr
      (hdistinct ((triple_eq_of_mem h).symm.trans (triple_eq_of_mem h')))
  have hPQ : ∀ i j, p ∈ triple (P i) → p ∉ triple (Q j) := by
    intro i j h h'
    exact (haux j).1 i ((triple_eq_of_mem h').symm.trans (triple_eq_of_mem h))
  have hRQ : ∀ i j, p ∈ triple (R i) → p ∉ triple (Q j) := by
    intro i j h h'
    exact (haux j).2 i ((triple_eq_of_mem h').symm.trans (triple_eq_of_mem h))
  have hmem : ∀ x, x ∈ Finset.univ.biUnion (fun m => pair (markedPoint P R m.1) (0, d m)) ↔
      (∀ i, x ∉ triple (P i)) ∧ (∀ j, x ∉ triple (R j)) ∧ ∀ j, x ∉ triple (Q j) := by
    intro x
    rw [hcover]
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      not_or, not_exists, and_assoc]
  have hchosen : (∃ i, p ∈ triple (P i)) ∨ (∃ j, p ∈ triple (R j)) ∨ (∃ j, p ∈ triple (Q j)) →
      ∀ m, p ≠ markedPoint P R m.1 + (0, d m) ∧ p ≠ markedPoint P R m.1 - (0, d m) := by
    intro h m
    have hn : p ∉ Finset.univ.biUnion (fun m => pair (markedPoint P R m.1) (0, d m)) := by
      rw [hmem]
      rintro ⟨h1, h2, h3⟩
      rcases h with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
      · exact h1 i hi
      · exact h2 j hj
      · exact h3 j hj
    refine ⟨fun e => hn ?_, fun e => hn ?_⟩
    · exact Finset.mem_biUnion.2 ⟨m, Finset.mem_univ _, Finset.mem_insert.2 (Or.inl e)⟩
    · exact Finset.mem_biUnion.2 ⟨m, Finset.mem_univ _,
        Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 e))⟩
  have hpairsum : ∀ M₀, (∀ M, p = markedPoint P R M ↔ M = M₀) →
      (∑ m : (I ⊕ J × Fin 2) × Fin 3, if p = markedPoint P R m.1 then -ev (νpair m) o else 0) =
        -∑ k, ev (νpair (M₀, k)) o := by
    intro M₀ h
    rw [Fintype.sum_prod_type, Finset.sum_eq_single M₀]
    · rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => ite_eq_left ((h M₀).2 rfl)
    · intro M _ hM
      exact Finset.sum_eq_zero fun k _ => ite_eq_right fun e => hM ((h M).1 e)
    · simp
  by_cases hcI : ∃ i, p ∈ triple (P i)
  · obtain ⟨i₀, hi₀⟩ := hcI
    have h1 : (∑ i, if p ∈ triple (P i) then (if p = P i then 1 else -2) * ev (νI i) o else 0) =
        (if p = P i₀ then 1 else -2) * ev (νI i₀) o := by
      rw [Finset.sum_eq_single i₀]
      · rw [ite_eq_left hi₀]
      · exact fun i _ hi => ite_eq_right fun h => hi (hPP i i₀ h hi₀)
      · simp
    have h2 : (∑ j, ((if p ∈ triple (R j) then (if p = R j then -2 else 1) * ev (νJ j) o else 0) +
        (if p ∈ triple (Q j) then ε j * ev (νJ j) o else 0))) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [ite_eq_right (hPR _ j hi₀), ite_eq_right (hPQ _ j hi₀), add_zero]
    have h3 : ∀ m : (I ⊕ J × Fin 2) × Fin 3,
        (if p = markedPoint P R m.1 then -ev (νpair m) o else 0) +
        (if p = markedPoint P R m.1 + (0, d m) then
          2 * ev (νpair m) (w₁ m) else 0) +
        (if p = markedPoint P R m.1 - (0, d m) then
          2 * ev (νpair m) (w₃ m) else 0) =
        if p = markedPoint P R m.1 then -ev (νpair m) o else 0 := by
      intro m
      have h := hchosen (Or.inl ⟨i₀, hi₀⟩) m
      rw [ite_eq_right h.1, ite_eq_right h.2, add_zero, add_zero]
    rw [h1, h2, add_zero, Finset.sum_congr rfl fun m _ => h3 m]
    have honly : ∀ M, p = markedPoint P R M → M = Sum.inl i₀ ∧ p = P i₀ := by
      rintro (i | ⟨j, n⟩) h
      · rw [hmI] at h
        have : i = i₀ := hPP i i₀ (h ▸ self_mem_triple _) hi₀
        subst this
        exact ⟨rfl, h⟩
      · exact absurd (h ▸ hmJmem j n) (hPR _ j hi₀)
    by_cases h : p = P i₀
    · have hM : ∀ M, p = markedPoint P R M ↔ M = Sum.inl i₀ := fun M =>
        ⟨fun e => (honly M e).1, fun e => by rw [e, hmI, h]⟩
      rw [hpairsum _ hM, ite_eq_left h, one_mul, ← sub_eq_add_neg]
      exact marked_sum (νI i₀) (fun k => νpair (Sum.inl i₀, k)) (hsum (Sum.inl i₀)) o
    · rw [Finset.sum_eq_zero fun m _ => ite_eq_right fun e => h (honly _ e).2, ite_eq_right h, add_zero]
      rcases ev_pm (νI i₀) o with e | e <;> simp [e]
  · have h1 : (∑ i, if p ∈ triple (P i) then (if p = P i then 1 else -2) * ev (νI i) o
        else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hcI ⟨i, h⟩
    have hmarkedI : ∀ i, p ≠ markedPoint P R (Sum.inl i) := by
      intro i h
      rw [hmI] at h
      exact hcI ⟨i, h ▸ self_mem_triple _⟩
    rw [h1, zero_add]
    by_cases hcR : ∃ j, p ∈ triple (R j)
    · obtain ⟨j₀, hj₀⟩ := hcR
      have h2 : (∑ j, ((if p ∈ triple (R j) then (if p = R j then -2 else 1) * ev (νJ j) o
          else 0) + (if p ∈ triple (Q j) then ε j * ev (νJ j) o else 0))) =
          (if p = R j₀ then -2 else 1) * ev (νJ j₀) o := by
        rw [Finset.sum_eq_single j₀]
        · rw [ite_eq_left hj₀, ite_eq_right (hRQ _ _ hj₀), add_zero]
        · intro j _ hj
          rw [ite_eq_right fun h => hj (hRR j j₀ h hj₀), ite_eq_right (hRQ _ _ hj₀), add_zero]
        · simp
      have h3 : ∀ m : (I ⊕ J × Fin 2) × Fin 3,
          (if p = markedPoint P R m.1 then -ev (νpair m) o else 0) +
          (if p = markedPoint P R m.1 + (0, d m) then
            2 * ev (νpair m) (w₁ m) else 0) +
          (if p = markedPoint P R m.1 - (0, d m) then
            2 * ev (νpair m) (w₃ m) else 0) =
          if p = markedPoint P R m.1 then -ev (νpair m) o else 0 := by
        intro m
        have h := hchosen (Or.inr (Or.inl ⟨j₀, hj₀⟩)) m
        rw [ite_eq_right h.1, ite_eq_right h.2, add_zero, add_zero]
      rw [h2, Finset.sum_congr rfl fun m _ => h3 m]
      have honly : ∀ M, p = markedPoint P R M → ∃ n, M = Sum.inr (j₀, n) ∧ p = R j₀ + (![3, 6] n, 0) := by
        rintro (i | ⟨j, n⟩) h
        · exact absurd h (hmarkedI i)
        · have : j = j₀ := hRR j j₀ (h ▸ hmJmem j n) hj₀
          subst this
          exact ⟨n, rfl, h.trans (hmJ _ _)⟩
      have hne : ∀ n : Fin 2, R j₀ + (![3, 6] n, 0) ≠ R j₀ := by
        intro n h
        have := congrArg Prod.fst h
        simp only [Prod.fst_add, add_eq_left] at this
        exact (by decide : ∀ n : Fin 2, (![3, 6] n : ZMod 9) ≠ 0) n this
      by_cases h : p = R j₀
      · rw [ite_eq_left h, Finset.sum_eq_zero, add_zero]
        · rcases ev_pm (νJ j₀) o with e | e <;> simp [e]
        · intro m _
          refine ite_eq_right fun e => ?_
          obtain ⟨n, -, hn⟩ := honly _ e
          exact hne n (hn.symm.trans h)
      · have hn : ∃ n : Fin 2, p = R j₀ + (![3, 6] n, 0) := by
          have h' := hj₀
          simp only [triple, Finset.mem_insert, Finset.mem_singleton] at h'
          rcases h' with e | e | e
          · exact absurd e h
          · exact ⟨0, e⟩
          · exact ⟨1, e⟩
        obtain ⟨n, hn⟩ := hn
        have hM : ∀ M, p = markedPoint P R M ↔ M = Sum.inr (j₀, n) := by
          intro M
          constructor
          · intro e
            obtain ⟨n', hM, hn'⟩ := honly M e
            have h36 := congrArg Prod.fst (add_left_cancel (hn.symm.trans hn'))
            have : n = n' := (by decide : ∀ a b : Fin 2,
              (![3, 6] a : ZMod 9) = ![3, 6] b → a = b) n n' h36
            rw [hM, this]
          · rintro rfl
            rw [hmJ]
            exact hn
        rw [hpairsum _ hM, ite_eq_right h, one_mul, ← sub_eq_add_neg]
        exact marked_sum (νJ j₀) (fun k => νpair (Sum.inr (j₀, n), k)) (hsum (Sum.inr (j₀, n))) o
    · have hmarkedJ : ∀ M, p ≠ markedPoint P R M := by
        rintro (i | ⟨j, n⟩) h
        · exact hmarkedI i h
        · exact hcR ⟨j, h ▸ hmJmem j n⟩
      have h2 : (∑ j, ((if p ∈ triple (R j) then (if p = R j then -2 else 1) * ev (νJ j) o
          else 0) + (if p ∈ triple (Q j) then ε j * ev (νJ j) o else 0))) =
          ∑ j, if p ∈ triple (Q j) then ε j * ev (νJ j) o else 0 :=
        Finset.sum_congr rfl fun j _ => by rw [ite_eq_right fun h => hcR ⟨j, h⟩, zero_add]
      rw [h2]
      by_cases hcQ : ∃ j, p ∈ triple (Q j)
      · obtain ⟨j₀, hj₀⟩ := hcQ
        have h3 : ∀ m : (I ⊕ J × Fin 2) × Fin 3,
            (if p = markedPoint P R m.1 then -ev (νpair m) o else 0) +
            (if p = markedPoint P R m.1 + (0, d m) then
              2 * ev (νpair m) (w₁ m) else 0) +
            (if p = markedPoint P R m.1 - (0, d m) then
              2 * ev (νpair m) (w₃ m) else 0) = 0 := by
          intro m
          have h := hchosen (Or.inr (Or.inr ⟨j₀, hj₀⟩)) m
          rw [ite_eq_right (hmarkedJ _), ite_eq_right h.1, ite_eq_right h.2, add_zero, add_zero]
        rw [Finset.sum_eq_zero fun m _ => h3 m, add_zero, ← Finset.sum_filter]
        have hS : (Finset.univ.filter fun j => p ∈ triple (Q j)) =
            Finset.univ.filter fun j => triple (Q j) = triple (Q j₀) := by
          refine Finset.filter_congr fun j _ => ?_
          constructor
          · intro h
            exact (triple_eq_of_mem h).symm.trans (triple_eq_of_mem hj₀)
          · intro h
            rwa [h]
        rw [hS]
        exact signed_sum (Finset.univ.filter fun j => triple (Q j) = triple (Q j₀)) (hfour j₀).1 ε
          (fun j _ => hε j) νJ (hfour j₀).2.1 (hfour j₀).2.2 o
      · have h3 : (∑ j, if p ∈ triple (Q j) then ε j * ev (νJ j) o else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hcQ ⟨j, h⟩
        rw [h3, zero_add]
        have hin : p ∈ Finset.univ.biUnion (fun m => pair (markedPoint P R m.1) (0, d m)) :=
          (hmem p).2 ⟨fun i h => hcI ⟨i, h⟩, fun j h => hcR ⟨j, h⟩, fun j h => hcQ ⟨j, h⟩⟩
        obtain ⟨m₀, -, hm₀⟩ := Finset.mem_biUnion.1 hin
        have huniq : ∀ m, m ≠ m₀ → p ∉ pair (markedPoint P R m.1) (0, d m) := fun m hm h =>
          Finset.disjoint_left.1 (hdisjoint hm) h hm₀
        rw [Finset.sum_eq_single m₀]
        · have hne : markedPoint P R m₀.1 + (0, d m₀) ≠ markedPoint P R m₀.1 - (0, d m₀) := by
            intro h
            rw [sub_eq_add_neg] at h
            have h1 := congrArg Prod.snd (add_left_cancel h)
            have h2 : 2 • d m₀ = 0 := by
              rw [two_nsmul]
              nth_rw 2 [show d m₀ = -d m₀ from h1]
              exact add_neg_cancel _
            have h4 := addOrderOf_dvd_of_nsmul_eq_zero h2
            rw [horder] at h4
            exact absurd h4 (by decide)
          rw [ite_eq_right (hmarkedJ _), zero_add]
          rcases Finset.mem_insert.1 hm₀ with h | h
          · rw [ite_eq_left h, ite_eq_right fun e => hne (h.symm.trans e), add_zero]
            rcases ev_pm (νpair m₀) (w₁ m₀) with e | e <;>
              simp [e]
          · rw [Finset.mem_singleton] at h
            rw [ite_eq_right fun e => hne (e.symm.trans h), ite_eq_left h, zero_add]
            rcases ev_pm (νpair m₀) (w₃ m₀) with e | e <;>
              simp [e]
        · intro m _ hm
          have h := huniq m hm
          simp only [pair, Finset.mem_insert, Finset.mem_singleton, not_or] at h
          rw [ite_eq_right (hmarkedJ _), ite_eq_right h.1, ite_eq_right h.2, add_zero, add_zero]
        · simp

theorem prop_partition {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (P : I → Point) (Q R : J → Point) (ε : J → ℤ)
    (νI : I → Label) (νJ : J → Label)
    (νpair : (I ⊕ J × Fin 2) × Fin 3 → Label) (d : (I ⊕ J × Fin 2) × Fin 3 → U)
    (hdistinct : Function.Injective (Sum.elim (fun i => triple (P i)) fun j => triple (R j)))
    (haux : ∀ j, (∀ i, triple (Q j) ≠ triple (P i)) ∧ ∀ j', triple (Q j) ≠ triple (R j'))
    (hfour : ∀ j,
      (Finset.univ.filter fun j' => triple (Q j') = triple (Q j)).card = 4 ∧
      (∑ j' ∈ Finset.univ.filter (fun j' => triple (Q j') = triple (Q j)), νJ j') = 0 ∧
      (∏ j' ∈ Finset.univ.filter (fun j' => triple (Q j') = triple (Q j)), ε j') = -1)
    (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (horder : ∀ m, addOrderOf (d m) = 4)
    (hdisjoint : Pairwise (Function.onFun Disjoint fun m => pair (markedPoint P R m.1) (0, d m)))
    (hcover : Finset.univ.biUnion (fun m => pair (markedPoint P R m.1) (0, d m)) =
      (Finset.univ.biUnion (fun i => triple (P i)) ∪ Finset.univ.biUnion (fun j => triple (R j)) ∪
        Finset.univ.biUnion (fun j => triple (Q j)))ᶜ)
    (hdirection : ∀ m, (νpair m).1 ⬝ᵥ red (d m) = 1)
    (hsum : ∀ M, ∑ k, νpair (M, k) = Sum.elim νI (fun m => νJ m.1) M)
    (honce : Function.Bijective (Sum.elim (Sum.elim νI νJ) νpair))
    (hprincipal : ∃ j, νJ j = 0 ∧ ε j = 1) :
    ∃ D : Finset GGroup, IsHadamardDifferenceSet D 192 := by
  let term : (I ⊕ J) ⊕ (I ⊕ J × Fin 2) × Fin 3 → GroupRing :=
    Sum.elim (Sum.elim (fun i => termOne (P i)) fun j => termTwo (Q j) (R j) (ε j))
      fun m => termPair (markedPoint P R m.1) (d m)
  set label := Sum.elim (Sum.elim νI νJ) νpair with hlabel
  let idx := (Equiv.ofBijective label honce).trans charEquiv
  let Y : AddChar A ℤˣ → GroupRing := fun ν => term (idx.symm ν)
  have hidx : ∀ s, idx s = charL (label s) := fun s => rfl
  have hY : ∀ ν, E ν * Y ν * invol (Y ν) = 9 • E ν := by
    intro ν
    obtain ⟨s, rfl⟩ := idx.surjective ν
    have e : Y (idx s) = term s := congrArg term (idx.symm_apply_apply s)
    rw [e, hidx]
    rcases s with (i | j) | m
    · exact norm_termOne _ _
    · exact norm_termTwo _ _ _ _ (hε j)
    · exact norm_termPair _ _ _ (hdirection m)
  have haug : aug (Y 0) = 3 := by
    obtain ⟨j, hj, hej⟩ := hprincipal
    have h0 : idx (Sum.inl (Sum.inr j)) = 0 := by
      rw [hidx]
      change charL (νJ j) = 0
      rw [hj, charL_zero]
    have e : Y 0 = termTwo (Q j) (R j) (ε j) := by
      change term (idx.symm 0) = _
      rw [← h0, Equiv.symm_apply_apply]
      rfl
    rw [e, aug_eq, termTwo, hej, one_smul, map_add, map_mul, map_mul, map_sub, augHom_bracket,
      augHom_bracket, augHom_T, map_ofNat]
    norm_num
  have hF : ∀ g, (∑ ν, E ν * Y ν).coeff g = 2 ∨ (∑ ν, E ν * Y ν).coeff g = -2 := by
    intro g
    refine partition_pm2 P Q R ε νI νJ νpair d hdistinct haux hfour hε horder
      hdisjoint hcover hsum (proj g) (off g)
      (fun m => g.2 - (rep (markedPoint P R m.1).2 + rep (d m)))
      (fun m => g.2 - (rep (markedPoint P R m.1).2 + 3 • rep (d m))) _ ?_
    have h1 : ∑ ν, E ν * Y ν = ∑ s, E (charL (label s)) * term s := by
      refine (Fintype.sum_equiv idx _ _ fun s => ?_).symm
      change _ = E (idx s) * term (idx.symm (idx s))
      rw [Equiv.symm_apply_apply, hidx]
    rw [h1, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    refine congr (congrArg _ (congr (congrArg _ ?_) ?_)) ?_
    · exact Finset.sum_congr rfl fun i _ => coeff_termOne _ _ _
    · exact Finset.sum_congr rfl fun j _ => coeff_termTwo _ _ _ _ _
    · exact Finset.sum_congr rfl fun m _ => coeff_termPair _ _ _ _
  exact ⟨_, lem_sum Y hY haug hF⟩

end Lander
