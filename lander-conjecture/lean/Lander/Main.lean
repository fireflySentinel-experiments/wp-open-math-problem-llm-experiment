module

public import Lander.Partition
public import Lander.Lemmas

@[expose] public section

open Matrix

namespace Lander

def labelHigh : Fin 3 → Fin 2 → ZMod 2 := ![![1, 0], ![0, 1], ![1, 1]]

def labelS (j : Fin 3) (c : V) : Fin 5 → ZMod 2 :=
  ![c 0, c 1, c 2, labelHigh j 0, labelHigh j 1]

def smallW (k : Fin 3) : V := ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0]] k

def mapL (h : V) : V := ![h 0 + h 1, h 1, 0]

def mapJ (h : V) : V := ![h 1, h 0, 0]

def planeTriple (x : V) : Label :=
  if x 0 = 0 ∧ x 1 = 0 then (vecE, embed ![0, 0, x 2])
  else (![0, 0, x 2], ![0, 0, 0, x 0, x 1])

def planePair (x : V) (k : Fin 3) : Label :=
  if x 0 = 0 ∧ x 1 = 0 then (vecE, embed (smallW k + ![0, 0, x 2]))
  else (smallW k + ![0, 0, x 2], ![0, 0, 0, x 0, x 1])

def planeDir (x : V) (k : Fin 3) : V :=
  if x 0 = 0 ∧ x 1 = 0 then vecE + smallW k
  else if x 2 = 1 ∧ ¬(x 0 = 1 ∧ x 1 = 1) then vecE + mapJ (smallW k)
  else mapL (smallW k)

lemma planeDir_dot (x : V) (k : Fin 3) : (planePair x k).1 ⬝ᵥ planeDir x k = 1 := by
  revert x k
  decide

lemma planeDir_four :
    ∀ v ∈ setR, (Finset.univ.filter fun m : V × Fin 3 => planeDir m.1 m.2 = v).card = 4 := by
  decide

lemma planePair_sum (x : V) : ∑ k, planePair x k = planeTriple x := by
  revert x
  decide

def auxSign (s : V) : ℤ := if s 0 = 1 ∧ s 1 = 1 then -1 else 1

lemma aux_four (s : V) :
    (Finset.univ.filter fun s' : V => s' 2 = s 2).card = 4 ∧
      (∑ s' ∈ Finset.univ.filter fun s' : V => s' 2 = s 2, ((0, embed s') : Label)) = 0 ∧
      (∏ s' ∈ Finset.univ.filter fun s' : V => s' 2 = s 2, auxSign s') = -1 := by
  revert s
  decide

lemma triple_eq_iff (P Q : Point) : triple P = triple Q ↔ P.2 = Q.2 ∧ mod3 P.1 = mod3 Q.1 := by
  constructor
  · intro h
    exact mem_triple.1 (h ▸ self_mem_triple P)
  · intro h
    exact triple_eq_of_mem (mem_triple.2 h)

lemma centre_inj (j j' : Fin 3) (c c' : V) (hc : c ≠ 0)
    (h : centre j c = centre j' c') : j = j' ∧ c = c' := by
  have e : ∀ (i : Fin 3) (x : V), centre i x = pt (![0, x, x] i) (![x, 0, x] i) := by
    intro i x
    fin_cases i <;> rfl
  rw [e, e, pt_inj] at h
  fin_cases j <;> fin_cases j' <;> simp_all

lemma centre_ne_zero (j : Fin 3) (c : V) (hc : c ≠ 0) : centre j c ≠ 0 := by
  revert j c
  decide

lemma mem_slopePoints (u : U) :
    u ∈ slopePoints ↔ u ≠ 0 ∧ ∀ j, ∀ c : V, c ≠ 0 → u ≠ centre j c := by
  revert u
  decide

lemma mem_fiberPoints (u : U) :
    u ∈ fiberPoints ↔ (∀ x, u ≠ pt vecE x) ∧ ∀ s, u ≠ pt 0 s := by
  revert u
  decide

def copy (i : Fin 2) (j : Fin 3) : ZMod 9 := (i.val + 3 * j.val : ℕ)

lemma mod3_copy (i : Fin 2) (j : Fin 3) : mod3 (copy i j) = (i.val : ZMod 3) := by
  revert i j
  decide

lemma copy_inj (i i' : Fin 2) (j j' : Fin 3) (h : copy i j = copy i' j') : i = i' ∧ j = j' := by
  revert i i' j j'
  decide

lemma copy_exists (t : ZMod 9) (ht : mod3 t ≠ 2) : ∃ i j, t = copy i j := by
  revert t
  decide

lemma third_exists (t : ZMod 9) (ht : mod3 t = 2) : t = 2 ∨ ∃ n : Fin 2, t = 2 + ![3, 6] n := by
  revert t
  decide

lemma copy_ne_two (i : Fin 2) (j : Fin 3) : copy i j ≠ 2 := by
  revert i j
  decide

lemma copy_ne_shift (i : Fin 2) (j : Fin 3) (n : Fin 2) : copy i j ≠ 2 + ![3, 6] n := by
  revert i j n
  decide

lemma two_ne_shift (n : Fin 2) : (2 : ZMod 9) ≠ 2 + ![3, 6] n := by
  revert n
  decide

lemma shift_inj (n n' : Fin 2) (h : (2 : ZMod 9) + ![3, 6] n = 2 + ![3, 6] n') : n = n' := by
  revert n n'
  decide

lemma mem_pair_point {x M : Point} {d : U} :
    x ∈ pair M (0, d) ↔ x.1 = M.1 ∧ x.2 ∈ pair M.2 d := by
  obtain ⟨a, u⟩ := x
  obtain ⟨t, w⟩ := M
  simp only [pair, Finset.mem_insert, Finset.mem_singleton, Prod.mk_add_mk, Prod.mk_sub_mk,
    add_zero, sub_zero, Prod.mk.injEq]
  tauto

lemma exists_outside (v : Fin 3 → V) : ∃ d : V, d ≠ 0 ∧ ∀ k, d ≠ v k := by
  have h : (insert 0 (Finset.univ.image v)).card < (Finset.univ : Finset V).card := by
    have h1 := Finset.card_insert_le (0 : V) (Finset.univ.image v)
    have h2 := Finset.card_image_le (s := Finset.univ) (f := v)
    have h3 : (Finset.univ : Finset V).card = 8 := by simp
    have h4 : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
    omega
  obtain ⟨d, -, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  rw [Finset.mem_insert, not_or, Finset.mem_image] at hd
  exact ⟨d, hd.1, fun k e => hd.2 ⟨k, Finset.mem_univ _, e.symm⟩⟩

lemma cover_planeE (h : V) (l : ZMod 2) : ∀ τ : V, τ = vecE → ∀ low : V, low = ![h 0, h 1, l] →
    (planeTriple ![0, 0, low 2] = (τ, embed low) ∨
      ∃ k, planePair ![0, 0, low 2] k = (τ, embed low)) := by
  revert h l
  decide

lemma cover_planeS (τ : V) (s : Fin 5 → ZMod 2) (h0 : s 0 = 0) (h1 : s 1 = 0) (h2 : s 2 = 0)
    (hh : ¬(s 3 = 0 ∧ s 4 = 0)) :
    planeTriple ![s 3, s 4, τ 2] = (τ, s) ∨ ∃ k, planePair ![s 3, s 4, τ 2] k = (τ, s) := by
  revert τ s
  decide

lemma labelHigh_exists (s : Fin 5 → ZMod 2) (h : ¬(s 3 = 0 ∧ s 4 = 0)) :
    ∃ j, labelS j ![s 0, s 1, s 2] = s := by
  revert s
  decide

lemma low_ne_zero (s : Fin 5 → ZMod 2) (h : ¬(s 0 = 0 ∧ s 1 = 0 ∧ s 2 = 0)) :
    (![s 0, s 1, s 2] : V) ≠ 0 := by
  revert s
  decide

lemma eq_embed (s : Fin 5 → ZMod 2) (h : s 3 = 0 ∧ s 4 = 0) : embed ![s 0, s 1, s 2] = s := by
  revert s
  decide

lemma exists_data : ∃ D : Finset GGroup, IsHadamardDifferenceSet D 192 := by
  choose ds hds_order hds_disjoint hds_union hds_inj using lem_slopes
  have hdir0 : ∀ j c k, red (ds j c k) ≠ 0 := by
    intro j c k h
    have h2 : 2 • ds j c k = 0 := by
      funext i
      exact (by decide : ∀ x : ZMod 4, (x.val : ZMod 2) = 0 → 2 • x = 0) _ (congrFun h i)
    have h4 := addOrderOf_dvd_of_nsmul_eq_zero h2
    rw [hds_order] at h4
    exact absurd h4 (by decide)
  choose dp hdp0 hdp using fun (j : Fin 3) (c : {c : V // c ≠ 0}) =>
    exists_outside fun k => red (ds j c k)
  choose τ hτ_inj hτ_mem hτ_sum hτ_dot using
    fun (i : Fin 2) (j : Fin 3) (c : {c : V // c ≠ 0}) =>
      lem_planes (fun k => red (ds j c k)) (hds_inj j c) (hdir0 j c) (dp j c) (hdp0 j c) (hdp j c)
        (i.val : ZMod 2)
  obtain ⟨d2, hd2, hd2_disjoint, hd2_union⟩ := lem_fibers 2 (Or.inl rfl) planeDir planeDir_four
  rw [ite_eq_left rfl] at hd2_disjoint hd2_union
  obtain ⟨ch, dX, hch_inj, hch_range, hdX, hdX_dir, hch_sum⟩ := lem_interchange
  let I := (Fin 2 × Fin 3 × {c : V // c ≠ 0}) ⊕ V
  let P : I → Point := Sum.elim (fun m => (copy m.1 m.2.1, centre m.2.1 m.2.2))
    fun x => (2, pt vecE x)
  let R : V → Point := fun s => (2, pt 0 s)
  let Q : V → Point := fun s => (((s 2).val : ℕ), 0)
  let νI : I → Label := Sum.elim
    (fun m => (τ m.1 m.2.1 m.2.2 0, labelS m.2.1 m.2.2)) planeTriple
  let νJ : V → Label := fun s => (0, embed s)
  let νpair : (I ⊕ V × Fin 2) × Fin 3 → Label := fun m => Sum.elim
    (Sum.elim (fun a => (τ a.1 a.2.1 a.2.2 m.2.succ, labelS a.2.1 a.2.2))
      fun x => planePair x m.2)
    (fun b => ch b.2 b.1 m.2) m.1
  let d : (I ⊕ V × Fin 2) × Fin 3 → U := fun m => Sum.elim
    (Sum.elim (fun a => ds a.2.1 a.2.2 m.2) fun x => d2 x m.2)
    (fun b => dX b.2 b.1 m.2) m.1
  have hR1 : ∀ (s : V) (n : Fin 2),
      markedPoint P R (Sum.inr (s, n)) = (2 + ![3, 6] n, pt 0 s) := by
    intro s n
    change (2 + ![3, 6] n, pt 0 s + 0) = _
    rw [add_zero]
  have hmodQ : ∀ s : V, mod3 (Q s).1 = ((s 2).val : ZMod 3) := fun s => map_natCast mod3 _
  have hQ : ∀ s s' : V, triple (Q s') = triple (Q s) ↔ s' 2 = s 2 := by
    intro s s'
    rw [triple_eq_iff, hmodQ, hmodQ]
    exact ⟨fun h => (by decide : ∀ a b : ZMod 2, (a.val : ZMod 3) = b.val → a = b) _ _ h.2,
      fun h => ⟨rfl, by rw [h]⟩⟩
  have hdistinct : Function.Injective
      (Sum.elim (fun i => triple (P i)) fun j => triple (R j)) := by
    have h01 : ∀ i : Fin 2, (i.val : ZMod 3) ≠ mod3 2 := by decide
    have he : ∀ x s : V, pt vecE x ≠ pt 0 s := fun x s h =>
      absurd (pt_inj.1 h).1 (by decide)
    rintro ((⟨i, j, c⟩ | x) | s) ((⟨i', j', c'⟩ | x') | s') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, triple_eq_iff, P, R] at h
    · rw [mod3_copy, mod3_copy] at h
      have hi : i = i' := (by decide : ∀ a b : Fin 2, (a.val : ZMod 3) = b.val → a = b) _ _ h.2
      obtain ⟨hj, hc⟩ := centre_inj j j' c c' c.2 h.1
      rw [hi, hj, Subtype.ext hc]
    · rw [mod3_copy] at h
      exact absurd h.2 (h01 i)
    · rw [mod3_copy] at h
      exact absurd h.2 (h01 i)
    · rw [mod3_copy] at h
      exact absurd h.2.symm (h01 i')
    · rw [(pt_inj.1 h.1).2]
    · exact absurd h.1 (he _ _)
    · rw [mod3_copy] at h
      exact absurd h.2.symm (h01 i')
    · exact absurd h.1.symm (he _ _)
    · rw [(pt_inj.1 h.1).2]
  have haux : ∀ s : V, (∀ i, triple (Q s) ≠ triple (P i)) ∧ ∀ s', triple (Q s) ≠ triple (R s') := by
    have h2 : ∀ a : ZMod 2, (a.val : ZMod 3) ≠ mod3 2 := by decide
    intro s
    refine ⟨?_, fun s' h => ?_⟩
    · rintro (⟨i, j, c⟩ | x) h <;> rw [triple_eq_iff, hmodQ] at h
      · exact centre_ne_zero j c c.2 h.1.symm
      · exact h2 _ h.2
    · rw [triple_eq_iff, hmodQ] at h
      exact h2 _ h.2
  have hfour : ∀ s : V,
      (Finset.univ.filter fun s' => triple (Q s') = triple (Q s)).card = 4 ∧
      (∑ s' ∈ Finset.univ.filter (fun s' => triple (Q s') = triple (Q s)), νJ s') = 0 ∧
      (∏ s' ∈ Finset.univ.filter (fun s' => triple (Q s') = triple (Q s)), auxSign s') = -1 := by
    intro s
    rw [Finset.filter_congr fun s' _ => hQ s s']
    exact aux_four s
  have hε : ∀ s : V, auxSign s = 1 ∨ auxSign s = -1 := by
    intro s
    unfold auxSign
    split_ifs <;> simp
  have horder : ∀ m, addOrderOf (d m) = 4 := by
    rintro ⟨(⟨i, j, c⟩ | x) | ⟨s, n⟩, k⟩
    · exact hds_order j c k
    · exact (hd2 x k).1
    · exact (hdX_dir n s k).1
  have hdisjoint : Pairwise (Function.onFun Disjoint fun m => pair (markedPoint P R m.1) (0, d m)) := by
    rintro ⟨M, k⟩ ⟨M', k'⟩ hne
    refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
    rw [mem_pair_point] at hx hx'
    have ht := hx.1.symm.trans hx'.1
    rcases M with (⟨i, j, c⟩ | y) | ⟨s, n⟩ <;> rcases M' with (⟨i', j', c'⟩ | y') | ⟨s', n'⟩
    · obtain ⟨rfl, rfl⟩ := copy_inj i i' j j' ht
      have : (c, k) = (c', k') := by
        by_contra h
        exact Finset.disjoint_left.1 (hds_disjoint j h) hx.2 hx'.2
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2]
    · exact absurd ht (copy_ne_two _ _)
    · rw [hR1] at ht
      exact absurd ht (copy_ne_shift _ _ _)
    · exact absurd ht.symm (copy_ne_two _ _)
    · have : (y, k) = (y', k') := by
        by_contra h
        exact Finset.disjoint_left.1 (hd2_disjoint h) hx.2 hx'.2
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2]
    · rw [hR1] at ht
      exact absurd ht (two_ne_shift _)
    · rw [hR1] at ht
      exact absurd ht.symm (copy_ne_shift _ _ _)
    · rw [hR1] at ht
      exact absurd ht.symm (two_ne_shift _)
    · rw [hR1, hR1] at ht
      obtain rfl := shift_inj n n' ht
      have : (s, k) = (s', k') := by
        by_contra h
        have h1 := hx.2
        have h2 := hx'.2
        rw [hR1] at h1 h2
        exact Finset.disjoint_left.1 ((hdX n).1 h) h1 h2
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2]
  have hcover : Finset.univ.biUnion (fun m => pair (markedPoint P R m.1) (0, d m)) =
      (Finset.univ.biUnion (fun i => triple (P i)) ∪ Finset.univ.biUnion (fun j => triple (R j)) ∪
        Finset.univ.biUnion (fun j => triple (Q j)))ᶜ := by
    ext ⟨t, u⟩
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      not_or, not_exists, mem_triple, hmodQ]
    by_cases ht : mod3 t = 2
    · have h01 : ∀ a : ZMod 2, mod3 t ≠ (a.val : ZMod 3) := by
        rw [ht]
        decide
      have h01' : ∀ i : Fin 2, mod3 t ≠ (i.val : ZMod 3) := by
        rw [ht]
        decide
      have h2 : mod3 t = mod3 2 := by
        rw [ht]
        decide
      have hrhs : (((∀ i, ¬(u = (P i).2 ∧ mod3 t = mod3 (P i).1)) ∧
          ∀ s, ¬(u = (R s).2 ∧ mod3 t = mod3 (R s).1)) ∧
          ∀ s, ¬(u = (Q s).2 ∧ mod3 t = ((s 2).val : ZMod 3))) ↔ u ∈ fiberPoints := by
        rw [mem_fiberPoints]
        constructor
        · rintro ⟨⟨hP, hR⟩, -⟩
          exact ⟨fun x e => hP (Sum.inr x) ⟨e, h2⟩, fun s e => hR s ⟨e, h2⟩⟩
        · rintro ⟨hE, h0⟩
          refine ⟨⟨?_, fun s h => h0 s h.1⟩, fun s h => h01 _ h.2⟩
          rintro (⟨i, j, c⟩ | x) h
          · exact h01' i (h.2.trans (mod3_copy i j))
          · exact hE x h.1
      rw [hrhs]
      rcases third_exists t ht with rfl | ⟨n, rfl⟩
      · rw [← hd2_union, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨M, k⟩, hm⟩
          rw [mem_pair_point] at hm
          rcases M with (⟨i, j, c⟩ | y) | ⟨s, n⟩
          · exact absurd hm.1.symm (copy_ne_two _ _)
          · exact ⟨(y, k), Finset.mem_univ _, hm.2⟩
          · rw [hR1] at hm
            exact absurd hm.1 (two_ne_shift _)
        · rintro ⟨⟨y, k⟩, -, hm⟩
          exact ⟨(Sum.inl (Sum.inr y), k), mem_pair_point.2 ⟨rfl, hm⟩⟩
      · rw [← (hdX n).2, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨M, k⟩, hm⟩
          rw [mem_pair_point] at hm
          rcases M with (⟨i, j, c⟩ | y) | ⟨s, n'⟩
          · exact absurd hm.1.symm (copy_ne_shift _ _ _)
          · exact absurd hm.1.symm (two_ne_shift _)
          · rw [hR1] at hm
            obtain rfl := shift_inj n n' hm.1
            exact ⟨(s, k), Finset.mem_univ _, hm.2⟩
        · rintro ⟨⟨s, k⟩, -, hm⟩
          refine ⟨(Sum.inr (s, n), k), mem_pair_point.2 ?_⟩
          rw [hR1]
          exact ⟨rfl, hm⟩
    · obtain ⟨i, j, rfl⟩ := copy_exists t ht
      have h2 : mod3 (copy i j) ≠ mod3 2 := by
        have : mod3 2 = 2 := by decide
        rwa [this]
      have hrhs : (((∀ i', ¬(u = (P i').2 ∧ mod3 (copy i j) = mod3 (P i').1)) ∧
          ∀ s, ¬(u = (R s).2 ∧ mod3 (copy i j) = mod3 (R s).1)) ∧
          ∀ s, ¬(u = (Q s).2 ∧ mod3 (copy i j) = ((s 2).val : ZMod 3))) ↔ u ∈ slopePoints := by
        rw [mem_slopePoints]
        constructor
        · rintro ⟨⟨hP, -⟩, hQ'⟩
          refine ⟨fun e => ?_, fun j' c hc e => ?_⟩
          · refine hQ' ![0, 0, i] ⟨e, ?_⟩
            rw [mod3_copy]
            rfl
          · refine hP (Sum.inl (i, j', ⟨c, hc⟩)) ⟨e, ?_⟩
            exact (mod3_copy i j).trans (mod3_copy i j').symm
        · rintro ⟨h0, hc⟩
          refine ⟨⟨?_, fun s h => h2 h.2⟩, fun s h => h0 h.1⟩
          rintro (⟨i', j', c⟩ | x) h
          · exact hc j' c c.2 h.1
          · exact h2 h.2
      rw [hrhs, ← hds_union j, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨M, k⟩, hm⟩
        rw [mem_pair_point] at hm
        rcases M with (⟨i', j', c⟩ | y) | ⟨s, n⟩
        · obtain ⟨rfl, rfl⟩ := copy_inj i i' j j' hm.1
          exact ⟨(c, k), Finset.mem_univ _, hm.2⟩
        · exact absurd hm.1 (copy_ne_two _ _)
        · rw [hR1] at hm
          exact absurd hm.1 (copy_ne_shift _ _ _)
      · rintro ⟨⟨c, k⟩, -, hm⟩
        exact ⟨(Sum.inl (Sum.inl (i, j, c)), k), mem_pair_point.2 ⟨rfl, hm⟩⟩
  have hdirection : ∀ m, (νpair m).1 ⬝ᵥ red (d m) = 1 := by
    rintro ⟨(⟨i, j, c⟩ | x) | ⟨s, n⟩, k⟩
    · exact hτ_dot i j c k
    · change (planePair x k).1 ⬝ᵥ red (d2 x k) = 1
      rw [(hd2 x k).2]
      exact planeDir_dot x k
    · exact (hdX_dir n s k).2
  have hsum : ∀ M, ∑ k, νpair (M, k) = Sum.elim νI (fun m => νJ m.1) M := by
    rintro ((⟨i, j, c⟩ | x) | ⟨s, n⟩)
    · change ∑ k : Fin 3, (τ i j c k.succ, labelS j c) = (τ i j c 0, labelS j c)
      have h1 : ∀ a b c d : V, a + b + c + d = 0 → b + c + d = a := by
        intro a b c d h
        rw [add_assoc, add_assoc] at h
        rw [add_assoc, eq_neg_of_add_eq_zero_right h, ZModModule.neg_eq_self]
      have h3 : ∀ y : Fin 5 → ZMod 2, y + y + y = y := by
        intro y
        rw [ZModModule.add_self, zero_add]
      rw [Fin.sum_univ_three]
      exact Prod.ext (h1 _ _ _ _ (hτ_sum i j c)) (h3 _)
    · exact planePair_sum x
    · exact hch_sum n s
  have honce : Function.Bijective (Sum.elim (Sum.elim νI νJ) νpair) := by
    refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨?_, ?_⟩
    swap
    · have h7 : Fintype.card {c : V // c ≠ 0} = 7 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        simp
      simp only [I, Fintype.card_sum, Fintype.card_prod, h7, Fintype.card_fin, Fintype.card_fun,
        ZMod.card]
      norm_num
    rintro ⟨t, s⟩
    have htri : ∀ i : I, νI i = (t, s) → ∃ a, Sum.elim (Sum.elim νI νJ) νpair a = (t, s) :=
      fun i h => ⟨Sum.inl (Sum.inl i), h⟩
    have hpr : ∀ m, νpair m = (t, s) → ∃ a, Sum.elim (Sum.elim νI νJ) νpair a = (t, s) :=
      fun m h => ⟨Sum.inr m, h⟩
    by_cases hhigh : s 3 = 0 ∧ s 4 = 0
    · have hs : embed ![s 0, s 1, s 2] = s := eq_embed s hhigh
      by_cases ht0 : t = 0
      · refine ⟨Sum.inl (Sum.inr ![s 0, s 1, s 2]), ?_⟩
        change (0, embed ![s 0, s 1, s 2]) = (t, s)
        rw [hs, ht0]
      by_cases hte : t = vecE
      · have h := cover_planeE ![s 0, s 1, 0] (s 2) t hte ![s 0, s 1, s 2] rfl
        rw [hs] at h
        rcases h with h | ⟨k, h⟩
        · exact htri (Sum.inr ![0, 0, ![s 0, s 1, s 2] 2]) h
        · exact hpr (Sum.inl (Sum.inr ![0, 0, ![s 0, s 1, s 2] 2]), k) h
      have htR : t ∈ setR := Finset.mem_filter.2 ⟨Finset.mem_univ _, ht0, hte⟩
      obtain ⟨q, y, k, h⟩ := (hch_range (t, s)).2 ⟨htR, _, hs⟩
      exact hpr (Sum.inr (y, q), k) h
    by_cases hlow : s 0 = 0 ∧ s 1 = 0 ∧ s 2 = 0
    · rcases cover_planeS t s hlow.1 hlow.2.1 hlow.2.2 hhigh with h | ⟨k, h⟩
      · exact htri (Sum.inr ![s 3, s 4, t 2]) h
      · exact hpr (Sum.inl (Sum.inr ![s 3, s 4, t 2]), k) h
    obtain ⟨j, hj⟩ := labelHigh_exists s hhigh
    set c : {c : V // c ≠ 0} := ⟨![s 0, s 1, s 2], low_ne_zero s hlow⟩ with hc
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, t ⬝ᵥ dp j c = (i.val : ZMod 2) :=
      (by decide : ∀ a : ZMod 2, ∃ i : Fin 2, a = (i.val : ZMod 2)) _
    obtain ⟨n, hn⟩ := (hτ_mem i j c t).1 hi
    have key : (τ i j c n, labelS j c) = (t, s) := Prod.ext hn hj
    rcases Fin.eq_zero_or_eq_succ n with rfl | ⟨k, rfl⟩
    · exact htri (Sum.inl (i, j, c)) key
    · exact hpr (Sum.inl (Sum.inl (i, j, c)), k) key
  have hprincipal : ∃ s, νJ s = 0 ∧ auxSign s = 1 :=
    ⟨0, Prod.ext rfl (by change embed 0 = 0; decide), by decide⟩
  exact prop_partition P Q R auxSign νI νJ νpair d hdistinct haux hfour hε horder
    hdisjoint hcover hdirection hsum honce hprincipal

lemma sylow3_cyclic (P : Sylow 3 (Multiplicative GGroup)) : IsCyclic P := by
  let f : P →* Multiplicative (ZMod 9) :=
    (AddMonoidHom.fst (ZMod 9) HGroup).toMultiplicative.comp P.toSubgroup.subtype
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_one f).2 fun a ha => ?_
    obtain ⟨k, hk⟩ := P.isPGroup' a
    have hk' : (3 ^ k) • (a : Multiplicative GGroup).toAdd = 0 :=
      congrArg (fun z : P => (z : Multiplicative GGroup).toAdd) hk
    have h1 : (a : Multiplicative GGroup).toAdd.1 = 0 := congrArg Multiplicative.toAdd ha
    have h8 : ∀ x : ZMod 8, 3 ^ k • x = 0 → x = 0 := by
      intro x h
      have hu : IsUnit ((3 ^ k : ℕ) : ZMod 8) :=
        (ZMod.isUnit_iff_coprime _ _).2 ((by decide : Nat.Coprime 3 8).pow_left k)
      rw [nsmul_eq_mul] at h
      exact hu.mul_right_eq_zero.1 h
    have h2 : ∀ x : ZMod 2, 3 ^ k • x = 0 → x = 0 := by
      intro x h
      have hu : IsUnit ((3 ^ k : ℕ) : ZMod 2) :=
        (ZMod.isUnit_iff_coprime _ _).2 ((by decide : Nat.Coprime 3 2).pow_left k)
      rw [nsmul_eq_mul] at h
      exact hu.mul_right_eq_zero.1 h
    refine Subtype.ext (Multiplicative.toAdd.injective (Prod.ext h1 (Prod.ext ?_ ?_)))
    · exact funext fun i => h8 _ (congrFun (congrArg (fun z : GGroup => z.2.1) hk') i)
    · exact funext fun i => h2 _ (congrFun (congrArg (fun z : GGroup => z.2.2) hk') i)
  exact isCyclic_of_injective f hf

theorem thm_main :
    (∃ D : Finset GGroup, IsDifferenceSet D 147456 73536 36672) ∧ ¬ LanderConjecture := by
  obtain ⟨D, hD⟩ := exists_data
  have h : IsDifferenceSet D 147456 73536 36672 := by
    have e1 : 4 * 192 ^ 2 = 147456 := by norm_num
    have e2 : 2 * 192 ^ 2 - 192 = 73536 := by norm_num
    have e3 : 192 ^ 2 - 192 = 36672 := by norm_num
    rwa [IsHadamardDifferenceSet, e1, e2, e3] at hD
  refine ⟨⟨D, h⟩, fun hL => ?_⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 (Multiplicative GGroup)))
  exact hL GGroup D 147456 73536 36672 3 h (by norm_num) (by norm_num) Nat.prime_three
    (by norm_num) (by norm_num) P (sylow3_cyclic P)

section

variable {X Y K : Type*} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
  [AddCommGroup K] [Fintype K]

lemma HadFn.transport {f : X → ℤ} {u : ℕ} (hf : HadFn f u) (e : X ≃+ Y) :
    HadFn (fun y => f (e.symm y)) u := by
  obtain ⟨hpm, hsum, hcorr, hcard⟩ := hf
  refine ⟨fun y => hpm _, ?_, fun g hg => ?_, ?_⟩
  · rw [← hsum]
    exact Fintype.sum_equiv e.symm.toEquiv _ _ fun y => rfl
  · rw [← hcorr (e.symm g) (by simpa using hg)]
    refine Fintype.sum_equiv e.symm.toEquiv _ _ fun y => ?_
    simp [map_sub]
  · rw [← Fintype.card_congr e.toEquiv, hcard]

lemma HadFn.prod {f : X → ℤ} {g : K → ℤ} {u : ℕ} (hf : HadFn f u) (hg : HadFn g 1) :
    HadFn (fun p : X × K => f p.1 * g p.2) (2 * u) := by
  obtain ⟨fpm, fsum, fcorr, fcard⟩ := hf
  obtain ⟨gpm, gsum, gcorr, gcard⟩ := hg
  refine ⟨fun p => ?_, ?_, fun a ha => ?_, ?_⟩
  · rcases fpm p.1 with h | h <;> rcases gpm p.2 with h' | h' <;> simp [h, h']
  · rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum, fsum, gsum]
    push_cast
    ring
  · have e : ∑ p : X × K, f p.1 * g p.2 * (f (p - a).1 * g (p - a).2) =
        (∑ x, f x * f (x - a.1)) * ∑ k, g k * g (k - a.2) := by
      rw [Fintype.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    rw [e]
    by_cases h : a.1 = 0
    · rw [gcorr a.2 fun h' => ha (Prod.ext h h'), mul_zero]
    · rw [fcorr a.1 h, zero_mul]
  · rw [Fintype.card_prod, fcard, gcard]
    ring

end

def snocAddEquiv (n : ℕ) (M : Type*) [AddCommMonoid M] : (Fin n → M) × M ≃+ (Fin (n + 1) → M) where
  toFun p := Fin.snoc p.1 p.2
  invFun y := (Fin.init y, y (Fin.last n))
  left_inv p := by simp
  right_inv y := Fin.snoc_init_self y
  map_add' p q := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

abbrev Family (r s : ℕ) : Type :=
  ZMod 9 × (Fin 3 → ZMod 8) × (Fin r → ZMod 4) × (Fin (5 + 2 * s) → ZMod 2)

def familyBase : GGroup ≃+ Family 0 0 where
  toFun g := (g.1, g.2.1, Fin.elim0, g.2.2)
  invFun h := (h.1, h.2.1, h.2.2.2)
  left_inv _ := rfl
  right_inv h := by
    obtain ⟨a, b, c, e⟩ := h
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) rfl))
  map_add' _ _ := Prod.ext rfl (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) rfl))

def familyStepFour (r s : ℕ) : Family r s × ZMod 4 ≃+ Family (r + 1) s where
  toFun p := (p.1.1, p.1.2.1, snocAddEquiv r (ZMod 4) (p.1.2.2.1, p.2), p.1.2.2.2)
  invFun h := ((h.1, h.2.1, ((snocAddEquiv r (ZMod 4)).symm h.2.2.1).1, h.2.2.2),
    ((snocAddEquiv r (ZMod 4)).symm h.2.2.1).2)
  left_inv p := by
    obtain ⟨⟨a, b, c, e⟩, k⟩ := p
    simp only [AddEquiv.symm_apply_apply]
  right_inv h := by
    obtain ⟨a, b, c, e⟩ := h
    simp only [Prod.mk.eta, AddEquiv.apply_symm_apply]
  map_add' p q := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    exact map_add (snocAddEquiv r (ZMod 4)) (p.1.2.2.1, p.2) (q.1.2.2.1, q.2)

def twoBits (n : ℕ) : (Fin n → ZMod 2) × (ZMod 2 × ZMod 2) ≃+ (Fin (n + 2) → ZMod 2) :=
  (AddEquiv.prodAssoc.symm.trans
    ((snocAddEquiv n (ZMod 2)).prodCongr (AddEquiv.refl _))).trans (snocAddEquiv (n + 1) (ZMod 2))

def familyStepTwo (r s : ℕ) : Family r s × (ZMod 2 × ZMod 2) ≃+ Family r (s + 1) where
  toFun p := (p.1.1, p.1.2.1, p.1.2.2.1, twoBits (5 + 2 * s) (p.1.2.2.2, p.2))
  invFun h := ((h.1, h.2.1, h.2.2.1, ((twoBits (5 + 2 * s)).symm h.2.2.2).1),
    ((twoBits (5 + 2 * s)).symm h.2.2.2).2)
  left_inv p := by
    obtain ⟨⟨a, b, c, e⟩, k⟩ := p
    simp only [AddEquiv.symm_apply_apply]
  right_inv h := by
    obtain ⟨a, b, c, e⟩ := h
    simp only [Prod.mk.eta]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ((twoBits (5 + 2 * s)).apply_symm_apply e)))
  map_add' p q := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    exact map_add (twoBits (5 + 2 * s)) (p.1.2.2.2, p.2) (q.1.2.2.2, q.2)

lemma hadFn_four : HadFn (fun x : ZMod 4 => if x = 0 then -1 else 1) 1 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

lemma hadFn_two_two : HadFn (fun x : ZMod 2 × ZMod 2 => if x = 0 then -1 else 1) 1 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

lemma family_hadFn (r s : ℕ) : ∃ f : Family r s → ℤ, HadFn f (192 * 2 ^ (r + s)) := by
  induction s with
  | zero =>
    induction r with
    | zero =>
      obtain ⟨D, hD⟩ := exists_data
      exact ⟨_, (hadFn_of_isHadamard hD).transport familyBase⟩
    | succ r ih =>
      obtain ⟨f, hf⟩ := ih
      have e : 2 * (192 * 2 ^ (r + 0)) = 192 * 2 ^ (r + 1 + 0) := by ring
      exact ⟨_, e ▸ (hf.prod hadFn_four).transport (familyStepFour r 0)⟩
  | succ s ih =>
    obtain ⟨f, hf⟩ := ih
    have e : 2 * (192 * 2 ^ (r + s)) = 192 * 2 ^ (r + (s + 1)) := by ring
    exact ⟨_, e ▸ (hf.prod hadFn_two_two).transport (familyStepTwo r s)⟩

theorem cor_family :
    (∀ r s : ℕ, ∃ D : Finset (ZMod 9 × (Fin 3 → ZMod 8) × (Fin r → ZMod 4) ×
        (Fin (5 + 2 * s) → ZMod 2)),
      IsHadamardDifferenceSet D (192 * 2 ^ (r + s))) ∧
    ∀ a : ℕ, 7 ≤ a → FLSSQuestion a := by
  have h : ∀ r s : ℕ, ∃ D : Finset (Family r s), IsHadamardDifferenceSet D (192 * 2 ^ (r + s)) := by
    intro r s
    obtain ⟨f, hf⟩ := family_hadFn r s
    exact ⟨_, hf.isHadamard⟩
  refine ⟨h, fun a ha => ?_⟩
  obtain ⟨D, hD⟩ := h (a - 7) 0
  refine ⟨(Fin 3 → ZMod 8) × (Fin (a - 7) → ZMod 4) × (Fin (5 + 2 * 0) → ZMod 2),
    inferInstance, inferInstance, inferInstance, ?_, D, _, hD⟩
  have e : 2 * a = 14 + 2 * (a - 7) := by omega
  rw [e, pow_add, pow_mul]
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  ring

end Lander
