module

public import CFree.Transfer.Family

@[expose] public section

namespace CFree.Transfer

open CherlinShelah

lemma le_arityMax {L : List ℕ} {j : ℕ} (hj : j < L.length) : L[j] ≤ arityMax L := by
  have h : ∀ l : List ℕ, ∀ x ∈ l, x ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_max_left _ _
      · exact le_trans (ih x hx) (le_max_right _ _)
  exact h L _ (List.getElem_mem hj)

lemma two_le_size (L : List ℕ) : 2 ≤ size L := Nat.le_add_left _ _

lemma nine_le_outBound (L : List ℕ) : 9 ≤ outBound L := by
  unfold outBound
  have h : 1 ≤ arityMax L + L.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
  calc 9 ≤ 10 * 1 * 1 := by omega
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left 10 h) h

section Weights

variable {L : List ℕ} {j : ℕ}

lemma weight_room (hj : j < L.length) :
    (L[j] - 2) * (L[j] - 1) / 2 + (L[j] + j) + (L[j] + j) < outBound L := by
  have h1 := le_arityMax hj
  have h2 : (L[j] - 2) * (L[j] - 1) / 2 ≤ arityMax L * arityMax L :=
    le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul (by omega) (by omega))
  unfold outBound
  nlinarith

lemma getD_eq (hj : j < L.length) : L.getD j 0 = L[j] := by
  simp [hj]

lemma wt_low (hj : j < L.length) {k : ℕ} (hk : k < L[j] - 2) : wt L j k = k + 1 := by
  simp only [wt, getD_eq hj, hk, ite_true]

lemma wt_mid (hj : j < L.length) : wt L j (L[j] - 2) = L[j] + j := by
  simp only [wt, getD_eq hj, lt_irrefl, ite_false, ite_true]

lemma wt_last (hj : j < L.length) (hr : 2 ≤ L[j]) :
    wt L j (L[j] - 1) = outBound L - ((L[j] - 2) * (L[j] - 1) / 2 + (L[j] + j)) := by
  have h1 : ¬ L[j] - 1 < L[j] - 2 := by omega
  have h2 : ¬ L[j] - 1 = L[j] - 2 := by omega
  simp only [wt, getD_eq hj, h1, h2, ite_false]

lemma wt_pos (hj : j < L.length) (hr : 2 ≤ L[j]) {k : ℕ} (hk : k < L[j]) :
    1 ≤ wt L j k := by
  have hroom := weight_room hj
  rcases lt_trichotomy k (L[j] - 2) with h | h | h
  · rw [wt_low hj h]
    omega
  · rw [h, wt_mid hj]
    omega
  · have hk' : k = L[j] - 1 := by omega
    rw [hk', wt_last hj hr]
    omega

lemma wt_lt_succ (hj : j < L.length) (hr : 2 ≤ L[j]) {k : ℕ} (hk : k + 1 < L[j]) :
    wt L j k < wt L j (k + 1) := by
  have hroom := weight_room hj
  rcases lt_trichotomy (k + 1) (L[j] - 2) with h | h | h
  · rw [wt_low hj h, wt_low hj (by omega)]
    omega
  · rw [h, wt_mid hj, wt_low hj (by omega)]
    omega
  · have h1 : k + 1 = L[j] - 1 := by omega
    have h2 : k = L[j] - 2 := by omega
    rw [h1, wt_last hj hr, h2, wt_mid hj]
    omega

lemma wt_strictMono (hj : j < L.length) (hr : 2 ≤ L[j]) :
    StrictMono fun k : Fin L[j] => wt L j k := by
  intro a b hab
  have h : ∀ d, ∀ a, a + d + 1 < L[j] → wt L j a < wt L j (a + d + 1) := by
    intro d
    induction d with
    | zero => exact fun a ha => wt_lt_succ hj hr ha
    | succ d ih =>
      exact fun a ha => lt_trans (ih a (by omega)) (wt_lt_succ hj hr (k := a + d + 1) ha)
  have hab' : (a : ℕ) < b := hab
  have hb : (b : ℕ) = a + (b - a - 1) + 1 := by omega
  have := h (b - a - 1) a (by have := b.2; omega)
  rwa [← hb] at this

lemma pre_succ (k : ℕ) : pre L j (k + 1) = pre L j k + wt L j k := by
  simp [pre, List.range_succ]

lemma pre_mono : Monotone (pre L j) :=
  monotone_nat_of_le_succ fun k => by
    rw [pre_succ]
    exact Nat.le_add_right _ _

lemma two_mul_pre_low (hj : j < L.length) {k : ℕ} (hk : k ≤ L[j] - 2) :
    2 * pre L j k = k * (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pre_succ, Nat.mul_add, ih (by omega), wt_low hj (by omega)]
    ring

lemma pre_full (hj : j < L.length) (hr : 2 ≤ L[j]) : pre L j L[j] = outBound L := by
  have hroom := weight_room hj
  have h0 : pre L j (L[j] - 2) = (L[j] - 2) * (L[j] - 1) / 2 := by
    have h := two_mul_pre_low (L := L) hj (le_refl (L[j] - 2))
    have h1 : L[j] - 2 + 1 = L[j] - 1 := by omega
    rw [h1] at h
    omega
  have h1 : pre L j (L[j] - 1) = pre L j (L[j] - 2) + (L[j] + j) := by
    have h : L[j] - 1 = L[j] - 2 + 1 := by omega
    rw [h, pre_succ, wt_mid hj]
  have h2 : pre L j L[j] = pre L j (L[j] - 1) + wt L j (L[j] - 1) := by
    have h : L[j] = L[j] - 1 + 1 := by omega
    conv_lhs => arg 3; rw [h]
    rw [pre_succ]
  rw [h2, h1, h0, wt_last hj hr]
  omega

lemma pre_add_lt (hj : j < L.length) (hr : 2 ≤ L[j]) {k t : ℕ} (hk : k < L[j])
    (ht : t < wt L j k) : pre L j k + t < outBound L := by
  have h : pre L j (k + 1) ≤ pre L j L[j] := pre_mono hk
  rw [pre_succ, pre_full hj hr] at h
  omega

lemma sum_wt (hj : j < L.length) (hr : 2 ≤ L[j]) :
    ∑ k : Fin L[j], wt L j k = outBound L := by
  have h : ∀ n, ∑ k ∈ Finset.range n, wt L j k = pre L j n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Finset.sum_range_succ, ih, pre_succ]
  rw [Fin.sum_univ_eq_sum_range (wt L j), h, pre_full hj hr]

lemma pre_offset_inj {k k' t t' : ℕ} (ht : t < wt L j k) (ht' : t' < wt L j k')
    (h : pre L j k + t = pre L j k' + t') : k = k' ∧ t = t' := by
  have key : ∀ a b s, s < wt L j a → a < b → pre L j a + s < pre L j b := by
    intro a b s hs hab
    have h1 : pre L j (a + 1) ≤ pre L j b := pre_mono hab
    rw [pre_succ] at h1
    omega
  rcases lt_trichotomy k k' with hk | hk | hk
  · have := key k k' t ht hk
    omega
  · subst hk
    exact ⟨rfl, by omega⟩
  · have := key k' k t' ht' hk
    omega

end Weights

lemma wt_unique {L : List ℕ} (hL : ∀ r ∈ L, 2 ≤ r) {j j' : Fin L.length}
    (e : Fin (L.get j) ≃ Fin (L.get j'))
    (he : ∀ k, wt L j' (e k) = wt L j k) : j = j' ∧ ∀ k, (e k).val = k.val := by
  have hr : ∀ i : Fin L.length, 2 ≤ L.get i := fun i => hL _ (List.get_mem L i)
  have hcard : L.get j = L.get j' := by simpa using Fintype.card_congr e
  have hmono : StrictMono fun k => (finCongr hcard.symm) (e k) := by
    intro a b hab
    have h1 : wt L j a < wt L j b := wt_strictMono j.2 (hr j) hab
    rw [← he a, ← he b] at h1
    exact (wt_strictMono j'.2 (hr j')).lt_iff_lt.mp h1
  have hbij : Function.Bijective fun k => (finCongr hcard.symm) (e k) :=
    (finCongr hcard.symm).bijective.comp e.bijective
  have hid : StrictMono.orderIsoOfSurjective _ hmono hbij.2 = OrderIso.refl _ :=
    Subsingleton.elim _ _
  have hval : ∀ k, (e k).val = k.val := by
    intro k
    have := DFunLike.congr_fun hid k
    exact congrArg Fin.val this
  refine ⟨?_, hval⟩
  have h2j := hr j
  have h := he ⟨L.get j - 2, by omega⟩
  rw [hval] at h
  have h1 : wt L j (L.get j - 2) = L.get j + j.val := wt_mid j.2
  have h2 : wt L j' (L.get j' - 2) = L.get j' + j'.val := wt_mid j'.2
  have h3 : wt L j' (L.get j - 2) = L.get j' + j'.val := by rw [hcard]; exact h2
  exact Fin.ext (by
    have h4 : wt L j' (L.get j - 2) = wt L j (L.get j - 2) := h
    omega)

lemma exists_equiv_comp {α β γ : Type*} [Finite β] [Finite γ] {f : α → β} {g : α → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : Nat.card β = Nat.card γ) :
    ∃ e : β ≃ γ, ∀ a, e (f a) = g a := by
  classical
  have := Fintype.ofFinite β
  have := Fintype.ofFinite γ
  have := Finite.of_injective f hf
  let e1 : Set.range f ≃ Set.range g :=
    (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  have hc : Fintype.card ((Set.range f)ᶜ : Set β) = Fintype.card ((Set.range g)ᶜ : Set γ) := by
    rw [Fintype.card_compl_set, Fintype.card_compl_set, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card (α := γ), h, Fintype.card_congr e1]
  let e2 := Fintype.equivOfCardEq hc
  refine ⟨(Equiv.Set.sumCompl (Set.range f)).symm.trans
    ((e1.sumCongr e2).trans (Equiv.Set.sumCompl (Set.range g))), fun a => ?_⟩
  have h1 : (Equiv.Set.sumCompl (Set.range f)).symm (f a) = Sum.inl ⟨f a, a, rfl⟩ :=
    Equiv.Set.sumCompl_symm_apply_of_mem _
  have h2 : e1 ⟨f a, a, rfl⟩ = ⟨g a, a, rfl⟩ := by
    have : (⟨f a, a, rfl⟩ : Set.range f) = Equiv.ofInjective f hf a := rfl
    simp only [e1, Equiv.trans_apply, this, Equiv.symm_apply_apply]
    rfl
  simp [h1, h2]

open Classical in
noncomputable def mult {V : Type*} (G : SimpleGraph V) (Q : Finset V) (z : V) : Finset V :=
  Q.filter fun x => G.Adj z x

lemma mem_mult {V : Type*} {G : SimpleGraph V} {Q : Finset V} {z x : V} :
    x ∈ mult G Q z ↔ x ∈ Q ∧ G.Adj z x := by
  classical
  exact Finset.mem_filter

def ends {V : Type*} (G : SimpleGraph V) (m : ℕ) : Set V :=
  {z | ∃ Q, G.IsNClique m Q ∧ z ∉ Q ∧ ∃ x ∈ Q, G.Adj z x}

def Reads {V : Type*} (L : List ℕ) (G : SimpleGraph V) (j : ℕ) {r : ℕ} (Q : Finset V)
    (z : Fin r → V) : Prop :=
  (∀ k, z k ∉ Q) ∧ (∀ k, (mult G Q (z k)).card = wt L j k) ∧
    ∀ y ∉ Q, (∃ x ∈ Q, G.Adj y x) → ∃ k, z k = y

def phi {V : Type*} (L : List ℕ) (G : SimpleGraph V) : RelStructure L (ends G (size L)) where
  rel j := {z | Function.Injective z ∧
    ∃ Q, G.IsNClique (size L) Q ∧ Reads L G j Q fun k => (z k).val}
  distinct _ _ h := h.1

structure Good {V : Type*} (L : List ℕ) (F : List FinStructure) (G : SimpleGraph V) :
    Prop where
  disjoint : ∀ Q Q', G.IsNClique (size L) Q → G.IsNClique (size L) Q' → Q ≠ Q' →
    Disjoint Q Q'
  noEdge : ∀ Q Q', G.IsNClique (size L) Q → G.IsNClique (size L) Q' → Q ≠ Q' →
    ∀ x ∈ Q, ∀ y ∈ Q', ¬ G.Adj x y
  uniqueOut : ∀ Q, G.IsNClique (size L) Q → ∀ x ∈ Q, ∀ y y', y ∉ Q → y' ∉ Q →
    G.Adj x y → G.Adj x y' → y = y'
  fewOut : ∀ Q, G.IsNClique (size L) Q → ∀ T ⊆ Q, (∀ x ∈ T, ∃ y ∉ Q, G.Adj x y) →
    T.card ≤ outBound L
  indep : ∀ z ∈ ends G (size L), ∀ z' ∈ ends G (size L), ¬ G.Adj z z'
  uniqueEnd : ∀ v, ∀ z ∈ ends G (size L), ∀ z' ∈ ends G (size L), G.Adj v z →
    G.Adj v z' → z = z'
  inClass : InClass F (phi L G)

lemma notMem_of_mem_ends {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hd : ∀ Q Q', G.IsNClique m Q → G.IsNClique m Q' → Q ≠ Q' →
      ∀ x ∈ Q, ∀ y ∈ Q', ¬ G.Adj x y)
    {z : V} (hz : z ∈ ends G m) {Q : Finset V} (hQ : G.IsNClique m Q) : z ∉ Q := by
  intro hzQ
  obtain ⟨Q', hQ', hzQ', x, hx, hadj⟩ := hz
  exact hd Q Q' hQ hQ' (fun h => hzQ' (h ▸ hzQ)) z hzQ x hx hadj

lemma reads_of_le {V : Type*} {L : List ℕ} {G : SimpleGraph V} {j : ℕ} (hj : j < L.length)
    (hr : 2 ≤ L[j])
    (hu : ∀ Q, G.IsNClique (size L) Q → ∀ x ∈ Q, ∀ y y', y ∉ Q → y' ∉ Q →
      G.Adj x y → G.Adj x y' → y = y')
    (hf : ∀ Q, G.IsNClique (size L) Q → ∀ T ⊆ Q, (∀ x ∈ T, ∃ y ∉ Q, G.Adj x y) →
      T.card ≤ outBound L)
    {Q : Finset V} (hQ : G.IsNClique (size L) Q) {r : ℕ} (hrj : r = L[j]) (z : Fin r → V)
    (hz : Function.Injective z) (hzQ : ∀ k, z k ∉ Q)
    (hle : ∀ k : Fin r, wt L j k ≤ (mult G Q (z k)).card) : Reads L G j Q z := by
  classical
  subst hrj
  have hdisj : (↑(Finset.univ : Finset (Fin L[j])) : Set (Fin L[j])).PairwiseDisjoint
      fun k => mult G Q (z k) := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun x hxa hxb => hab (hz ?_)
    rw [mem_mult] at hxa hxb
    exact hu Q hQ x hxa.1 _ _ (hzQ a) (hzQ b) hxa.2.symm hxb.2.symm
  let U := Finset.univ.biUnion fun k => mult G Q (z k)
  have hUQ : U ⊆ Q := by
    intro x hx
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hx
    exact (mem_mult.mp hk).1
  have hcardU : U.card = ∑ k, (mult G Q (z k)).card := Finset.card_biUnion hdisj
  have hlow : outBound L ≤ ∑ k, (mult G Q (z k)).card := by
    rw [← sum_wt hj hr]
    exact Finset.sum_le_sum fun k _ => hle k
  have hout : ∀ x ∈ U, ∃ y ∉ Q, G.Adj x y := by
    intro x hx
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hx
    exact ⟨z k, hzQ k, (mem_mult.mp hk).2.symm⟩
  have hUle := hf Q hQ U hUQ hout
  refine ⟨hzQ, fun k => ?_, fun y hy ⟨x, hxQ, hadj⟩ => ?_⟩
  · have hsum : ∑ k : Fin L[j], wt L j k = ∑ k, (mult G Q (z k)).card := by
      rw [sum_wt hj hr]
      omega
    exact ((Finset.sum_eq_sum_iff_of_le fun k _ => hle k).mp hsum k (Finset.mem_univ k)).symm
  · have hxU : x ∈ U := by
      by_contra hxU
      have h := hf Q hQ (insert x U) (Finset.insert_subset hxQ hUQ) (by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact ⟨y, hy, hadj.symm⟩
        · exact hout a ha)
      rw [Finset.card_insert_of_notMem hxU] at h
      omega
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hxU
    exact ⟨k, hu Q hQ x hxQ _ _ (hzQ k) hy (mem_mult.mp hk).2.symm hadj.symm⟩

lemma Good.injHom_of_copy {V W : Type*} {L : List ℕ} {F F' : List FinStructure}
    {G : SimpleGraph V} {H : SimpleGraph W} (hL : ∀ r ∈ L, 2 ≤ r) (_hG : Good L F G)
    (hH : Good L F' H) (f : G.Copy H) :
    ∃ g : ends G (size L) → ends H (size L), (∀ y, (g y).val = f y.val) ∧
      Function.Injective g ∧ ∀ j z, z ∈ (phi L G).rel j → g ∘ z ∈ (phi L H).rel j := by
  classical
  have hfinj : Function.Injective f := f.injective
  have hclique : ∀ Q, G.IsNClique (size L) Q → H.IsNClique (size L) (Q.image f) := by
    intro Q hQ
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      exact f.toHom.map_adj (hQ.isClique ha' hb' fun h => hab (h ▸ rfl))
    · rw [Finset.card_image_of_injective _ hfinj, hQ.card_eq]
  have hnot : ∀ (Q : Finset V) (z : V), z ∉ Q → f z ∉ Q.image f := by
    intro Q z hz h
    obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp h
    exact hz (f.injective hfa ▸ ha)
  have hends : ∀ z ∈ ends G (size L), f z ∈ ends H (size L) := by
    rintro z ⟨Q, hQ, hzQ, x, hx, hadj⟩
    exact ⟨Q.image f, hclique Q hQ, hnot Q z hzQ, f x, Finset.mem_image_of_mem f hx,
      f.toHom.map_adj hadj⟩
  refine ⟨fun z => ⟨f z.val, hends z.val z.2⟩, fun _ => rfl, fun a b h => ?_,
    fun j z hz => ?_⟩
  · exact Subtype.ext (f.injective (congrArg Subtype.val h))
  · obtain ⟨hinj, Q, hQ, hzQ, hm, _⟩ := hz
    have hinj' : Function.Injective fun k => f (z k).val :=
      fun a b h => hinj (Subtype.ext (f.injective h))
    refine ⟨fun a b h => hinj (Subtype.ext (f.injective (congrArg Subtype.val h))),
      Q.image f, hclique Q hQ, ?_⟩
    refine reads_of_le j.2 (hL _ (List.get_mem L j)) hH.uniqueOut hH.fewOut (hclique Q hQ) rfl _
      hinj' (fun k => hnot Q _ (hzQ k)) fun k => ?_
    change wt L j k ≤ (mult H (Q.image f) (f (z k).val)).card
    rw [← hm k, ← Finset.card_image_of_injective _ hfinj]
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    rw [mem_mult] at ha ⊢
    exact ⟨Finset.mem_image_of_mem f ha.1, f.toHom.map_adj ha.2⟩

end CFree.Transfer
