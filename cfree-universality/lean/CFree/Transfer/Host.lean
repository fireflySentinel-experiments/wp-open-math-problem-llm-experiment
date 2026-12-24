module

public import CFree.Transfer.Forbidden
public import CFree.Transfer.Coloured
public import Mathlib.Data.Finsupp.Encodable

@[expose] public section

namespace CFree.Transfer

open CherlinShelah

lemma injHom_trans {L : List ℕ} {U V W : Type*} {A : RelStructure L U} {B : RelStructure L V}
    {C : RelStructure L W} (h : A.InjHom B) (h' : B.InjHom C) : A.InjHom C := by
  obtain ⟨f, hf, hfr⟩ := h
  obtain ⟨g, hg, hgr⟩ := h'
  exact ⟨g ∘ f, hg.comp hf, fun j z hz => hgr j _ (hfr j z hz)⟩

lemma option_fiber {δ γ : Type*} (k : δ → Option γ) (c : γ) :
    Nonempty ({s : {d : δ // (k d).isSome} // (k s.val).get s.2 = c} ≃ {d // k d = some c}) := by
  have h1 : ∀ d, k d = some c → (k d).isSome := fun d h => by
    rw [h]
    rfl
  refine ⟨⟨fun s => ⟨s.val.val, ?_⟩,
    fun d => ⟨⟨d.val, h1 _ d.2⟩, Option.some.inj ((Option.some_get _).trans d.2)⟩,
    fun _ => rfl, fun _ => rfl⟩⟩
  exact (Option.some_get s.val.2).symm.trans (congrArg some s.2)

lemma exists_equiv_option {α β γ : Type*} [Finite α] [Finite β] (f : α → Option γ)
    (g : β → Option γ) (h : Nat.card α = Nat.card β)
    (hc : ∀ c, Nat.card {a // f a = some c} = Nat.card {b // g b = some c}) :
    ∃ e : α ≃ β, ∀ a, g (e a) = f a := by
  classical
  let S := {a : α // (f a).isSome}
  let T := {b : β // (g b).isSome}
  let p : S → γ := fun s => (f s.val).get s.2
  let q : T → γ := fun t => (g t.val).get t.2
  have hfib : ∀ c, Nonempty ({s // p s = c} ≃ {t // q t = c}) := by
    intro c
    obtain ⟨e1⟩ := option_fiber f c
    obtain ⟨e2⟩ := option_fiber g c
    obtain ⟨e3⟩ : Nonempty ({a // f a = some c} ≃ {b // g b = some c}) :=
      ⟨(Finite.equivFinOfCardEq (hc c)).trans (Finite.equivFin _).symm⟩
    exact ⟨e1.trans (e3.trans e2.symm)⟩
  let e0 : S ≃ T := Equiv.ofFiberEquiv fun c => Classical.choice (hfib c)
  have he0 : ∀ s, q (e0 s) = p s := fun s => Equiv.ofFiberEquiv_map _ s
  obtain ⟨e, he⟩ := exists_equiv_comp (f := (Subtype.val : S → α))
    (g := fun s => (e0 s).val) Subtype.val_injective
    (Subtype.val_injective.comp e0.injective) h
  have hsome : ∀ s : S, g (e s.val) = f s.val := by
    intro s
    rw [he]
    have h1 : g (e0 s).val = some (q (e0 s)) := (Option.some_get _).symm
    have h2 : f s.val = some (p s) := (Option.some_get _).symm
    rw [h1, h2, he0]
  refine ⟨e, fun a => ?_⟩
  cases ha : f a with
  | some c => rw [hsome ⟨a, by simp [ha]⟩, ha]
  | none =>
    cases hb : g (e a) with
    | none => rfl
    | some c =>
      obtain ⟨s, hs⟩ := e0.surjective ⟨e a, by simp [hb]⟩
      have h1 : e s.val = e a := by rw [he, hs]
      have h2 := s.2
      rw [e.injective h1, ha] at h2
      exact absurd h2 (by simp)

lemma exists_labelling {X : Type*} (d : X →₀ ℕ) {m : ℕ} (h : ∑ z ∈ d.support, d z ≤ m) :
    ∃ att : Fin m → Option X, ∀ z, Nat.card {a // att a = some z} = d z := by
  classical
  have hcard : Fintype.card (Σ z : d.support, Fin (d z.val)) ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simp only [Fintype.card_fin]
    rwa [Finset.sum_coe_sort d.support fun z => d z]
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
  let att : Fin m → Option X := fun a =>
    if h : a ∈ Set.range ι then some h.choose.1.val else none
  have hatt : ∀ s, att (ι s) = some s.1.val := by
    intro s
    have h : ι s ∈ Set.range ι := ⟨s, rfl⟩
    have e : h.choose = s := ι.injective h.choose_spec
    simp only [att, dite_eq_left h, e]
  have hinv : ∀ a z, att a = some z → ∃ s, ι s = a ∧ s.1.val = z := by
    intro a z ha
    by_cases hr : a ∈ Set.range ι
    · obtain ⟨s, rfl⟩ := hr
      rw [hatt] at ha
      exact ⟨s, rfl, Option.some.inj ha⟩
    · simp only [att, dite_eq_right hr] at ha
      exact absurd ha (by simp)
  refine ⟨att, fun z => ?_⟩
  by_cases hz : z ∈ d.support
  · let k : Fin (d z) → {a // att a = some z} := fun t => ⟨ι ⟨⟨z, hz⟩, t⟩, hatt _⟩
    have hk : Function.Bijective k := by
      refine ⟨fun t t' h => ?_, fun a => ?_⟩
      · have := ι.injective (congrArg Subtype.val h)
        exact eq_of_heq (Sigma.mk.inj_iff.mp this).2
      · obtain ⟨⟨⟨w, hw⟩, t⟩, hs, rfl⟩ := hinv a.val z a.2
        exact ⟨t, Subtype.ext hs⟩
    rw [← Nat.card_eq_of_bijective k hk, Nat.card_fin]
  · have : IsEmpty {a // att a = some z} := by
      refine ⟨fun a => ?_⟩
      obtain ⟨s, _, hs⟩ := hinv a.val z a.2
      exact hz (hs ▸ s.1.2)
    rw [Nat.card_of_isEmpty, Finsupp.notMem_support_iff.mp hz]

section Forms

variable {L : List ℕ} {X : Type*}

noncomputable def formOf (L : List ℕ) (j : Fin L.length) (z : Fin (L.get j) → X) : X →₀ ℕ :=
  ∑ k, Finsupp.single (z k) (wt L j k)

lemma formOf_apply {j : Fin L.length} {z : Fin (L.get j) → X} (hz : Function.Injective z)
    (k : Fin (L.get j)) : formOf L j z (z k) = wt L j k := by
  classical
  rw [formOf, Finsupp.finsetSum_apply, Finset.sum_eq_single k]
  · exact Finsupp.single_eq_same
  · intro b _ hb
    exact Finsupp.single_eq_of_ne fun h => hb (hz h).symm
  · exact fun h => absurd (Finset.mem_univ k) h

lemma formOf_apply_of_notMem {j : Fin L.length} {z : Fin (L.get j) → X} {y : X}
    (hy : y ∉ Set.range z) : formOf L j z y = 0 := by
  classical
  rw [formOf, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun k _ => Finsupp.single_eq_of_ne fun h => hy ⟨k, h.symm⟩

lemma mem_range_of_formOf {j : Fin L.length} {z : Fin (L.get j) → X} {y : X}
    (hy : formOf L j z y ≠ 0) : y ∈ Set.range z := by
  by_contra h
  exact hy (formOf_apply_of_notMem h)

lemma support_formOf [DecidableEq X] (hL : ∀ r ∈ L, 2 ≤ r) {j : Fin L.length}
    {z : Fin (L.get j) → X} (hz : Function.Injective z) :
    (formOf L j z).support = Finset.univ.image z := by
  ext y
  rw [Finsupp.mem_support_iff, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := mem_range_of_formOf h
    exact ⟨k, Finset.mem_univ k, hk⟩
  · rintro ⟨k, _, rfl⟩
    rw [formOf_apply hz]
    exact Nat.one_le_iff_ne_zero.mp (wt_pos j.2 (hL _ (List.get_mem L j)) k.2)

lemma sum_formOf (hL : ∀ r ∈ L, 2 ≤ r) {j : Fin L.length} {z : Fin (L.get j) → X}
    (hz : Function.Injective z) :
    ∑ y ∈ (formOf L j z).support, formOf L j z y = outBound L := by
  classical
  rw [support_formOf hL hz, Finset.sum_image fun a _ b _ h => hz h]
  simp only [formOf_apply hz]
  exact sum_wt j.2 (hL _ (List.get_mem L j))

lemma formOf_inj (hL : ∀ r ∈ L, 2 ≤ r) {j j' : Fin L.length} {z : Fin (L.get j) → X}
    {z' : Fin (L.get j') → X} (hz : Function.Injective z) (hz' : Function.Injective z')
    (h : formOf L j z = formOf L j' z') :
    ∃ e : j = j', ∀ k, z k = z' (Fin.cast (congrArg L.get e) k) := by
  classical
  have hrange : Set.range z = Set.range z' := by
    have h1 := support_formOf hL hz
    rw [h, support_formOf hL hz'] at h1
    have h2 := congrArg (fun s : Finset X => (s : Set X)) h1
    simpa using h2.symm
  let e : Fin (L.get j) ≃ Fin (L.get j') :=
    (Equiv.ofInjective z hz).trans
      ((Equiv.subtypeEquivRight fun x => by rw [hrange]).trans (Equiv.ofInjective z' hz').symm)
  have he : ∀ k, z' (e k) = z k := by
    intro k
    simp only [e, Equiv.trans_apply]
    rw [Equiv.apply_ofInjective_symm hz']
    rfl
  have hw : ∀ k, wt L j' (e k) = wt L j k := by
    intro k
    rw [← formOf_apply hz' (e k), ← h, he k, formOf_apply hz]
  obtain ⟨hj, hv⟩ := wt_unique hL e hw
  subst hj
  refine ⟨rfl, fun k => ?_⟩
  rw [← he k]
  exact congrArg z' (Fin.ext (hv k))

end Forms

lemma host {L : List ℕ} (hL : ∀ r ∈ L, 2 ≤ r) {F : List FinStructure} {X : Type}
    [Countable X] (Z : RelStructure L X) (hZ : InClass F Z) :
    ∃ (V : Type) (_ : Countable V) (J : SimpleGraph V), Good L F J ∧
      ∃ E : X ≃ ends J (size L), (∀ j z, E ∘ z ∈ (phi L J).rel j ↔ z ∈ Z.rel j) ∧
        ∀ (V' : Type) [Countable V'] (G : SimpleGraph V'), Good L F G →
          ∀ h : ends G (size L) → X, Function.Injective h →
            (∀ j z, z ∈ (phi L G).rel j → h ∘ z ∈ Z.rel j) →
              ∃ φ : G ↪g J, ∀ y : ends G (size L), φ y.val = (E (h y)).val := by
  classical
  have hm := two_le_size L
  have hsize : size L = outBound L + 2 := rfl
  have h9 := nine_le_outBound L
  obtain ⟨W, hW, H, cw, htame, huniv⟩ := exists_coloured (X := X) (m := size L) hm
  let Allowed : (X →₀ ℕ) → Prop := fun d => (∑ z ∈ d.support, d z) ≤ outBound L ∧
    ∀ (j : Fin L.length) (z : Fin (L.get j) → X), Function.Injective z →
      d = formOf L j z → z ∈ Z.rel j
  let D := {d : X →₀ ℕ // Allowed d}
  have hlab : ∀ d : D, ∃ att : Fin (size L) → Option X,
      ∀ z, Nat.card {a // att a = some z} = d.val z :=
    fun d => exists_labelling d.val (le_trans d.2.1 (by omega))
  choose att hatt using hlab
  let Vtx := X ⊕ (((D × ℕ) × Fin (size L)) ⊕ W)
  let px : X → Vtx := Sum.inl
  let pc : D × ℕ → Fin (size L) → Vtx := fun c a => Sum.inr (Sum.inl (c, a))
  let pw : W → Vtx := fun w => Sum.inr (Sum.inr w)
  let R : Vtx → Vtx → Prop := fun u v =>
    match u, v with
    | Sum.inr (Sum.inl (c, _)), Sum.inr (Sum.inl (c', _)) => c = c'
    | Sum.inl z, Sum.inr (Sum.inl (c, a)) => att c.1 a = some z
    | Sum.inr (Sum.inr w), Sum.inr (Sum.inr w') => H.Adj w w'
    | Sum.inl z, Sum.inr (Sum.inr w) => cw w = some z
    | _, _ => False
  let J : SimpleGraph Vtx := SimpleGraph.fromRel R
  have jxx : ∀ z z', ¬ J.Adj (px z) (px z') := by
    intro z z' h
    rcases h.2 with h | h <;> exact h
  have jxc : ∀ z c a, J.Adj (px z) (pc c a) ↔ att c.1 a = some z := by
    intro z c a
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · exact False.elim h
    · exact fun h => ⟨Sum.inl_ne_inr, Or.inl h⟩
  have jxw : ∀ z w, J.Adj (px z) (pw w) ↔ cw w = some z := by
    intro z w
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · exact False.elim h
    · exact fun h => ⟨Sum.inl_ne_inr, Or.inl h⟩
  have jcc : ∀ c a c' a', J.Adj (pc c a) (pc c' a') ↔ c = c' ∧ a ≠ a' := by
    intro c a c' a'
    constructor
    · rintro ⟨hne, h⟩
      have hc : c = c' := h.elim (fun h => h) Eq.symm
      subst hc
      exact ⟨rfl, fun e => hne (e ▸ rfl)⟩
    · rintro ⟨rfl, h⟩
      refine ⟨fun e => h ?_, Or.inl rfl⟩
      exact congrArg Prod.snd (Sum.inl_injective (Sum.inr_injective e))
  have jcw : ∀ c a w, ¬ J.Adj (pc c a) (pw w) := by
    intro c a w h
    rcases h.2 with h | h <;> exact h
  have jww : ∀ w w', J.Adj (pw w) (pw w') ↔ H.Adj w w' := by
    intro w w'
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · exact H.symm.symm _ _ h
    · exact fun h => ⟨fun e => h.ne (Sum.inr_injective (Sum.inr_injective e)), Or.inl h⟩
  have vcases : ∀ v : Vtx, (∃ z, v = px z) ∨ (∃ c a, v = pc c a) ∨ ∃ w, v = pw w := by
    rintro (z | ⟨c, a⟩ | w)
    · exact Or.inl ⟨z, rfl⟩
    · exact Or.inr (Or.inl ⟨c, a, rfl⟩)
    · exact Or.inr (Or.inr ⟨w, rfl⟩)
  have pc_inj : ∀ c a c' a', pc c a = pc c' a' → c = c' ∧ a = a' := by
    intro c a c' a' h
    exact Prod.mk.inj (Sum.inl_injective (Sum.inr_injective h))
  have px_inj : Function.Injective px := fun _ _ h => Sum.inl_injective h
  have pc_ne_px : ∀ c a z, pc c a ≠ px z := fun _ _ _ => Sum.inr_ne_inl
  let block : D × ℕ → Finset Vtx := fun c => Finset.univ.image (pc c)
  have mem_block : ∀ c v, v ∈ block c ↔ ∃ a, pc c a = v := by
    intro c v
    simp [block]
  have card_block : ∀ c, (block c).card = size L := by
    intro c
    rw [Finset.card_image_of_injective _ fun a b h => (pc_inj _ _ _ _ h).2, Finset.card_univ,
      Fintype.card_fin]
  have clique_block : ∀ c, J.IsNClique (size L) (block c) := by
    intro c
    refine ⟨fun u hu v hv huv => ?_, card_block c⟩
    obtain ⟨a, rfl⟩ := (mem_block c u).mp hu
    obtain ⟨b, rfl⟩ := (mem_block c v).mp hv
    exact (jcc _ _ _ _).mpr ⟨rfl, fun e => huv (e ▸ rfl)⟩
  have notMem_block_px : ∀ c z, px z ∉ block c := by
    intro c z h
    obtain ⟨a, ha⟩ := (mem_block _ _).mp h
    exact pc_ne_px _ _ _ ha
  have clique_eq : ∀ Q, J.IsNClique (size L) Q → ∃ c, Q = block c := by
    intro Q hQ
    by_cases hcopy : ∃ c a, pc c a ∈ Q
    · obtain ⟨c, a0, h0⟩ := hcopy
      refine ⟨c, Finset.eq_of_subset_of_card_le (fun x hx => ?_)
        (by rw [card_block, hQ.card_eq])⟩
      by_contra hxb
      have hx0 : pc c a0 ≠ x := fun e => hxb (e ▸ (mem_block _ _).mpr ⟨a0, rfl⟩)
      have hadj0 := hQ.isClique h0 hx hx0
      have hxz : ∃ z, x = px z ∧ att c.1 a0 = some z := by
        rcases vcases x with ⟨z, rfl⟩ | ⟨c', a', rfl⟩ | ⟨w, rfl⟩
        · exact ⟨z, rfl, (jxc _ _ _).mp hadj0.symm⟩
        · obtain ⟨rfl, _⟩ := (jcc _ _ _ _).mp hadj0
          exact absurd ((mem_block _ _).mpr ⟨a', rfl⟩) hxb
        · exact absurd hadj0 (jcw _ _ _)
      obtain ⟨z, rfl, hz⟩ := hxz
      have hrest : ∀ y ∈ Q.erase (px z), ∃ a, pc c a = y ∧ att c.1 a = some z := by
        intro y hy
        obtain ⟨hyx, hyQ⟩ := Finset.mem_erase.mp hy
        have hyb : ∃ a, pc c a = y := by
          by_cases hy0 : y = pc c a0
          · exact ⟨a0, hy0.symm⟩
          have hady := hQ.isClique h0 hyQ (Ne.symm hy0)
          rcases vcases y with ⟨z', rfl⟩ | ⟨c', a', rfl⟩ | ⟨w, rfl⟩
          · have h1 := (jxc _ _ _).mp hady.symm
            rw [hz] at h1
            exact absurd (congrArg px (Option.some.inj h1).symm) hyx
          · obtain ⟨rfl, _⟩ := (jcc _ _ _ _).mp hady
            exact ⟨a', rfl⟩
          · exact absurd hady (jcw _ _ _)
        obtain ⟨a, rfl⟩ := hyb
        exact ⟨a, rfl, (jxc _ _ _).mp (hQ.isClique hx hyQ (Ne.symm hyx))⟩
      have hle : (Q.erase (px z)).card ≤ Nat.card {a // att c.1 a = some z} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        refine le_trans (Finset.card_le_card fun y hy => ?_)
          (Finset.card_image_le (f := pc c))
        obtain ⟨a, rfl, ha⟩ := hrest y hy
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
      rw [Finset.card_erase_of_mem hx, hQ.card_eq, hatt] at hle
      have hzs : z ∈ c.1.val.support := Finsupp.mem_support_iff.mpr (by omega)
      have hsum : c.1.val z ≤ ∑ y ∈ c.1.val.support, c.1.val y :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hzs
      have := c.1.2.1
      omega
    · exfalso
      have hW' : ∀ (s : ℕ) (T : Finset Vtx), J.IsNClique s T → (∀ v ∈ T, ∃ w, pw w = v) →
          ∃ T' : Finset W, H.IsNClique s T' ∧ ∀ w ∈ T', pw w ∈ T := by
        intro s T hT hall
        have hpw : Function.Injective pw := fun _ _ h =>
          Sum.inr_injective (Sum.inr_injective h)
        refine ⟨T.preimage pw hpw.injOn, ⟨fun a ha b hb hab => ?_, ?_⟩,
          fun w hw => Finset.mem_preimage.mp hw⟩
        · rw [Finset.coe_preimage] at ha hb
          exact (jww a b).mp (hT.isClique ha hb fun e => hab (hpw e))
        · rw [Finset.card_preimage, Finset.filter_true_of_mem, hT.card_eq]
          exact hall
      by_cases hx : ∃ z, px z ∈ Q
      · obtain ⟨z, hz⟩ := hx
        have hrest : ∀ v ∈ Q.erase (px z), ∃ w, pw w = v ∧ cw w = some z := by
          intro v hv
          obtain ⟨hvz, hvQ⟩ := Finset.mem_erase.mp hv
          have hadj := hQ.isClique hz hvQ (Ne.symm hvz)
          rcases vcases v with ⟨z', rfl⟩ | ⟨c, a, rfl⟩ | ⟨w, rfl⟩
          · exact absurd hadj (jxx _ _)
          · exact absurd ⟨c, a, hvQ⟩ hcopy
          · exact ⟨w, rfl, (jxw _ _).mp hadj⟩
        have hE : J.IsNClique (size L - 1) (Q.erase (px z)) := by
          refine ⟨hQ.isClique.subset (Finset.coe_subset.mpr (Finset.erase_subset _ _)), ?_⟩
          rw [Finset.card_erase_of_mem hz, hQ.card_eq]
        obtain ⟨T', hT', hmem⟩ := hW' _ _ hE fun v hv => by
          obtain ⟨w, hw, _⟩ := hrest v hv
          exact ⟨w, hw⟩
        obtain ⟨w, hw, hwz⟩ := htame.2 z T' hT'
        obtain ⟨w', hw', hcw⟩ := hrest _ (hmem w hw)
        rw [Sum.inr_injective (Sum.inr_injective hw')] at hcw
        exact hwz hcw
      · have hall : ∀ v ∈ Q, ∃ w, pw w = v := by
          intro v hv
          rcases vcases v with ⟨z, rfl⟩ | ⟨c, a, rfl⟩ | ⟨w, rfl⟩
          · exact absurd ⟨z, hv⟩ hx
          · exact absurd ⟨c, a, hv⟩ hcopy
          · exact ⟨w, rfl⟩
        obtain ⟨T', hT', _⟩ := hW' _ _ hQ hall
        exact htame.1 T' hT'
  have blocks_ne : ∀ c c', block c ≠ block c' → c ≠ c' := fun c c' h e => h (e ▸ rfl)
  have out_block : ∀ c a y, y ∉ block c → J.Adj (pc c a) y →
      ∃ z, y = px z ∧ att c.1 a = some z := by
    intro c a y hy hadj
    rcases vcases y with ⟨z, rfl⟩ | ⟨c', a', rfl⟩ | ⟨w, rfl⟩
    · exact ⟨z, rfl, (jxc _ _ _).mp hadj.symm⟩
    · obtain ⟨rfl, _⟩ := (jcc _ _ _ _).mp hadj
      exact absurd ((mem_block _ _).mpr ⟨a', rfl⟩) hy
    · exact absurd hadj (jcw _ _ _)
  have card_mult : ∀ c z, (mult J (block c) (px z)).card = c.1.val z := by
    intro c z
    have h : mult J (block c) (px z) =
        (Finset.univ.filter fun a => att c.1 a = some z).image (pc c) := by
      ext v
      rw [mem_mult, mem_block, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, rfl⟩, hadj⟩
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, (jxc _ _ _).mp hadj⟩, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, rfl⟩, (jxc _ _ _).mpr (Finset.mem_filter.mp ha).2⟩
    rw [h, Finset.card_image_of_injective _ fun a b h => (pc_inj _ _ _ _ h).2,
      ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hatt]
  have exists_att : ∀ (c : D × ℕ) z, c.1.val z ≠ 0 → ∃ a, att c.1 a = some z := by
    intro c z h
    rw [← hatt] at h
    obtain ⟨⟨a, ha⟩⟩ := (Nat.card_ne_zero.mp h).1
    exact ⟨a, ha⟩
  have allowed_single : ∀ z : X, Allowed (Finsupp.single z 1) := by
    intro z
    refine ⟨?_, fun j y hy h => ?_⟩
    · rw [Finsupp.support_single z (by omega : (1 : ℕ) ≠ 0), Finset.sum_singleton,
        Finsupp.single_eq_same]
      omega
    · have h1 := congrArg (fun d : X →₀ ℕ => d.support.card) h
      simp only [Finsupp.support_single z (by omega : (1 : ℕ) ≠ 0), Finset.card_singleton,
        support_formOf hL hy, Finset.card_image_of_injective _ hy, Finset.card_univ,
        Fintype.card_fin] at h1
      have := hL _ (List.get_mem L j)
      omega
  have ends_px : ∀ z, px z ∈ ends J (size L) := by
    intro z
    let c : D × ℕ := (⟨Finsupp.single z 1, allowed_single z⟩, 0)
    obtain ⟨a, ha⟩ := exists_att c z (by simp [c])
    exact ⟨block c, clique_block c, notMem_block_px c z, pc c a,
      (mem_block _ _).mpr ⟨a, rfl⟩, (jxc _ _ _).mpr ha⟩
  have of_ends : ∀ y ∈ ends J (size L), ∃ z, y = px z := by
    rintro y ⟨Q, hQ, hyQ, x, hx, hadj⟩
    obtain ⟨c, rfl⟩ := clique_eq Q hQ
    obtain ⟨a, rfl⟩ := (mem_block _ _).mp hx
    obtain ⟨z, hz, _⟩ := out_block c a y hyQ hadj.symm
    exact ⟨z, hz⟩
  let eX : X → ends J (size L) := fun z => ⟨px z, ends_px z⟩
  have eX_inj : Function.Injective eX := fun a b h =>
    Sum.inl_injective (congrArg Subtype.val h)
  have eX_surj : Function.Surjective eX := by
    rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := of_ends y hy
    exact ⟨z, rfl⟩
  let E : X ≃ ends J (size L) := Equiv.ofBijective eX ⟨eX_inj, eX_surj⟩
  have hfwd_map : ∃ f : X → ends J (size L), f = eX ∧
      ∀ j z, z ∈ Z.rel j → f ∘ z ∈ (phi L J).rel j := by
    refine ⟨eX, rfl, fun j z hz => ?_⟩
    have hz' : Function.Injective z := Z.distinct j z hz
    have hal : Allowed (formOf L j z) := by
      refine ⟨(sum_formOf hL hz').le, fun j' y hy h => ?_⟩
      obtain ⟨e, he⟩ := formOf_inj hL hz' hy h
      subst e
      have : z = y := funext fun k => by simpa using he k
      rwa [← this]
    let c : D × ℕ := (⟨formOf L j z, hal⟩, 0)
    refine ⟨eX_inj.comp hz', block c, clique_block c, fun k => notMem_block_px c _,
      fun k => ?_, fun y hy hex => ?_⟩
    · change (mult J (block c) (px (z k))).card = wt L j k
      rw [card_mult]
      exact formOf_apply hz' k
    · obtain ⟨x, hx, hadj⟩ := hex
      obtain ⟨a, rfl⟩ := (mem_block _ _).mp hx
      obtain ⟨y0, rfl, ha⟩ := out_block c a y hy hadj.symm
      have h0 : c.1.val y0 ≠ 0 := by
        rw [← hatt]
        exact Nat.card_ne_zero.mpr ⟨⟨⟨a, ha⟩⟩, inferInstance⟩
      obtain ⟨k, hk⟩ := mem_range_of_formOf h0
      exact ⟨k, congrArg px hk⟩
  have hbwd_map : ∀ j z, z ∈ (phi L J).rel j → E.symm ∘ z ∈ Z.rel j := by
    intro j z hz
    obtain ⟨hzinj, Q, hQ, hzQ, hmul, hsupp⟩ := hz
    obtain ⟨c, rfl⟩ := clique_eq Q hQ
    have hinj : Function.Injective (E.symm ∘ z) := E.symm.injective.comp hzinj
    have hval : ∀ k, (z k).val = px (E.symm (z k)) := by
      intro k
      exact (congrArg Subtype.val (E.apply_symm_apply (z k))).symm
    refine c.1.2.2 j _ hinj (Finsupp.ext fun y => ?_)
    by_cases hy : y ∈ Set.range (E.symm ∘ z)
    · obtain ⟨k, rfl⟩ := hy
      rw [formOf_apply hinj, ← card_mult]
      change (mult J (block c) (px (E.symm (z k)))).card = _
      rw [← hval]
      exact hmul k
    · rw [formOf_apply_of_notMem hy]
      by_contra h0
      obtain ⟨a, ha⟩ := exists_att c y h0
      obtain ⟨k, hk⟩ := hsupp (px y) (notMem_block_px c y)
        ⟨pc c a, (mem_block _ _).mpr ⟨a, rfl⟩, (jxc _ _ _).mpr ha⟩
      refine hy ⟨k, px_inj ?_⟩
      exact (hval k).symm.trans hk
  have good : Good L F J := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro Q Q' hQ hQ' hne
      obtain ⟨c, rfl⟩ := clique_eq Q hQ
      obtain ⟨c', rfl⟩ := clique_eq Q' hQ'
      refine Finset.disjoint_left.mpr fun x hx hx' => blocks_ne _ _ hne ?_
      obtain ⟨a, rfl⟩ := (mem_block _ _).mp hx
      obtain ⟨a', h⟩ := (mem_block _ _).mp hx'
      exact (pc_inj _ _ _ _ h).1.symm
    · intro Q Q' hQ hQ' hne x hx y hy hadj
      obtain ⟨c, rfl⟩ := clique_eq Q hQ
      obtain ⟨c', rfl⟩ := clique_eq Q' hQ'
      obtain ⟨a, rfl⟩ := (mem_block _ _).mp hx
      obtain ⟨a', rfl⟩ := (mem_block _ _).mp hy
      exact blocks_ne _ _ hne ((jcc _ _ _ _).mp hadj).1
    · intro Q hQ x hx y y' hy hy' h h'
      obtain ⟨c, rfl⟩ := clique_eq Q hQ
      obtain ⟨a, rfl⟩ := (mem_block _ _).mp hx
      obtain ⟨z, rfl, hz⟩ := out_block c a y hy h
      obtain ⟨z', rfl, hz'⟩ := out_block c a y' hy' h'
      rw [hz] at hz'
      exact congrArg px (Option.some.inj hz')
    · intro Q hQ T hT hout
      obtain ⟨c, rfl⟩ := clique_eq Q hQ
      have hsub : T ⊆ c.1.val.support.biUnion fun z => mult J (block c) (px z) := by
        intro x hx
        obtain ⟨y, hy, hadj⟩ := hout x hx
        obtain ⟨a, rfl⟩ := (mem_block _ _).mp (hT hx)
        obtain ⟨z, rfl, hz⟩ := out_block c a y hy hadj
        refine Finset.mem_biUnion.mpr ⟨z, Finsupp.mem_support_iff.mpr ?_,
          mem_mult.mpr ⟨hT hx, hadj.symm⟩⟩
        rw [← hatt]
        exact Nat.card_ne_zero.mpr ⟨⟨⟨a, hz⟩⟩, inferInstance⟩
      refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
      simp only [card_mult]
      exact c.1.2.1
    · intro y hy y' hy' hadj
      obtain ⟨z, rfl⟩ := of_ends y hy
      obtain ⟨z', rfl⟩ := of_ends y' hy'
      exact jxx _ _ hadj
    · intro v y hy y' hy' h h'
      obtain ⟨z, rfl⟩ := of_ends y hy
      obtain ⟨z', rfl⟩ := of_ends y' hy'
      refine congrArg px (Option.some.inj ?_)
      rcases vcases v with ⟨x, rfl⟩ | ⟨c, a, rfl⟩ | ⟨w, rfl⟩
      · exact absurd h (jxx _ _)
      · exact ((jxc _ _ _).mp h.symm).symm.trans ((jxc _ _ _).mp h'.symm)
      · exact ((jxw _ _).mp h.symm).symm.trans ((jxw _ _).mp h'.symm)
    · intro A hA h
      exact hZ A hA (injHom_trans h ⟨E.symm, E.symm.injective, hbwd_map⟩)
  have hiff : ∀ j z, E ∘ z ∈ (phi L J).rel j ↔ z ∈ Z.rel j := by
    intro j z
    obtain ⟨f, rfl, hf⟩ := hfwd_map
    refine ⟨fun h => ?_, fun h => hf j z h⟩
    have h' := hbwd_map j _ h
    have e : E.symm ∘ (E ∘ z) = z := funext fun k => E.symm_apply_apply (z k)
    rwa [e] at h'
  refine ⟨Vtx, inferInstance, J, good, E, hiff, fun V' _ G hG h hinj hhom => ?_⟩
  have end_notMem : ∀ y ∈ ends G (size L), ∀ Q, G.IsNClique (size L) Q → y ∉ Q :=
    fun y hy Q hQ => notMem_of_mem_ends hG.noEdge hy hQ
  let Cl := {Q : Finset V' // G.IsNClique (size L) Q}
  have ends_of : ∀ (Q : Cl) x, x ∈ Q.val → ∀ y ∉ Q.val, G.Adj x y → y ∈ ends G (size L) :=
    fun Q x hx y hy hadj => ⟨Q.val, Q.2, hy, x, hx, hadj.symm⟩
  have hlabel : ∀ Q : Cl, ∃ lab : V' → Option X, ∀ x ∈ Q.val, ∀ z,
      lab x = some z ↔ ∃ y : ends G (size L), y.val ∉ Q.val ∧ G.Adj x y.val ∧ h y = z := by
    intro Q
    let lab : V' → Option X := fun x =>
      if e : ∃ y : ends G (size L), y.val ∉ Q.val ∧ G.Adj x y.val then some (h e.choose)
      else none
    refine ⟨lab, fun x hx z => ?_⟩
    by_cases e : ∃ y : ends G (size L), y.val ∉ Q.val ∧ G.Adj x y.val
    · have hl : lab x = some (h e.choose) := dite_eq_left e
      rw [hl, Option.some.injEq]
      refine ⟨fun hz => ⟨e.choose, e.choose_spec.1, e.choose_spec.2, hz⟩, ?_⟩
      rintro ⟨y, hy, hadj, rfl⟩
      exact congrArg h (Subtype.ext
        (hG.uniqueOut Q.val Q.2 x hx _ _ e.choose_spec.1 hy e.choose_spec.2 hadj))
    · have hl : lab x = none := dite_eq_right e
      rw [hl]
      refine ⟨fun hz => absurd hz (by simp), ?_⟩
      rintro ⟨y, hy, hadj, _⟩
      exact absurd ⟨y, hy, hadj⟩ e
  choose lab hlab' using hlabel
  let dQ : Cl → X →₀ ℕ := fun Q => ∑ x ∈ Q.val, (lab Q x).elim 0 fun z => Finsupp.single z 1
  have dQ_apply : ∀ Q z, dQ Q z = (Q.val.filter fun x => lab Q x = some z).card := by
    intro Q z
    rw [Finset.card_filter]
    simp only [dQ, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases hx : lab Q x with
    | none => simp
    | some w => simp [Finsupp.single_apply]
  have dQ_mult : ∀ (Q : Cl) (y : ends G (size L)), dQ Q (h y) = (mult G Q.val y.val).card := by
    intro Q y
    rw [dQ_apply]
    congr 1
    ext x
    rw [Finset.mem_filter, mem_mult]
    refine and_congr_right fun hx => ?_
    rw [hlab' Q x hx]
    constructor
    · rintro ⟨y', _, hadj, e⟩
      rw [hinj e] at hadj
      exact hadj.symm
    · exact fun hadj => ⟨y, end_notMem y.val y.2 _ Q.2, hadj.symm, rfl⟩
  have dQ_pos : ∀ Q z, dQ Q z ≠ 0 →
      ∃ y : ends G (size L), h y = z ∧ ∃ x ∈ Q.val, G.Adj y.val x := by
    intro Q z hz
    rw [dQ_apply] at hz
    obtain ⟨x, hx⟩ := Finset.card_ne_zero.mp hz
    rw [Finset.mem_filter] at hx
    obtain ⟨y, _, hadj, e⟩ := (hlab' Q x hx.1 z).mp hx.2
    exact ⟨y, e, x, hx.1, hadj.symm⟩
  have dQ_sum : ∀ Q, ∑ z ∈ (dQ Q).support, dQ Q z ≤ outBound L := by
    intro Q
    let T := Q.val.filter fun x => (lab Q x).isSome
    have hT : T.card ≤ outBound L := by
      refine hG.fewOut Q.val Q.2 T (Finset.filter_subset _ _) fun x hx => ?_
      rw [Finset.mem_filter] at hx
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hx.2
      obtain ⟨y, hy, hadj, _⟩ := (hlab' Q x hx.1 z).mp hz
      exact ⟨y.val, hy, hadj⟩
    refine le_trans ?_ hT
    have hfib : ∀ z, dQ Q z = (T.filter fun x => lab Q x = some z).card := by
      intro z
      rw [dQ_apply]
      congr 1
      ext x
      simp only [T, Finset.mem_filter]
      constructor
      · rintro ⟨hx, e⟩
        exact ⟨⟨hx, by rw [e]; rfl⟩, e⟩
      · rintro ⟨⟨hx, _⟩, e⟩
        exact ⟨hx, e⟩
    simp only [hfib]
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
    · intro a _ b _ hab
      refine Finset.disjoint_left.mpr fun x hxa hxb => hab ?_
      rw [Finset.mem_filter] at hxa hxb
      exact Option.some.inj (hxa.2.symm.trans hxb.2)
  have dQ_allowed : ∀ Q, Allowed (dQ Q) := by
    intro Q
    refine ⟨dQ_sum Q, fun j z hz e => ?_⟩
    have hr : 2 ≤ L.get j := hL _ (List.get_mem L j)
    have hpos : ∀ k : Fin (L.get j), wt L j k ≠ 0 := fun k =>
      Nat.one_le_iff_ne_zero.mp (wt_pos j.2 hr k.2)
    have hpre : ∀ k, ∃ y : ends G (size L), h y = z k := by
      intro k
      have : dQ Q (z k) ≠ 0 := by
        rw [e, formOf_apply hz]
        exact hpos k
      obtain ⟨y, hy, _⟩ := dQ_pos Q _ this
      exact ⟨y, hy⟩
    choose y hy using hpre
    have hyinj : Function.Injective y := fun a b hab => hz (by rw [← hy a, ← hy b, hab])
    have hmem : y ∈ (phi L G).rel j := by
      refine ⟨hyinj, Q.val, Q.2, fun k => end_notMem _ (y k).2 _ Q.2, fun k => ?_,
        fun y0 hy0 hex => ?_⟩
      · rw [← dQ_mult, hy, e, formOf_apply hz]
      · obtain ⟨x, hx, hadj⟩ := hex
        have h0 : y0 ∈ ends G (size L) := ⟨Q.val, Q.2, hy0, x, hx, hadj⟩
        have : dQ Q (h ⟨y0, h0⟩) ≠ 0 := by
          rw [dQ_mult]
          exact Finset.card_ne_zero.mpr ⟨x, mem_mult.mpr ⟨hx, hadj⟩⟩
        rw [e] at this
        obtain ⟨k, hk⟩ := mem_range_of_formOf this
        rw [← hy k] at hk
        exact ⟨k, congrArg Subtype.val (hinj hk)⟩
    have := hhom j y hmem
    have hcomp : h ∘ y = z := funext hy
    rwa [hcomp] at this
  obtain ⟨num, hnum⟩ : ∃ num : Cl → ℕ, Function.Injective num :=
    Countable.exists_injective_nat Cl
  let cp : Cl → D × ℕ := fun Q => (⟨dQ Q, dQ_allowed Q⟩, num Q)
  have cp_inj : Function.Injective cp := fun a b e => hnum (congrArg Prod.snd e)
  have hsig : ∀ Q : Cl, ∃ σ : {x // x ∈ Q.val} ≃ Fin (size L),
      ∀ x, att (cp Q).1 (σ x) = lab Q x.val := by
    intro Q
    refine exists_equiv_option (fun x : {x // x ∈ Q.val} => lab Q x.val) (att (cp Q).1)
      ?_ fun z => ?_
    · rw [Nat.card_eq_fintype_card, Fintype.card_coe, Q.2.card_eq, Nat.card_fin]
    · rw [hatt]
      change _ = dQ Q z
      rw [dQ_apply, ← Nat.card_eq_finsetCard]
      exact Nat.card_congr
        ((Equiv.subtypeSubtypeEquivSubtypeInter (fun x => x ∈ Q.val)
          (fun x => lab Q x = some z)).trans
          (Equiv.subtypeEquivRight fun x => by rw [Finset.mem_filter]))
  choose σ hσ using hsig
  let Rest : Set V' := {v | v ∉ ends G (size L) ∧ ∀ Q : Cl, v ∉ Q.val}
  have hcol : ∃ colR : Rest → Option X, ∀ (v : Rest) z,
      colR v = some z ↔ ∃ y : ends G (size L), G.Adj v.val y.val ∧ h y = z := by
    let colR : Rest → Option X := fun v =>
      if e : ∃ y : ends G (size L), G.Adj v.val y.val then some (h e.choose) else none
    refine ⟨colR, fun v z => ?_⟩
    by_cases e : ∃ y : ends G (size L), G.Adj v.val y.val
    · have hl : colR v = some (h e.choose) := dite_eq_left e
      rw [hl, Option.some.injEq]
      refine ⟨fun hz => ⟨e.choose, e.choose_spec, hz⟩, ?_⟩
      rintro ⟨y, hadj, rfl⟩
      exact congrArg h (Subtype.ext
        (hG.uniqueEnd v.val _ e.choose.2 _ y.2 e.choose_spec hadj))
    · have hl : colR v = none := dite_eq_right e
      rw [hl]
      refine ⟨fun hz => absurd hz (by simp), ?_⟩
      rintro ⟨y, hadj, _⟩
      exact absurd ⟨y, hadj⟩ e
  obtain ⟨colR, hcolR⟩ := hcol
  have hrest_tame : Tame (size L) (G.induce Rest) colR := by
    have hmap : ∀ (s : ℕ) (T : Finset Rest), (G.induce Rest).IsNClique s T →
        G.IsNClique s (T.map (Function.Embedding.subtype _)) := fun s T hT =>
      isNClique_map (SimpleGraph.Embedding.induce Rest) hT
    refine ⟨fun T hT => ?_, fun x T hT => ?_⟩
    · have h1 := hmap _ _ hT
      obtain ⟨v, hv⟩ : T.Nonempty := Finset.card_pos.mp (by rw [hT.card_eq]; omega)
      exact v.2.2 ⟨_, h1⟩ (Finset.mem_map_of_mem _ hv)
    · by_contra hall
      push Not at hall
      obtain ⟨v, hv⟩ : T.Nonempty := Finset.card_pos.mp (by rw [hT.card_eq]; omega)
      obtain ⟨y, _, hy⟩ := (hcolR v x).mp (hall v hv)
      have hadj : ∀ u ∈ T.map (Function.Embedding.subtype _), G.Adj y.val u := by
        intro u hu
        obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨y', hadj, hy'⟩ := (hcolR u' x).mp (hall u' hu')
        rw [hinj (hy'.trans hy.symm)] at hadj
        exact hadj.symm
      have h1 := (hmap _ _ hT).insert hadj
      have h2 : size L - 1 + 1 = size L := by omega
      rw [h2] at h1
      exact v.2.2 ⟨_, h1⟩ (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hv))
  obtain ⟨ε, hε⟩ := huniv Rest (G.induce Rest) colR hrest_tame
  have vclass : ∀ v : V', v ∈ ends G (size L) ∨ (∃ Q : Cl, v ∈ Q.val) ∨ v ∈ Rest := by
    intro v
    by_cases h1 : v ∈ ends G (size L)
    · exact Or.inl h1
    by_cases h2 : ∃ Q : Cl, v ∈ Q.val
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr ⟨h1, fun Q hv => h2 ⟨Q, hv⟩⟩)
  let φ : V' → Vtx := fun v =>
    if h1 : v ∈ ends G (size L) then px (h ⟨v, h1⟩)
    else if h2 : ∃ Q : Cl, v ∈ Q.val then
      pc (cp h2.choose) (σ h2.choose ⟨v, h2.choose_spec⟩)
    else pw (ε ⟨v, h1, fun Q hv => h2 ⟨Q, hv⟩⟩)
  have φA : ∀ v (h1 : v ∈ ends G (size L)), φ v = px (h ⟨v, h1⟩) := fun v h1 => dite_eq_left h1
  have φB : ∀ (Q : Cl) v (hv : v ∈ Q.val), φ v = pc (cp Q) (σ Q ⟨v, hv⟩) := by
    intro Q v hv
    have h1 : v ∉ ends G (size L) := fun h1 => end_notMem v h1 _ Q.2 hv
    have h2 : ∃ Q : Cl, v ∈ Q.val := ⟨Q, hv⟩
    have key : ∀ (Q' : Cl) (hv' : v ∈ Q'.val),
        pc (cp Q') (σ Q' ⟨v, hv'⟩) = pc (cp Q) (σ Q ⟨v, hv⟩) := by
      intro Q' hv'
      have e : Q' = Q := by
        by_contra hne
        exact Finset.disjoint_left.mp
          (hG.disjoint _ _ Q'.2 Q.2 fun e => hne (Subtype.ext e)) hv' hv
      subst e
      rfl
    simp only [φ, dite_eq_right h1, dite_eq_left h2]
    exact key _ _
  have φC : ∀ v (hv : v ∈ Rest), φ v = pw (ε ⟨v, hv⟩) := by
    intro v hv
    have h2 : ¬ ∃ Q : Cl, v ∈ Q.val := fun ⟨Q, h⟩ => hv.2 Q h
    simp only [φ, dite_eq_right hv.1, dite_eq_right h2]
  have adjAB : ∀ u (hu : u ∈ ends G (size L)) (Q : Cl) v (hv : v ∈ Q.val),
      J.Adj (φ u) (φ v) ↔ G.Adj u v := by
    intro u hu Q v hv
    rw [φA u hu, φB Q v hv, jxc, hσ, hlab' Q v hv]
    constructor
    · rintro ⟨y, _, hadj, e⟩
      rw [hinj e] at hadj
      exact hadj.symm
    · exact fun hadj => ⟨⟨u, hu⟩, end_notMem u hu _ Q.2, hadj.symm, rfl⟩
  have adjAC : ∀ u (hu : u ∈ ends G (size L)) v (hv : v ∈ Rest),
      J.Adj (φ u) (φ v) ↔ G.Adj u v := by
    intro u hu v hv
    rw [φA u hu, φC v hv, jxw, hε, hcolR]
    constructor
    · rintro ⟨y, hadj, e⟩
      rw [hinj e] at hadj
      exact hadj.symm
    · exact fun hadj => ⟨⟨u, hu⟩, hadj.symm, rfl⟩
  have adjBC : ∀ (Q : Cl) u (hu : u ∈ Q.val) v (hv : v ∈ Rest),
      J.Adj (φ u) (φ v) ↔ G.Adj u v := by
    intro Q u hu v hv
    rw [φB Q u hu, φC v hv]
    refine iff_of_false (jcw _ _ _) fun hadj => ?_
    exact hv.1 (ends_of Q u hu v (hv.2 Q) hadj)
  have hadjφ : ∀ u v, J.Adj (φ u) (φ v) ↔ G.Adj u v := by
    intro u v
    rcases vclass u with hu | ⟨Q, hu⟩ | hu <;> rcases vclass v with hv | ⟨Q', hv⟩ | hv
    · rw [φA u hu, φA v hv]
      exact iff_of_false (jxx _ _) (hG.indep u hu v hv)
    · exact adjAB u hu Q' v hv
    · exact adjAC u hu v hv
    · rw [J.adj_comm, G.adj_comm]
      exact adjAB v hv Q u hu
    · rw [φB Q u hu, φB Q' v hv, jcc]
      by_cases e : Q = Q'
      · subst e
        constructor
        · rintro ⟨_, hne⟩
          exact Q.2.isClique hu hv fun e => hne (by subst e; rfl)
        · intro hadj
          exact ⟨rfl, fun e => hadj.ne (congrArg Subtype.val ((σ Q).injective e))⟩
      · refine iff_of_false (fun h => e (cp_inj h.1)) ?_
        exact hG.noEdge _ _ Q.2 Q'.2 (fun h => e (Subtype.ext h)) u hu v hv
    · exact adjBC Q u hu v hv
    · rw [J.adj_comm, G.adj_comm]
      exact adjAC v hv u hu
    · rw [J.adj_comm, G.adj_comm]
      exact adjBC Q' v hv u hu
    · rw [φC u hu, φC v hv, jww]
      exact ε.map_adj_iff
  have hφinj : Function.Injective φ := by
    intro u v e
    rcases vclass u with hu | ⟨Q, hu⟩ | hu <;> rcases vclass v with hv | ⟨Q', hv⟩ | hv
    · rw [φA u hu, φA v hv] at e
      exact congrArg Subtype.val (hinj (Sum.inl_injective e))
    · rw [φA u hu, φB Q' v hv] at e
      exact absurd e.symm (pc_ne_px _ _ _)
    · rw [φA u hu, φC v hv] at e
      exact absurd e Sum.inl_ne_inr
    · rw [φB Q u hu, φA v hv] at e
      exact absurd e (pc_ne_px _ _ _)
    · rw [φB Q u hu, φB Q' v hv] at e
      obtain ⟨e1, e2⟩ := pc_inj _ _ _ _ e
      have := cp_inj e1
      subst this
      exact congrArg Subtype.val ((σ Q).injective e2)
    · rw [φB Q u hu, φC v hv] at e
      exact absurd (Sum.inr_injective e) Sum.inl_ne_inr
    · rw [φC u hu, φA v hv] at e
      exact absurd e Sum.inr_ne_inl
    · rw [φC u hu, φB Q' v hv] at e
      exact absurd (Sum.inr_injective e) Sum.inr_ne_inl
    · rw [φC u hu, φC v hv] at e
      exact congrArg Subtype.val (ε.injective (Sum.inr_injective (Sum.inr_injective e)))
  exact ⟨⟨⟨φ, hφinj⟩, fun {u v} => hadjφ u v⟩, fun y => φA y.val y.2⟩

end CFree.Transfer
