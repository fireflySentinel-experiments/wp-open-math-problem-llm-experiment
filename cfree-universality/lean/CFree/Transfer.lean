module

public import CFree.Transfer.Host

@[expose] public section

namespace CFree.Transfer

open CherlinShelah

lemma unrealized_iff_good {L : List ℕ} (hL : ∀ r ∈ L, 2 ≤ r) {F : List FinStructure}
    (hF : ∀ A ∈ F, (A.toRel L).joinGraph.Connected ∧ (A.toRel L).HasFact) {V : Type*}
    (G : SimpleGraph V) :
    (∀ D ∈ diagrams (L, F), ¬ ∃ φ, Realizes D G φ) ↔ Good L F G := by
  classical
  have hm := two_le_size L
  have all : (∀ D ∈ diagrams (L, F), ¬ ∃ φ, Realizes D G φ) ↔
      (¬ ∃ φ, Realizes (meet (size L)) G φ) ∧ (¬ ∃ φ, Realizes (joined (size L)) G φ) ∧
      (¬ ∃ φ, Realizes (fork (size L)) G φ) ∧ (¬ ∃ φ, Realizes (crowd (size L)) G φ) ∧
      (¬ ∃ φ, Realizes (adjTails (size L)) G φ) ∧
      (¬ ∃ φ, Realizes (pathTails (size L)) G φ) ∧
      ∀ A ∈ F, ¬ ∃ φ, Realizes (pattern L A) G φ := by
    simp only [diagrams, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, and_assoc]
  have pat : (∀ Q Q', G.IsNClique (size L) Q → G.IsNClique (size L) Q' → Q ≠ Q' →
        ∀ x ∈ Q, ∀ y ∈ Q', ¬ G.Adj x y) →
      (∀ Q, G.IsNClique (size L) Q → ∀ x ∈ Q, ∀ y y', y ∉ Q → y' ∉ Q → G.Adj x y →
        G.Adj x y' → y = y') →
      (∀ Q, G.IsNClique (size L) Q → ∀ T ⊆ Q, (∀ x ∈ T, ∃ y ∉ Q, G.Adj x y) →
        T.card ≤ outBound L) →
      ∀ A ∈ F, ((∃ φ, Realizes (pattern L A) G φ) ↔ (A.toRel L).InjHom (phi L G)) := by
    intro hno hu hf A hA
    have hblock : ∀ i < (facts L A).length,
        A.1 + i * size L + size L ≤ A.1 + (facts L A).length * size L := by
      intro i hi
      have := Nat.mul_le_mul_right (size L) (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at this
      omega
    have hshape : ∀ i < (facts L A).length, ∃ (j : Fin L.length)
        (z : Fin (L.get j) → Fin A.1), z ∈ (A.toRel L).rel j ∧
          (facts L A).getD i (0, []) = (j.val, List.ofFn fun k => (z k).val) := by
      intro i hi
      have h : (facts L A).getD i (0, []) ∈ facts L A := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        exact List.getElem_mem hi
      exact mem_facts.mp h
    have hindex : ∀ (j : Fin L.length) (z : Fin (L.get j) → Fin A.1), z ∈ (A.toRel L).rel j →
        ∃ i < (facts L A).length,
          (facts L A).getD i (0, []) = (j.val, List.ofFn fun k => (z k).val) := by
      intro j z hz
      have h : (j.val, List.ofFn fun k => (z k).val) ∈ facts L A :=
        mem_facts.mpr ⟨j, z, hz, rfl⟩
      obtain ⟨i, hi, hie⟩ := List.getElem_of_mem h
      exact ⟨i, hi, by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hie]; rfl⟩
    have hspoke : ∀ i (j : Fin L.length) (z : Fin (L.get j) → Fin A.1),
        (facts L A).getD i (0, []) = (j.val, List.ofFn fun k => (z k).val) →
        ∀ (k : Fin (L.get j)) t, t < wt L j k →
          (A.1 + i * size L + pre L j k + t, (z k).val) ∈
            spokes L (A.1 + i * size L) ((facts L A).getD i (0, [])) := by
      intro i j z heq k t ht
      rw [heq]
      refine mem_spokes.mpr ⟨k, by simp, t, ht, ?_⟩
      change _ = (_, listGetDNat (List.ofFn fun k => (z k).val) k.val)
      rw [listGetDNat_ofFn]
    have hoff : ∀ (j : Fin L.length) (k : Fin (L.get j)) t, t < wt L j k →
        pre L j k + t < size L := fun j k t ht =>
      lt_of_lt_of_le (pre_add_lt j.2 (hL _ (List.get_mem L j)) k.2 ht) (Nat.le_add_right _ 2)
    constructor
    · rintro ⟨φ, hE, hN⟩
      have hcl : ∀ i < (facts L A).length,
          ∀ e ∈ cliqueEdges (A.1 + i * size L) (size L), G.Adj (φ e.1) (φ e.2) :=
        fun i hi e he => hE e (mem_patternEdges.mpr ⟨i, hi, Or.inl he⟩)
      have hout : ∀ i < (facts L A).length, ∀ u < A.1,
          φ u ∉ (Finset.range (size L)).image fun a => φ (A.1 + i * size L + a) := by
        intro i hi u hu h
        obtain ⟨a, ha, ha'⟩ := Finset.mem_image.mp h
        rw [Finset.mem_range] at ha
        refine hN (A.1 + i * size L + a, 0 + u) (mem_patternNeqs.mpr (Or.inr ⟨i, hi,
          mem_crossPairs.mpr ⟨a, ha, u, hu, rfl⟩⟩)) ?_
        rw [Nat.zero_add]
        exact ha'
      have hsp : ∀ i < (facts L A).length, ∀ (j : Fin L.length)
          (z : Fin (L.get j) → Fin A.1),
          (facts L A).getD i (0, []) = (j.val, List.ofFn fun k => (z k).val) →
          ∀ (k : Fin (L.get j)) t, t < wt L j k →
            G.Adj (φ (A.1 + i * size L + (pre L j k + t))) (φ (z k).val) := by
        intro i hi j z heq k t ht
        rw [← Nat.add_assoc]
        exact hE _ (mem_patternEdges.mpr ⟨i, hi, Or.inr (hspoke i j z heq k t ht)⟩)
      have hends : ∀ u < A.1, φ u ∈ ends G (size L) := by
        intro u hu
        obtain ⟨j, z, hz, ⟨k, hk⟩⟩ := exists_fact_of_connected hL (hF A hA).1 (hF A hA).2
          ⟨u, hu⟩
        obtain ⟨i, hi, heq⟩ := hindex j z hz
        have hpos : 0 < wt L j k := wt_pos j.2 (hL _ (List.get_mem L j)) k.2
        have hadj := hsp i hi j z heq k 0 hpos
        rw [hk] at hadj
        exact ⟨_, clique_of_block (hcl i hi), hout i hi u hu, _,
          Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (hoff j k 0 hpos), rfl⟩, hadj.symm⟩
      refine ⟨fun u => ⟨φ u.val, hends u.val u.2⟩, fun a b h => ?_, fun j z hz => ?_⟩
      · have h' : φ a.val = φ b.val := congrArg Subtype.val h
        rcases lt_trichotomy a.val b.val with hlt | heq | hlt
        · exact absurd h' (hN (a.val, b.val)
            (mem_patternNeqs.mpr (Or.inl (mem_pairsBelow.mpr ⟨hlt, b.2⟩))))
        · exact Fin.ext heq
        · exact absurd h'.symm (hN (b.val, a.val)
            (mem_patternNeqs.mpr (Or.inl (mem_pairsBelow.mpr ⟨hlt, a.2⟩))))
      · obtain ⟨i, hi, heq⟩ := hindex j z hz
        have hinj : Function.Injective fun k => φ (z k).val := by
          intro a b h
          rcases lt_trichotomy (z a).val (z b).val with hlt | he | hlt
          · exact absurd h (hN ((z a).val, (z b).val)
              (mem_patternNeqs.mpr (Or.inl (mem_pairsBelow.mpr ⟨hlt, (z b).2⟩))))
          · exact hz.1 (Fin.ext he)
          · exact absurd h.symm (hN ((z b).val, (z a).val)
              (mem_patternNeqs.mpr (Or.inl (mem_pairsBelow.mpr ⟨hlt, (z a).2⟩))))
        have hQ := clique_of_block (hcl i hi)
        refine ⟨fun a b h => hinj (congrArg Subtype.val h), _, hQ, ?_⟩
        refine reads_of_le j.2 (hL _ (List.get_mem L j)) hu hf hQ rfl _ hinj
          (fun k => hout i hi _ (z k).2) fun k => ?_
        change wt L j k ≤ (mult G ((Finset.range (size L)).image
          fun a => φ (A.1 + i * size L + a)) (φ (z k).val)).card
        have hcard : ((Finset.range (wt L j k)).image
            fun t => φ (A.1 + i * size L + (pre L j k + t))).card = wt L j k := by
          rw [Finset.card_image_of_injOn, Finset.card_range]
          intro a ha b hb h
          rw [Finset.coe_range] at ha hb
          have := injOn_of_block (hcl i hi) (hoff j k a ha) (hoff j k b hb) h
          omega
        refine hcard.symm.le.trans (Finset.card_le_card fun x hx => ?_)
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_range] at ht
        exact mem_mult.mpr ⟨Finset.mem_image.mpr
          ⟨_, Finset.mem_range.mpr (hoff j k t ht), rfl⟩, (hsp i hi j z heq k t ht).symm⟩
    · rintro ⟨g, hg, hhom⟩
      have hreal : ∀ i < (facts L A).length, ∃ f : ℕ → V, ∃ Q : Finset V,
          G.IsNClique (size L) Q ∧ Set.InjOn f (Set.Iio (size L)) ∧ (∀ a < size L, f a ∈ Q) ∧
          ∀ p ∈ spokes L (A.1 + i * size L) ((facts L A).getD i (0, [])),
            ∃ a < size L, p.1 = A.1 + i * size L + a ∧
              ∃ h : p.2 < A.1, G.Adj (f a) (g ⟨p.2, h⟩).val := by
        intro i hi
        obtain ⟨j, z, hz, heq⟩ := hshape i hi
        obtain ⟨_, Q, hQ, _, hmul, _⟩ := hhom j z hz
        have hr : 2 ≤ L.get j := hL _ (List.get_mem L j)
        have hcard : ∀ k : Fin (L.get j),
            Nat.card (Fin (wt L j k)) = Nat.card (mult G Q (g (z k)).val) := by
          intro k
          rw [Nat.card_fin, Nat.card_eq_finsetCard]
          exact (hmul k).symm
        let τ : ∀ k : Fin (L.get j), Fin (wt L j k) ≃ mult G Q (g (z k)).val := fun k =>
          Classical.choice (Finite.card_eq.mp (hcard k))
        let α := Σ k : Fin (L.get j), Fin (wt L j k)
        let ιa : α → Fin (size L) := fun s => ⟨pre L j s.1 + s.2, hoff j s.1 s.2 s.2.2⟩
        let ιq : α → Q := fun s => ⟨(τ s.1 s.2).val, (mem_mult.mp (τ s.1 s.2).2).1⟩
        have hιa : Function.Injective ιa := by
          rintro ⟨k, t⟩ ⟨k', t'⟩ h
          have h' : pre L j k + t.val = pre L j k' + t'.val := congrArg Fin.val h
          obtain ⟨h1, h2⟩ := pre_offset_inj t.2 t'.2 h'
          have hk : k = k' := Fin.ext h1
          subst hk
          have ht : t = t' := Fin.ext h2
          subst ht
          rfl
        have hιq : Function.Injective ιq := by
          rintro ⟨k, t⟩ ⟨k', t'⟩ h
          have h' : (τ k t).val = (τ k' t').val := congrArg Subtype.val h
          have hk : k = k' := by
            by_contra hne
            have h1 := (mem_mult.mp (τ k t).2)
            have h2 := (mem_mult.mp (τ k' t').2)
            rw [← h'] at h2
            have hnm : ∀ k, (g (z k)).val ∉ Q := fun k =>
              notMem_of_mem_ends hno (g (z k)).2 hQ
            have := hu Q hQ _ h1.1 _ _ (hnm k) (hnm k') h1.2.symm h2.2.symm
            exact hne (hz.1 (hg (Subtype.ext this)))
          subst hk
          have ht : t = t' := (τ k).injective (Subtype.ext h')
          subst ht
          rfl
        obtain ⟨e, he⟩ := exists_equiv_comp hιa hιq (by
          rw [Nat.card_fin, Nat.card_eq_finsetCard, hQ.card_eq])
        let f : ℕ → V := fun a =>
          if h : a < size L then (e ⟨a, h⟩).val else (g (z ⟨0, by omega⟩)).val
        have hfe : ∀ a (h : a < size L), f a = (e ⟨a, h⟩).val := fun a h => dite_eq_left h
        refine ⟨f, Q, hQ, fun a ha b hb h => ?_, fun a ha => ?_, fun p hp => ?_⟩
        · rw [hfe a ha, hfe b hb] at h
          exact congrArg Fin.val (e.injective (Subtype.ext h))
        · rw [hfe a ha]
          exact (e _).2
        · rw [heq] at hp
          obtain ⟨k, hk, t, ht, rfl⟩ := mem_spokes.mp hp
          have hk' : k < L.get j := by simpa using hk
          have hlt := hoff j ⟨k, hk'⟩ t ht
          have harg : listGetDNat (List.ofFn fun k => (z k).val) k = (z ⟨k, hk'⟩).val :=
            listGetDNat_ofFn (fun k => (z k).val) ⟨k, hk'⟩
          refine ⟨pre L j k + t, hlt, Nat.add_assoc _ _ _, ?_⟩
          change ∃ h : listGetDNat (List.ofFn fun k => (z k).val) k < A.1,
            G.Adj (f (pre L j k + t)) (g ⟨_, h⟩).val
          have hlt2 : listGetDNat (List.ofFn fun k => (z k).val) k < A.1 := by
            rw [harg]
            exact (z _).2
          refine ⟨hlt2, ?_⟩
          have hg2 : (⟨_, hlt2⟩ : Fin A.1) = z ⟨k, hk'⟩ := Fin.ext harg
          rw [hg2, hfe _ hlt]
          have h1 : e ⟨pre L j k + t, hlt⟩ = ιq ⟨⟨k, hk'⟩, ⟨t, ht⟩⟩ := he ⟨⟨k, hk'⟩, ⟨t, ht⟩⟩
          rw [h1]
          exact (mem_mult.mp (τ ⟨k, hk'⟩ ⟨t, ht⟩).2).2.symm
      have hn : 0 < A.1 := by
        obtain ⟨v⟩ := (hF A hA).1.nonempty
        exact lt_of_le_of_lt (Nat.zero_le _) v.2
      let x0 : V := (g ⟨0, hn⟩).val
      have hreal' : ∀ i, ∃ f : ℕ → V, i < (facts L A).length → ∃ Q : Finset V,
          G.IsNClique (size L) Q ∧ Set.InjOn f (Set.Iio (size L)) ∧ (∀ a < size L, f a ∈ Q) ∧
          ∀ p ∈ spokes L (A.1 + i * size L) ((facts L A).getD i (0, [])),
            ∃ a < size L, p.1 = A.1 + i * size L + a ∧
              ∃ h : p.2 < A.1, G.Adj (f a) (g ⟨p.2, h⟩).val := by
        intro i
        by_cases hi : i < (facts L A).length
        · obtain ⟨f, hf⟩ := hreal i hi
          exact ⟨f, fun _ => hf⟩
        · exact ⟨fun _ => x0, fun h => absurd h hi⟩
      choose f hfs using hreal'
      let φ : ℕ → V := fun u =>
        if h : u < A.1 then (g ⟨u, h⟩).val
        else f ((u - A.1) / size L) ((u - A.1) % size L)
      have φlow : ∀ u (h : u < A.1), φ u = (g ⟨u, h⟩).val := fun u h => dite_eq_left h
      have φhigh : ∀ i a, a < size L → φ (A.1 + i * size L + a) = f i a := by
        intro i a ha
        have h1 : ¬ A.1 + i * size L + a < A.1 := by omega
        have h2 : A.1 + i * size L + a - A.1 = size L * i + a := by
          rw [Nat.mul_comm (size L)]
          omega
        have h3 : (size L * i + a) / size L = i := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha, Nat.add_zero]
        have h4 : (size L * i + a) % size L = a := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
        simp only [φ, dite_eq_right h1, h2, h3, h4]
      refine ⟨φ, fun p hp => ?_, fun p hp => ?_⟩
      · obtain ⟨i, hi, hp | hp⟩ := mem_patternEdges.mp hp
        · obtain ⟨Q, hQ, hinj, hmem, _⟩ := hfs i hi
          exact block_edges hQ hinj hmem (fun a ha => φhigh i a ha) p hp
        · obtain ⟨_, _, _, _, hsp⟩ := hfs i hi
          obtain ⟨a, ha, h1, h2, hadj⟩ := hsp p hp
          rw [h1, φhigh i a ha, φlow _ h2]
          exact hadj
      · rcases mem_patternNeqs.mp hp with hp | ⟨i, hi, hp⟩
        · obtain ⟨h1, h2⟩ := mem_pairsBelow.mp hp
          rw [φlow _ (lt_trans h1 h2), φlow _ h2]
          intro h
          have := congrArg Fin.val (hg (Subtype.ext h))
          exact h1.ne this
        · obtain ⟨a, ha, u, huA, rfl⟩ := mem_crossPairs.mp hp
          obtain ⟨Q, hQ, _, hmem, _⟩ := hfs i hi
          change φ (A.1 + i * size L + a) ≠ φ (0 + u)
          rw [Nat.zero_add, φhigh i a ha, φlow u huA]
          exact fun h => notMem_of_mem_ends hno (g ⟨u, huA⟩).2 hQ (h ▸ hmem a ha)
  rw [all]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hd := disjoint_of_not_meet h1
    have hne := noEdge_of_not_joined h2 hd
    have hu := uniqueOut_of_not_fork h3
    have hf := fewOut_of_not_crowd h4
    exact ⟨hd, hne, hu, hf, indep_of_not_adjTails h5, uniqueEnd_of_not_pathTails h6,
      fun A hA h => h7 A hA ((pat hne hu hf A hA).mpr h)⟩
  · intro h
    exact ⟨not_meet_of_disjoint h.disjoint, not_joined_of_noEdge h.noEdge,
      not_fork_of_uniqueOut h.uniqueOut, not_crowd_of_fewOut h.fewOut,
      not_adjTails_of_indep h.indep, not_pathTails_of_uniqueEnd h.uniqueEnd,
      fun A hA hr => h.inClass A hA ((pat h.noEdge h.uniqueOut h.fewOut A hA).mp hr)⟩

lemma avoids_family_iff {L : List ℕ} (hL : ∀ r ∈ L, 2 ≤ r) {F : List FinStructure}
    (hF : ∀ A ∈ F, (A.toRel L).joinGraph.Connected ∧ (A.toRel L).HasFact) {V : Type*}
    (G : SimpleGraph V) : Avoids (family (L, F)) G ↔ Good L F G :=
  (avoids_family_iff_unrealized (sound_diagrams hL hF) G).trans (unrealized_iff_good hL hF G)

lemma violates_iff_not_good {L : List ℕ} (hL : ∀ r ∈ L, 2 ≤ r) {F : List FinStructure}
    (hF : ∀ A ∈ F, (A.toRel L).joinGraph.Connected ∧ (A.toRel L).HasFact) (k : ℕ)
    (E : List (ℕ × ℕ)) :
    violates (L, F) k E = true ↔ ¬ Good L F (CherlinShelah.FinGraph.graph (k, E)) := by
  rw [violates_iff fun D hD =>
    ⟨(sound_diagrams hL hF D hD).1.valid, (sound_diagrams hL hF D hD).1.pos⟩,
    ← unrealized_iff_good hL hF]
  simp only [not_forall, not_not, exists_prop]

lemma mem_family_iff {L : List ℕ} (hL : ∀ r ∈ L, 2 ≤ r) {F : List FinStructure}
    (hF : ∀ A ∈ F, (A.toRel L).joinGraph.Connected ∧ (A.toRel L).HasFact)
    (B : CherlinShelah.FinGraph) :
    B ∈ family (L, F) ↔ B.1 ≤ bound (L, F) ∧ B.2 ∈ subsets (pairsBelow B.1) ∧
      B.Connected ∧ ¬ Good L F B.graph := by
  rw [mem_family]
  constructor
  · rintro ⟨k, E, hk, hE, hc, hv, rfl⟩
    exact ⟨hk, hE, (isConnected_iff k E).mp hc, (violates_iff_not_good hL hF k E).mp hv⟩
  · rintro ⟨hk, hE, hc, hv⟩
    exact ⟨B.1, B.2, hk, hE, (isConnected_iff _ _).mpr hc,
      (violates_iff_not_good hL hF _ _).mpr hv, rfl⟩

lemma exists_edges_of_graph {k : ℕ} (G : SimpleGraph (Fin k)) :
    ∃ E ∈ subsets (pairsBelow k), CherlinShelah.FinGraph.graph (k, E) = G := by
  classical
  let p : ℕ × ℕ → Bool := fun e =>
    if h : e.1 < k ∧ e.2 < k then decide (G.Adj ⟨e.1, h.1⟩ ⟨e.2, h.2⟩) else false
  refine ⟨_, filter_mem_subsets p (pairsBelow k), ?_⟩
  have hmem : ∀ a b : Fin k,
      (a.val, b.val) ∈ (pairsBelow k).filter p ↔ a.val < b.val ∧ G.Adj a b := by
    intro a b
    simp only [p, List.mem_filter, mem_pairsBelow, a.2, b.2, and_self, dite_true,
      decide_eq_true_eq, Fin.eta, and_true]
  ext ⟨a, ha⟩ ⟨b, hb⟩
  rw [graph_adj, hmem ⟨a, ha⟩ ⟨b, hb⟩, hmem ⟨b, hb⟩ ⟨a, ha⟩]
  constructor
  · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
    · exact h
    · exact h.symm
  · intro h
    have hne : a ≠ b := fun hab => h.ne (by subst hab; rfl)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨hne, Or.inl ⟨hlt, h⟩⟩
    · exact ⟨hne, Or.inr ⟨hlt, h.symm⟩⟩

end CFree.Transfer

namespace CherlinShelah

open CFree.Transfer

theorem transfer :
    ∃ Bof : List ℕ × List FinStructure → List FinGraph, Computable Bof ∧
      ∀ (L : List ℕ) (F : List FinStructure), L ≠ [] → (∀ r ∈ L, 2 ≤ r) →
        (∀ A ∈ F, (A.toRel L).joinGraph.Connected ∧ (A.toRel L).HasFact) →
        (∀ B ∈ Bof (L, F), B.Connected ∧ B.HasEdge) ∧
        [HasUniversalStructure L F, HasStrongUniversal (Bof (L, F)),
          HasWeakUniversal (Bof (L, F))].TFAE := by
  refine ⟨family, computable_family, fun L F _ hL hF => ⟨fun B hB => ?_, ?_⟩⟩
  · exact family_connected (sound_diagrams hL hF) B hB
  · tfae_have 1 → 2 := by
      rintro ⟨U, Z, hU, hZ, huniv⟩
      obtain ⟨V, hV, J, hJ, _, _, hext⟩ := host hL Z hZ
      refine ⟨V, J, hV, (avoids_family_iff hL hF J).mpr hJ, fun V' _ G hG => ?_⟩
      have good := (avoids_family_iff hL hF G).mp hG
      obtain ⟨h, hinj, hhom⟩ := huniv _ (phi L G) good.inClass
      obtain ⟨φ, _⟩ := hext V' G good h hinj hhom
      exact ⟨φ⟩
    tfae_have 2 → 3 := by
      rintro ⟨U, H, hU, hH, huniv⟩
      refine ⟨U, H, hU, hH, fun V _ G hG => ?_⟩
      obtain ⟨e⟩ := huniv V G hG
      exact ⟨e.toCopy⟩
    tfae_have 3 → 1 := by
      rintro ⟨U, H, hU, hH, huniv⟩
      have goodH := (avoids_family_iff hL hF H).mp hH
      refine ⟨ends H (size L), phi L H, inferInstance, goodH.inClass, fun V _ Y hY => ?_⟩
      obtain ⟨W, hW, J, hJ, E, hE, _⟩ := host hL Y hY
      obtain ⟨f⟩ := huniv W J ((avoids_family_iff hL hF J).mpr hJ)
      obtain ⟨g, _, hg, hghom⟩ := hJ.injHom_of_copy hL goodH f
      exact injHom_trans (B := phi L J) ⟨E, E.injective, fun j z hz => (hE j z).mpr hz⟩
        ⟨g, hg, hghom⟩
    tfae_finish

end CherlinShelah
