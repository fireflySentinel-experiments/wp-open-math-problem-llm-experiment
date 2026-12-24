module

public import CFree.Transfer.Local

@[expose] public section

namespace CFree.Transfer

open CherlinShelah

lemma mem_pairsBelow {n : ℕ} {p : ℕ × ℕ} : p ∈ pairsBelow n ↔ p.1 < p.2 ∧ p.2 < n := by
  rcases p with ⟨x, y⟩
  simp only [pairsBelow, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩
    exact ⟨hb, ha⟩
  · rintro ⟨h1, h2⟩
    exact ⟨y, h2, x, h1, rfl, rfl⟩

lemma mem_cliqueEdges {s m : ℕ} {p : ℕ × ℕ} :
    p ∈ cliqueEdges s m ↔ ∃ a b, a < b ∧ b < m ∧ p = (s + a, s + b) := by
  simp only [cliqueEdges, List.mem_map, mem_pairsBelow]
  constructor
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    exact ⟨q.1, q.2, h1, h2, rfl⟩
  · rintro ⟨a, b, h1, h2, rfl⟩
    exact ⟨(a, b), ⟨h1, h2⟩, rfl⟩

lemma mem_crossPairs {s m t n : ℕ} {p : ℕ × ℕ} :
    p ∈ crossPairs s m t n ↔ ∃ a < m, ∃ b < n, p = (s + a, t + b) := by
  simp only [crossPairs, List.mem_flatMap, List.mem_map, List.mem_range, eq_comm]

lemma mem_spokes {L : List ℕ} {s : ℕ} {f : ℕ × List ℕ} {p : ℕ × ℕ} :
    p ∈ spokes L s f ↔ ∃ k < L.getD f.1 0, ∃ t < wt L f.1 k,
      p = (s + pre L f.1 k + t, listGetDNat f.2 k) := by
  simp only [spokes, List.mem_flatMap, List.mem_map, List.mem_range, eq_comm]

lemma mem_patternEdges {L : List ℕ} {n : ℕ} {fs : List (ℕ × List ℕ)} {p : ℕ × ℕ} :
    p ∈ patternEdges L n fs ↔ ∃ i < fs.length,
      p ∈ cliqueEdges (n + i * size L) (size L) ∨
        p ∈ spokes L (n + i * size L) (fs.getD i (0, [])) := by
  simp only [patternEdges, List.mem_flatMap, List.mem_range, List.mem_append]

lemma mem_patternNeqs {L : List ℕ} {n : ℕ} {fs : List (ℕ × List ℕ)} {p : ℕ × ℕ} :
    p ∈ patternNeqs L n fs ↔ p ∈ pairsBelow n ∨
      ∃ i < fs.length, p ∈ crossPairs (n + i * size L) (size L) 0 n := by
  simp only [patternNeqs, List.mem_flatMap, List.mem_range, List.mem_append]

lemma isFact_iff {L : List ℕ} {n : ℕ} {f : ℕ × List ℕ} :
    isFact L n f = true ↔ f.1 < L.length ∧ f.2.length = L.getD f.1 0 ∧ f.2.Nodup ∧
      ∀ x ∈ f.2, x < n := by
  have hg : ∀ i (h : i < f.2.length), listGetDNat f.2 i = f.2[i] := fun i h => by
    simp [listGetDNat, h]
  have hnd : (∀ i < f.2.length, f.2.idxOf (listGetDNat f.2 i) = i) ↔ f.2.Nodup := by
    constructor
    · intro h
      refine List.nodup_iff_injective_get.mpr fun a b hab => Fin.ext ?_
      have ha := h a.1 a.2
      have hb := h b.1 b.2
      rw [hg _ a.2] at ha
      rw [hg _ b.2] at hb
      rw [← ha, ← hb]
      exact congrArg (fun x => f.2.idxOf x) hab
    · intro h i hi
      rw [hg i hi]
      exact h.idxOf_getElem i hi
  simp only [isFact, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, listAll_eq_true,
    List.mem_range, hnd, and_assoc]

lemma mem_facts {L : List ℕ} {A : FinStructure} {f : ℕ × List ℕ} :
    f ∈ facts L A ↔ ∃ (j : Fin L.length) (z : Fin (L.get j) → Fin A.1),
      z ∈ (A.toRel L).rel j ∧ f = (j.val, List.ofFn fun k => (z k).val) := by
  have h : f ∈ facts L A ↔ f ∈ A.2 ∧ isFact L A.1 f = true := by
    simp only [facts, List.mem_dedup, List.mem_flatMap]
    constructor
    · rintro ⟨g, hg, h⟩
      cases hv : isFact L A.1 g
      · simp [hv] at h
      · simp only [hv, Bool.cond_true, List.mem_singleton] at h
        subst h
        exact ⟨hg, hv⟩
    · rintro ⟨hf, hv⟩
      exact ⟨f, hf, by simp [hv]⟩
  rw [h, isFact_iff]
  constructor
  · rintro ⟨hf, hj, hlen, hnd, hlt⟩
    have hlen' : f.2.length = L.get ⟨f.1, hj⟩ := by simpa [hj] using hlen
    let z : Fin (L.get ⟨f.1, hj⟩) → Fin A.1 := fun k =>
      ⟨f.2[k.val]'(by omega), hlt _ (List.getElem_mem _)⟩
    have hof : (List.ofFn fun k => (z k).val) = f.2 := by
      refine List.ext_getElem (by simp [hlen']) fun i _ _ => ?_
      simp [z]
    refine ⟨⟨f.1, hj⟩, z, ⟨?_, ?_⟩, ?_⟩
    · intro a b hab
      have := congrArg Fin.val hab
      exact Fin.ext ((hnd.getElem_inj_iff).mp this)
    · change (f.1, List.ofFn fun k => (z k).val) ∈ A.2
      rw [hof]
      exact hf
    · change f = (f.1, List.ofFn fun k => (z k).val)
      rw [hof]
  · rintro ⟨j, z, ⟨hinj, hmem⟩, rfl⟩
    refine ⟨hmem, j.2, by simp, ?_, ?_⟩
    · exact List.nodup_ofFn.mpr fun a b h => hinj (Fin.ext h)
    · intro x hx
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
      exact (z k).2

lemma listGetDNat_ofFn {r : ℕ} (g : Fin r → ℕ) (k : Fin r) :
    listGetDNat (List.ofFn g) k.val = g k := by
  simp [listGetDNat]

lemma reach_clique {D : RawDiagram} {s m a : ℕ} (h : cliqueEdges s m ⊆ D.2.1) (ha : a < m) :
    Relation.ReflTransGen (Link D) (s + a) s := by
  rcases Nat.eq_zero_or_pos a with rfl | hpos
  · exact Relation.ReflTransGen.refl
  · refine Relation.ReflTransGen.single (Or.inr (h (mem_cliqueEdges.mpr ?_)))
    exact ⟨0, a, hpos, ha, by simp⟩

lemma reach_symm {D : RawDiagram} {a b : ℕ} (h : Relation.ReflTransGen (Link D) a b) :
    Relation.ReflTransGen (Link D) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.head (Or.symm hbc)

structure Sound (D : RawDiagram) : Prop where
  valid : PosDiagram.RawValid D
  pos : 0 < D.1
  reach : ∀ u < D.1, Relation.ReflTransGen (Link D) u 0
  edge : D.2.1 ≠ []

lemma cliqueEdges_ne_nil (s : ℕ) {m : ℕ} (hm : 2 ≤ m) : cliqueEdges s m ≠ [] :=
  List.ne_nil_of_mem (mem_cliqueEdges.mpr ⟨0, 1, by omega, hm, rfl⟩)

lemma valid_cliqueEdges {s m n : ℕ} (h : s + m ≤ n) :
    ∀ e ∈ cliqueEdges s m, e.1 < n ∧ e.2 < n := by
  intro e he
  obtain ⟨a, b, hab, hb, rfl⟩ := mem_cliqueEdges.mp he
  exact ⟨by omega, by omega⟩

lemma valid_crossPairs {s m t n N : ℕ} (hs : s + m ≤ N) (ht : t + n ≤ N) :
    ∀ e ∈ crossPairs s m t n, e.1 < N ∧ e.2 < N := by
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_crossPairs.mp he
  exact ⟨by omega, by omega⟩

lemma sound_meet {m : ℕ} (hm : 2 ≤ m) : Sound (meet m) := by
  have h1 : cliqueEdges 0 m ⊆ (meet m).2.1 := List.subset_append_left _ _
  have h2 : cliqueEdges (m - 1) m ⊆ (meet m).2.1 := List.subset_append_right _ _
  have hn : (meet m).1 = 2 * m - 1 := rfl
  refine ⟨⟨?_, ?_⟩, by omega, fun u hu => ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact valid_cliqueEdges (by omega) e he
    · exact valid_cliqueEdges (by omega) e he
  · exact valid_crossPairs (by omega) (by omega)
  · rcases lt_or_ge u m with h | h
    · have := reach_clique h1 h
      rwa [Nat.zero_add] at this
    · have h3 := reach_clique h2 (a := u - (m - 1)) (by omega)
      have h4 := reach_clique h1 (a := m - 1) (by omega)
      rw [show m - 1 + (u - (m - 1)) = u by omega] at h3
      rw [Nat.zero_add] at h4
      exact h3.trans h4
  · exact List.append_ne_nil_of_left_ne_nil (cliqueEdges_ne_nil 0 hm) _

lemma sound_joined {m : ℕ} (hm : 2 ≤ m) : Sound (joined m) := by
  have h1 : cliqueEdges 0 m ⊆ (joined m).2.1 := by
    intro e he
    simp [joined, he]
  have h2 : cliqueEdges m m ⊆ (joined m).2.1 := by
    intro e he
    simp [joined, he]
  have h3 : Link (joined m) m 0 := Or.inr (by simp [joined])
  have hn : (joined m).1 = 2 * m := rfl
  refine ⟨⟨?_, ?_⟩, by omega, fun u hu => ?_, ?_⟩
  · intro e he
    simp only [joined, List.mem_append, List.mem_singleton] at he
    rcases he with (he | he) | rfl
    · exact valid_cliqueEdges (by omega) e he
    · exact valid_cliqueEdges (by omega) e he
    · exact ⟨by omega, by omega⟩
  · exact valid_crossPairs (by omega) (by omega)
  · rcases lt_or_ge u m with h | h
    · have := reach_clique h1 h
      rwa [Nat.zero_add] at this
    · have h4 := reach_clique h2 (a := u - m) (by omega)
      rw [show m + (u - m) = u by omega] at h4
      exact h4.tail h3
  · exact List.ne_nil_of_mem (h1 (mem_cliqueEdges.mpr ⟨0, 1, by omega, hm, rfl⟩))

lemma sound_fork {m : ℕ} (hm : 2 ≤ m) : Sound (fork m) := by
  have h1 : cliqueEdges 0 m ⊆ (fork m).2.1 := List.subset_append_left _ _
  have hn : (fork m).1 = m + 2 := rfl
  refine ⟨⟨?_, ?_⟩, by omega, fun u hu => ?_, ?_⟩
  · intro e he
    simp only [fork, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | rfl | rfl
    · exact valid_cliqueEdges (by omega) e he
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨by omega, by omega⟩
    · exact valid_crossPairs (by omega) (by omega) e he
  · rcases lt_or_ge u m with h | h
    · have := reach_clique h1 h
      rwa [Nat.zero_add] at this
    · have h2 : u = m ∨ u = m + 1 := by omega
      refine Relation.ReflTransGen.single (Or.inr ?_)
      rcases h2 with rfl | rfl <;> simp [fork]
  · exact List.append_ne_nil_of_left_ne_nil (cliqueEdges_ne_nil 0 hm) _

lemma sound_crowd {m : ℕ} (hm : 2 ≤ m) : Sound (crowd m) := by
  have h1 : cliqueEdges 0 m ⊆ (crowd m).2.1 := List.subset_append_left _ _
  have hn : (crowd m).1 = m + (m - 1) := rfl
  refine ⟨⟨?_, ?_⟩, by omega, fun u hu => ?_, ?_⟩
  · intro e he
    simp only [crowd, List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with he | ⟨i, hi, rfl⟩
    · exact valid_cliqueEdges (by omega) e he
    · exact ⟨by omega, by omega⟩
  · exact valid_crossPairs (by omega) (by omega)
  · rcases lt_or_ge u m with h | h
    · have := reach_clique h1 h
      rwa [Nat.zero_add] at this
    · have h2 : Link (crowd m) u (u - m) := by
        refine Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨u - m, ?_, ?_⟩))
        · exact List.mem_range.mpr (by omega)
        · rw [show m + (u - m) = u by omega]
      have h3 := reach_clique h1 (a := u - m) (by omega)
      rw [Nat.zero_add] at h3
      exact h3.head h2
  · exact List.append_ne_nil_of_left_ne_nil (cliqueEdges_ne_nil 0 hm) _

lemma sound_adjTails {m : ℕ} (hm : 2 ≤ m) : Sound (adjTails m) := by
  have h1 : cliqueEdges 0 m ⊆ (adjTails m).2.1 := by
    intro e he
    simp [adjTails, he]
  have h2 : cliqueEdges m m ⊆ (adjTails m).2.1 := by
    intro e he
    simp [adjTails, he]
  have e1 : Link (adjTails m) (2 * m) 0 := Or.inr (by simp [adjTails])
  have e2 : Link (adjTails m) m (2 * m + 1) := Or.inl (by simp [adjTails])
  have e3 : Link (adjTails m) (2 * m + 1) (2 * m) := Or.inr (by simp [adjTails])
  have r2 : Relation.ReflTransGen (Link (adjTails m)) (2 * m + 1) 0 :=
    (Relation.ReflTransGen.single e3).tail e1
  have hn : (adjTails m).1 = 2 * m + 2 := rfl
  refine ⟨⟨?_, ?_⟩, by omega, fun u hu => ?_, ?_⟩
  · intro e he
    simp only [adjTails, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (he | he) | rfl | rfl | rfl
    · exact valid_cliqueEdges (by omega) e he
    · exact valid_cliqueEdges (by omega) e he
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact valid_crossPairs (by omega) (by omega) e he
    · exact valid_crossPairs (by omega) (by omega) e he
  · rcases lt_or_ge u m with h | h
    · have := reach_clique h1 h
      rwa [Nat.zero_add] at this
    · rcases lt_or_ge u (2 * m) with h' | h'
      · have h4 := reach_clique h2 (a := u - m) (by omega)
        rw [show m + (u - m) = u by omega] at h4
        exact h4.trans (r2.head e2)
      · have h5 : u = 2 * m ∨ u = 2 * m + 1 := by omega
        rcases h5 with rfl | rfl
        · exact Relation.ReflTransGen.single e1
        · exact r2
  · exact List.ne_nil_of_mem (h1 (mem_cliqueEdges.mpr ⟨0, 1, by omega, hm, rfl⟩))

lemma sound_pathTails {m : ℕ} (hm : 2 ≤ m) : Sound (pathTails m) := by
  have h1 : cliqueEdges 0 m ⊆ (pathTails m).2.1 := by
    intro e he
    simp [pathTails, he]
  have h2 : cliqueEdges m m ⊆ (pathTails m).2.1 := by
    intro e he
    simp [pathTails, he]
  have e1 : Link (pathTails m) (2 * m) 0 := Or.inr (by simp [pathTails])
  have e2 : Link (pathTails m) m (2 * m + 1) := Or.inl (by simp [pathTails])
  have e3 : Link (pathTails m) (2 * m + 2) (2 * m) := Or.inr (by simp [pathTails])
  have e4 : Link (pathTails m) (2 * m + 1) (2 * m + 2) := Or.inl (by simp [pathTails])
  have r3 : Relation.ReflTransGen (Link (pathTails m)) (2 * m + 2) 0 :=
    (Relation.ReflTransGen.single e3).tail e1
  have r2 : Relation.ReflTransGen (Link (pathTails m)) (2 * m + 1) 0 := r3.head e4
  have hn : (pathTails m).1 = 2 * m + 3 := rfl
  refine ⟨⟨?_, ?_⟩, by omega, fun u hu => ?_, ?_⟩
  · intro e he
    simp only [pathTails, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (he | he) | rfl | rfl | rfl | rfl
    · exact valid_cliqueEdges (by omega) e he
    · exact valid_cliqueEdges (by omega) e he
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨by omega, by omega⟩
    rcases List.mem_append.mp he with he | he
    · exact valid_crossPairs (by omega) (by omega) e he
    · exact valid_crossPairs (by omega) (by omega) e he
  · rcases lt_or_ge u m with h | h
    · have := reach_clique h1 h
      rwa [Nat.zero_add] at this
    · rcases lt_or_ge u (2 * m) with h' | h'
      · have h4 := reach_clique h2 (a := u - m) (by omega)
        rw [show m + (u - m) = u by omega] at h4
        exact h4.trans (r2.head e2)
      · have h5 : u = 2 * m ∨ u = 2 * m + 1 ∨ u = 2 * m + 2 := by omega
        rcases h5 with rfl | rfl | rfl
        · exact Relation.ReflTransGen.single e1
        · exact r2
        · exact r3
  · exact List.ne_nil_of_mem (h1 (mem_cliqueEdges.mpr ⟨0, 1, by omega, hm, rfl⟩))

lemma exists_fact_of_connected {L : List ℕ} (hL : ∀ r ∈ L, 2 ≤ r) {A : FinStructure}
    (hc : (A.toRel L).joinGraph.Connected) (hfact : (A.toRel L).HasFact) (u : Fin A.1) :
    ∃ (j : Fin L.length) (z : Fin (L.get j) → Fin A.1),
      z ∈ (A.toRel L).rel j ∧ u ∈ Set.range z := by
  obtain ⟨j, z, hz⟩ := hfact
  have h2 : 2 ≤ L.get j := hL _ (List.get_mem L j)
  have hne : z ⟨0, by omega⟩ ≠ z ⟨1, by omega⟩ := by
    intro h
    exact absurd (congrArg Fin.val (hz.1 h)) (Nat.zero_ne_one)
  have : ∃ v, v ≠ u := by
    by_cases h : z ⟨0, by omega⟩ = u
    · exact ⟨_, fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨_, h⟩
  obtain ⟨v, hv⟩ := this
  obtain ⟨w⟩ := hc.preconnected u v
  cases w with
  | nil => exact absurd rfl hv
  | cons hadj _ =>
    obtain ⟨_, h | h⟩ := hadj
    · obtain ⟨j', z', hz', hu, _⟩ := h
      exact ⟨j', z', hz', hu⟩
    · obtain ⟨j', z', hz', _, hu⟩ := h
      exact ⟨j', z', hz', hu⟩

lemma sound_pattern {L : List ℕ} (hL : ∀ r ∈ L, 2 ≤ r) {A : FinStructure}
    (hc : (A.toRel L).joinGraph.Connected) (hfact : (A.toRel L).HasFact) :
    Sound (pattern L A) := by
  have hm := two_le_size L
  have hn : 0 < A.1 := by
    obtain ⟨v⟩ := hc.nonempty
    exact lt_of_le_of_lt (Nat.zero_le _) v.2
  have hblock : ∀ i < (facts L A).length,
      A.1 + i * size L + size L ≤ A.1 + (facts L A).length * size L := by
    intro i hi
    have := Nat.mul_le_mul_right (size L) (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at this
    omega
  have hcl : ∀ i < (facts L A).length,
      cliqueEdges (A.1 + i * size L) (size L) ⊆ (pattern L A).2.1 :=
    fun i hi e he => mem_patternEdges.mpr ⟨i, hi, Or.inl he⟩
  have hsp : ∀ i < (facts L A).length,
      spokes L (A.1 + i * size L) ((facts L A).getD i (0, [])) ⊆ (pattern L A).2.1 :=
    fun i hi e he => mem_patternEdges.mpr ⟨i, hi, Or.inr he⟩
  have hshape : ∀ i < (facts L A).length, ∃ (j : Fin L.length)
      (z : Fin (L.get j) → Fin A.1), z ∈ (A.toRel L).rel j ∧
        (facts L A).getD i (0, []) = (j.val, List.ofFn fun k => (z k).val) := by
    intro i hi
    have h : (facts L A).getD i (0, []) ∈ facts L A := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact List.getElem_mem hi
    exact mem_facts.mp h
  have hspoke : ∀ i < (facts L A).length, ∀ (j : Fin L.length)
      (z : Fin (L.get j) → Fin A.1),
      (facts L A).getD i (0, []) = (j.val, List.ofFn fun k => (z k).val) →
      ∀ k : Fin (L.get j), Relation.ReflTransGen (Link (pattern L A))
        (A.1 + i * size L) (z k).val := by
    intro i hi j z heq k
    have hr : 2 ≤ L.get j := hL _ (List.get_mem L j)
    have hpos : 0 < wt L j k := wt_pos j.2 hr k.2
    have hlink : Link (pattern L A) (A.1 + i * size L + pre L j k + 0) (z k).val := by
      refine Or.inl (hsp i hi (mem_spokes.mpr ?_))
      rw [heq]
      refine ⟨k, by simp, 0, hpos, ?_⟩
      change _ = (_, listGetDNat (List.ofFn fun k => (z k).val) k.val)
      rw [listGetDNat_ofFn]
    have hlt : pre L j k + 0 < size L :=
      lt_of_lt_of_le (pre_add_lt j.2 hr k.2 hpos) (Nat.le_add_right _ 2)
    have h := reach_clique (hcl i hi) hlt
    rw [← Nat.add_assoc] at h
    exact (reach_symm h).tail hlink
  have hindex : ∀ (j : Fin L.length) (z : Fin (L.get j) → Fin A.1), z ∈ (A.toRel L).rel j →
      ∃ i < (facts L A).length,
        (facts L A).getD i (0, []) = (j.val, List.ofFn fun k => (z k).val) := by
    intro j z hz
    have h : (j.val, List.ofFn fun k => (z k).val) ∈ facts L A :=
      mem_facts.mpr ⟨j, z, hz, rfl⟩
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem h
    exact ⟨i, hi, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hie]; rfl⟩
  have hstep : ∀ a b : Fin A.1, (A.toRel L).joinGraph.Adj a b →
      Relation.ReflTransGen (Link (pattern L A)) a.val b.val := by
    intro a b hab
    have key : ∀ a b : Fin A.1, (∃ j, ∃ z ∈ (A.toRel L).rel j,
        a ∈ Set.range z ∧ b ∈ Set.range z) →
        Relation.ReflTransGen (Link (pattern L A)) a.val b.val := by
      rintro a b ⟨j, z, hz, ⟨k, rfl⟩, ⟨k', rfl⟩⟩
      obtain ⟨i, hi, heq⟩ := hindex j z hz
      exact (reach_symm (hspoke i hi j z heq k)).trans (hspoke i hi j z heq k')
    rcases hab.2 with h | h
    · exact key a b h
    · exact reach_symm (key b a h)
  have hroot : ∀ u (hu : u < A.1), Relation.ReflTransGen (Link (pattern L A)) u 0 := by
    intro u hu
    obtain ⟨w⟩ := hc.preconnected ⟨u, hu⟩ ⟨0, hn⟩
    have h : ∀ {a b : Fin A.1}, (A.toRel L).joinGraph.Walk a b →
        Relation.ReflTransGen (Link (pattern L A)) a.val b.val := by
      intro a b w
      induction w with
      | nil => exact Relation.ReflTransGen.refl
      | cons hadj _ ih => exact (hstep _ _ hadj).trans ih
    exact h w
  have hne : 0 < (facts L A).length := by
    obtain ⟨j, z, hz⟩ := hfact
    obtain ⟨i, hi, _⟩ := hindex j z hz
    omega
  have hnv : (pattern L A).1 = A.1 + (facts L A).length * size L := rfl
  refine ⟨⟨?_, ?_⟩, by omega, fun u hu => ?_, ?_⟩
  · intro e he
    obtain ⟨i, hi, he | he⟩ := mem_patternEdges.mp he
    · exact valid_cliqueEdges (hblock i hi) e he
    · obtain ⟨j, z, _, heq⟩ := hshape i hi
      obtain ⟨k, hk, t, ht, rfl⟩ := mem_spokes.mp he
      rw [heq] at hk ht ⊢
      have hk' : k < L.get j := by simpa using hk
      have hr : 2 ≤ L.get j := hL _ (List.get_mem L j)
      have h1 : pre L j.val k + t < size L :=
        lt_of_lt_of_le (pre_add_lt j.2 hr hk' ht) (Nat.le_add_right _ 2)
      have h2 := hblock i hi
      have h3 : listGetDNat (List.ofFn fun k => (z k).val) k = (z ⟨k, hk'⟩).val :=
        listGetDNat_ofFn (fun k => (z k).val) ⟨k, hk'⟩
      refine ⟨?_, ?_⟩
      · change A.1 + i * size L + pre L j.val k + t < _
        omega
      · change listGetDNat (List.ofFn fun k => (z k).val) k < _
        rw [h3]
        have := (z ⟨k, hk'⟩).2
        omega
  · intro e he
    rcases mem_patternNeqs.mp he with he | ⟨i, hi, he⟩
    · have := mem_pairsBelow.mp he
      exact ⟨by omega, by omega⟩
    · have h2 := hblock i hi
      exact valid_crossPairs h2 (by omega) e he
  · rcases lt_or_ge u A.1 with h | h
    · exact hroot u h
    · have hu' : u - A.1 < (facts L A).length * size L := by omega
      have hi : (u - A.1) / size L < (facts L A).length :=
        Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have ha : (u - A.1) % size L < size L := Nat.mod_lt _ (by omega)
      have hdec : A.1 + (u - A.1) / size L * size L + (u - A.1) % size L = u := by
        have := Nat.div_add_mod (u - A.1) (size L)
        rw [Nat.mul_comm] at this
        omega
      have h1 := reach_clique (hcl _ hi) ha
      rw [hdec] at h1
      obtain ⟨j, z, _, heq⟩ := hshape _ hi
      have hr : 2 ≤ L.get j := hL _ (List.get_mem L j)
      have h2 := hspoke _ hi j z heq ⟨0, by omega⟩
      exact h1.trans (h2.trans (hroot _ (z _).2))
  · exact List.ne_nil_of_mem
      (hcl 0 hne (mem_cliqueEdges.mpr ⟨0, 1, by omega, hm, rfl⟩))

lemma le_foldr_max (l : List ℕ) (d : ℕ) : d ≤ l.foldr max d ∧ ∀ x ∈ l, x ≤ l.foldr max d := by
  induction l with
  | nil => simp
  | cons a l ih =>
    refine ⟨le_trans ih.1 (le_max_right _ _), fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih.2 x hx) (le_max_right _ _)

lemma sound_diagrams {L : List ℕ} (hL : ∀ r ∈ L, 2 ≤ r) {F : List FinStructure}
    (hF : ∀ A ∈ F, (A.toRel L).joinGraph.Connected ∧ (A.toRel L).HasFact) :
    ∀ D ∈ diagrams (L, F), Sound D ∧ D.1 ≤ bound (L, F) := by
  intro D hD
  have hm := two_le_size L
  have hb := le_foldr_max
    (F.map fun A => A.1 + (facts L A).length * size L) (2 * size L + 3)
  have small : D.1 ≤ 2 * size L + 3 → D.1 ≤ bound (L, F) := fun h => le_trans h hb.1
  simp only [diagrams, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hD
  rcases hD with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨A, hA, rfl⟩
  · exact ⟨sound_meet hm, small (by change 2 * size L - 1 ≤ _; omega)⟩
  · exact ⟨sound_joined hm, small (by change 2 * size L ≤ _; omega)⟩
  · exact ⟨sound_fork hm, small (by change size L + 2 ≤ _; omega)⟩
  · exact ⟨sound_crowd hm, small (by change size L + (size L - 1) ≤ _; omega)⟩
  · exact ⟨sound_adjTails hm, small (by change 2 * size L + 2 ≤ _; omega)⟩
  · exact ⟨sound_pathTails hm, small (le_refl (2 * size L + 3))⟩
  · exact ⟨sound_pattern hL (hF A hA).1 (hF A hA).2, hb.2 _ (List.mem_map.mpr ⟨A, hA, rfl⟩)⟩

lemma avoids_family_iff_unrealized {x : List ℕ × List FinStructure}
    (h : ∀ D ∈ diagrams x, Sound D ∧ D.1 ≤ bound x) {V : Type*} (G : SimpleGraph V) :
    Avoids (family x) G ↔ ∀ D ∈ diagrams x, ¬ ∃ φ, Realizes D G φ := by
  classical
  have hv : ∀ D ∈ diagrams x, PosDiagram.RawValid D ∧ 0 < D.1 := fun D hD =>
    ⟨(h D hD).1.valid, (h D hD).1.pos⟩
  constructor
  · rintro hav D hD ⟨φ, hE, hN⟩
    obtain ⟨sound, hle⟩ := h D hD
    let img : Finset V := (Finset.range D.1).image φ
    let e : img ≃ Fin img.card := img.equivFin
    have hmem : ∀ u < D.1, φ u ∈ img := fun u hu =>
      Finset.mem_image_of_mem φ (Finset.mem_range.mpr hu)
    have hk : img.card ≤ bound x :=
      le_trans (le_trans Finset.card_image_le (by simp)) hle
    let g : Fin img.card → V := fun c => (e.symm c).val
    have ginj : Function.Injective g := fun a b hab => e.symm.injective (Subtype.ext hab)
    let E := (pairsBelow img.card).filter fun p =>
      if hp : p.1 < img.card ∧ p.2 < img.card then
        decide (G.Adj (g ⟨p.1, hp.1⟩) (g ⟨p.2, hp.2⟩))
      else false
    have hadj : ∀ a b : Fin img.card,
        (CherlinShelah.FinGraph.graph (img.card, E)).Adj a b ↔ G.Adj (g a) (g b) := by
      have hmemE : ∀ a b : Fin img.card,
          (a.val, b.val) ∈ E ↔ a.val < b.val ∧ G.Adj (g a) (g b) := by
        intro a b
        simp only [E, List.mem_filter, mem_pairsBelow, a.2, b.2, and_self, dite_true,
          decide_eq_true_eq, Fin.eta, and_true]
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      rw [graph_adj, hmemE ⟨a, ha⟩ ⟨b, hb⟩, hmemE ⟨b, hb⟩ ⟨a, ha⟩]
      constructor
      · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
        · exact h
        · exact h.symm
      · intro h
        have hne : a ≠ b := fun hab => h.ne (by subst hab; rfl)
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact ⟨hne, Or.inl ⟨hlt, h⟩⟩
        · exact ⟨hne, Or.inr ⟨hlt, h.symm⟩⟩
    have h0 : 0 < img.card := Finset.card_pos.mpr ⟨_, hmem 0 sound.pos⟩
    let ψ : ℕ → Fin img.card := fun u =>
      if hu : u < D.1 then e ⟨φ u, hmem u hu⟩ else ⟨0, h0⟩
    have hψ : ∀ u < D.1, g (ψ u) = φ u := by
      intro u hu
      simp only [g, ψ, dite_eq_left hu, Equiv.symm_apply_apply]
    have hreal : Realizes D (CherlinShelah.FinGraph.graph (img.card, E)) ψ := by
      refine ⟨fun a ha => ?_, fun p hp heq => ?_⟩
      · rw [hadj, hψ _ (sound.valid.1 a ha).1, hψ _ (sound.valid.1 a ha).2]
        exact hE a ha
      · refine hN p hp ?_
        rw [← hψ _ (sound.valid.2 p hp).1, ← hψ _ (sound.valid.2 p hp).2, heq]
    have hsurj : ∀ c : Fin img.card, ∃ u < D.1, ψ u = c := by
      intro c
      obtain ⟨u, hu, huc⟩ := Finset.mem_image.mp (e.symm c).2
      rw [Finset.mem_range] at hu
      refine ⟨u, hu, ginj ?_⟩
      rw [hψ u hu]
      exact huc
    have hreach : ∀ u, Relation.ReflTransGen (Link D) u 0 → u < D.1 →
        (CherlinShelah.FinGraph.graph (img.card, E)).Reachable (ψ u) (ψ 0) := by
      intro u hu
      induction hu using Relation.ReflTransGen.head_induction_on with
      | refl => exact fun _ => SimpleGraph.Reachable.refl _
      | @head a b hab _ ih =>
        intro _
        rcases hab with hab | hab
        · exact (hreal.1 _ hab).reachable.trans (ih (sound.valid.1 _ hab).2)
        · exact (hreal.1 _ hab).reachable.symm.trans (ih (sound.valid.1 _ hab).1)
    have hall : ∀ c, (CherlinShelah.FinGraph.graph (img.card, E)).Reachable c (ψ 0) := by
      intro c
      obtain ⟨u, hu, rfl⟩ := hsurj c
      exact hreach u (sound.reach u hu) hu
    have hconn : (CherlinShelah.FinGraph.graph (img.card, E)).Connected :=
      { preconnected := fun a b => (hall a).trans (hall b).symm
        nonempty := ⟨ψ 0⟩ }
    have hB : (img.card, E) ∈ family x :=
      mem_family.mpr ⟨_, E, hk, filter_mem_subsets _ _, (isConnected_iff _ _).mpr hconn,
        (violates_iff hv).mpr ⟨D, hD, ψ, hreal⟩, rfl⟩
    exact hav _ hB ⟨⟨⟨g, fun {a b} hab => (hadj a b).mp hab⟩, ginj⟩⟩
  · intro hno B hB hcopy
    obtain ⟨c⟩ := hcopy
    obtain ⟨k, E, _, _, _, hviol, rfl⟩ := mem_family.mp hB
    obtain ⟨D, hD, ψ, hE, hN⟩ := (violates_iff hv).mp hviol
    exact hno D hD ⟨fun u => c (ψ u), fun a ha => c.toHom.map_adj (hE a ha),
      fun p hp heq => hN p hp (c.injective heq)⟩

lemma family_connected {x : List ℕ × List FinStructure}
    (h : ∀ D ∈ diagrams x, Sound D ∧ D.1 ≤ bound x) :
    ∀ B ∈ family x, B.Connected ∧ B.HasEdge := by
  intro B hB
  obtain ⟨k, E, _, _, hconn, hviol, rfl⟩ := mem_family.mp hB
  obtain ⟨D, hD, ψ, hE, _⟩ :=
    (violates_iff fun D hD => ⟨(h D hD).1.valid, (h D hD).1.pos⟩).mp hviol
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (h D hD).1.edge
  exact ⟨(isConnected_iff _ _).mp hconn, _, _, hE a ha⟩

end CFree.Transfer
