module

public import CFree.Transfer.Witness

@[expose] public section

namespace CFree.Transfer

open CherlinShelah

section Blocks

variable {V : Type*} {G : SimpleGraph V} {m s : ℕ} {φ : ℕ → V}

lemma injOn_of_block (h : ∀ e ∈ cliqueEdges s m, G.Adj (φ e.1) (φ e.2)) :
    Set.InjOn (fun a => φ (s + a)) (Set.Iio m) := by
  intro a ha b hb hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (h _ (mem_cliqueEdges.mpr ⟨a, b, hlt, hb, rfl⟩)).ne hab
  · exact (h _ (mem_cliqueEdges.mpr ⟨b, a, hlt, ha, rfl⟩)).ne hab.symm

open Classical in
lemma clique_of_block (h : ∀ e ∈ cliqueEdges s m, G.Adj (φ e.1) (φ e.2)) :
    G.IsNClique m ((Finset.range m).image fun a => φ (s + a)) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_range] at ha hb
    rcases lt_trichotomy a b with hlt | rfl | hlt
    · exact h _ (mem_cliqueEdges.mpr ⟨a, b, hlt, hb, rfl⟩)
    · exact absurd rfl hxy
    · exact (h _ (mem_cliqueEdges.mpr ⟨b, a, hlt, ha, rfl⟩)).symm
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    rw [Finset.coe_range]
    exact injOn_of_block h

lemma block_edges {Q : Finset V} (hQ : G.IsNClique m Q) {f : ℕ → V}
    (hf : Set.InjOn f (Set.Iio m)) (hmem : ∀ a < m, f a ∈ Q)
    (hφ : ∀ a < m, φ (s + a) = f a) :
    ∀ e ∈ cliqueEdges s m, G.Adj (φ e.1) (φ e.2) := by
  intro e he
  obtain ⟨a, b, hab, hb, rfl⟩ := mem_cliqueEdges.mp he
  have ha : a < m := lt_trans hab hb
  change G.Adj (φ (s + a)) (φ (s + b))
  rw [hφ a ha, hφ b hb]
  exact hQ.isClique (hmem a ha) (hmem b hb) fun h => hab.ne (hf ha hb h)

lemma exists_enum {Q : Finset V} (hQ : G.IsNClique m Q) {a : ℕ} (ha : a < m) {x : V}
    (hx : x ∈ Q) : ∃ f : ℕ → V, Set.InjOn f (Set.Iio m) ∧ (∀ n < m, f n ∈ Q) ∧ f a = x := by
  classical
  let e0 : Fin m ≃ Q := (Q.equivFinOfCardEq hQ.card_eq).symm
  let e : Fin m ≃ Q := (Equiv.swap ⟨a, ha⟩ (e0.symm ⟨x, hx⟩)).trans e0
  let f : ℕ → V := fun n => if h : n < m then (e ⟨n, h⟩).val else x
  have hf : ∀ n (h : n < m), f n = (e ⟨n, h⟩).val := fun n h => dite_eq_left h
  refine ⟨f, fun p hp q hq h => ?_, fun n hn => ?_, ?_⟩
  · rw [hf p hp, hf q hq] at h
    exact congrArg Fin.val (e.injective (Subtype.ext h))
  · rw [hf n hn]
    exact (e _).2
  · rw [hf a ha]
    simp [e]

lemma exists_enum_two {Q : Finset V} (hQ : G.IsNClique m Q) {a b : ℕ} (ha : a < m)
    (hb : b < m) (hab : a ≠ b) {x y : V} (hx : x ∈ Q) (hy : y ∈ Q) (hxy : x ≠ y) :
    ∃ f : ℕ → V, Set.InjOn f (Set.Iio m) ∧ (∀ n < m, f n ∈ Q) ∧ f a = x ∧ f b = y := by
  classical
  obtain ⟨g, hg, hgQ, hga⟩ := exists_enum hQ ha hx
  have himg : (Finset.range m).image g = Q := by
    refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
      exact hgQ n (Finset.mem_range.mp hn)
    · rw [Finset.card_image_of_injOn (by rwa [Finset.coe_range]), Finset.card_range,
        hQ.card_eq]
  obtain ⟨c, hc, hgc⟩ := Finset.mem_image.mp (himg.symm ▸ hy)
  rw [Finset.mem_range] at hc
  have hca : c ≠ a := by
    intro h
    exact hxy (by rw [← hga, ← hgc, h])
  have hswap : ∀ n < m, Equiv.swap b c n < m := by
    intro n hn
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  refine ⟨fun n => g (Equiv.swap b c n), fun p hp q hq h => ?_, fun n hn => hgQ _ (hswap n hn),
    ?_, ?_⟩
  · exact (Equiv.swap b c).injective (hg (hswap p hp) (hswap q hq) h)
  · change g (Equiv.swap b c a) = x
    rw [Equiv.swap_apply_of_ne_of_ne hab hca.symm, hga]
  · change g (Equiv.swap b c b) = y
    rw [Equiv.swap_apply_left, hgc]

end Blocks

section Fixed

variable {V : Type*} {G : SimpleGraph V} {L : List ℕ}

lemma disjoint_of_not_meet (h : ¬ ∃ φ, Realizes (meet (size L)) G φ) (Q Q' : Finset V)
    (hQ : G.IsNClique (size L) Q) (hQ' : G.IsNClique (size L) Q') (hne : Q ≠ Q') :
    Disjoint Q Q' := by
  classical
  have hm := two_le_size L
  by_contra hd
  obtain ⟨v, hv, hv'⟩ := Finset.not_disjoint_iff.mp hd
  have hsub : ¬ Q ⊆ Q' := fun hs =>
    hne (Finset.eq_of_subset_of_card_le hs (by rw [hQ.card_eq, hQ'.card_eq]))
  obtain ⟨w, hw, hw'⟩ := Finset.not_subset.mp hsub
  obtain ⟨f, hf, hfQ, hf0, hf1⟩ := exists_enum_two hQ (a := 0) (b := size L - 1) (by omega)
    (by omega) (by omega) hw hv (fun h => hw' (h ▸ hv'))
  obtain ⟨g, hg, hgQ, hg0⟩ := exists_enum hQ' (a := 0) (by omega) hv'
  let φ : ℕ → V := fun n => if n < size L then f n else g (n - (size L - 1))
  have p1 : ∀ a < size L, φ (0 + a) = f a := fun a ha => by
    rw [Nat.zero_add]
    exact ite_eq_left ha
  have p2 : ∀ b < size L, φ (size L - 1 + b) = g b := by
    intro b hb
    rcases Nat.eq_zero_or_pos b with rfl | hpos
    · have : size L - 1 < size L := by omega
      simp only [φ, Nat.add_zero, this, ite_true, hf1, hg0]
    · have h1 : ¬ size L - 1 + b < size L := by omega
      have h2 : size L - 1 + b - (size L - 1) = b := by omega
      simp only [φ, h1, ite_false, h2]
  refine h ⟨φ, fun e he => ?_, fun p hp => ?_⟩
  · rcases List.mem_append.mp he with he | he
    · exact block_edges hQ hf hfQ p1 e he
    · exact block_edges hQ' hg hgQ p2 e he
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_crossPairs.mp hp
    have ha0 : a = 0 := by omega
    subst ha0
    change φ (0 + 0) ≠ φ (size L - 1 + b)
    rw [p1 0 (by omega), p2 b hb, hf0]
    exact fun h => hw' (h ▸ hgQ b hb)

lemma noEdge_of_not_joined (h : ¬ ∃ φ, Realizes (joined (size L)) G φ)
    (hd : ∀ Q Q', G.IsNClique (size L) Q → G.IsNClique (size L) Q' → Q ≠ Q' → Disjoint Q Q')
    (Q Q' : Finset V) (hQ : G.IsNClique (size L) Q) (hQ' : G.IsNClique (size L) Q')
    (hne : Q ≠ Q') (x : V) (hx : x ∈ Q) (y : V) (hy : y ∈ Q') : ¬ G.Adj x y := by
  intro hadj
  have hm := two_le_size L
  obtain ⟨f, hf, hfQ, hf0⟩ := exists_enum hQ (a := 0) (by omega) hx
  obtain ⟨g, hg, hgQ, hg0⟩ := exists_enum hQ' (a := 0) (by omega) hy
  let φ : ℕ → V := fun n => if n < size L then f n else g (n - size L)
  have p1 : ∀ a < size L, φ (0 + a) = f a := fun a ha => by
    rw [Nat.zero_add]
    exact ite_eq_left ha
  have p2 : ∀ b < size L, φ (size L + b) = g b := by
    intro b _
    have h1 : ¬ size L + b < size L := by omega
    simp only [φ, h1, ite_false, Nat.add_sub_cancel_left]
  refine h ⟨φ, fun e he => ?_, fun p hp => ?_⟩
  · simp only [joined, List.mem_append, List.mem_singleton] at he
    rcases he with (he | he) | rfl
    · exact block_edges hQ hf hfQ p1 e he
    · exact block_edges hQ' hg hgQ p2 e he
    · have q1 := p1 0 (by omega)
      have q2 := p2 0 (by omega)
      rw [Nat.zero_add] at q1
      rw [Nat.add_zero] at q2
      change G.Adj (φ 0) (φ (size L))
      rw [q1, q2, hf0, hg0]
      exact hadj
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_crossPairs.mp hp
    change φ (0 + a) ≠ φ (size L + b)
    rw [p1 a ha, p2 b hb]
    exact fun h => Finset.disjoint_left.mp (hd Q Q' hQ hQ' hne) (hfQ a ha) (h ▸ hgQ b hb)

lemma uniqueOut_of_not_fork (h : ¬ ∃ φ, Realizes (fork (size L)) G φ) (Q : Finset V)
    (hQ : G.IsNClique (size L) Q) (x : V) (hx : x ∈ Q) (y y' : V) (hy : y ∉ Q) (hy' : y' ∉ Q)
    (h1 : G.Adj x y) (h2 : G.Adj x y') : y = y' := by
  by_contra hne
  have hm := two_le_size L
  obtain ⟨f, hf, hfQ, hf0⟩ := exists_enum hQ (a := 0) (by omega) hx
  let φ : ℕ → V := fun n => if n < size L then f n else if n = size L then y else y'
  have p1 : ∀ a < size L, φ (0 + a) = f a := fun a ha => by
    rw [Nat.zero_add]
    exact ite_eq_left ha
  have q0 : φ 0 = x := by
    have := p1 0 (by omega)
    rw [Nat.zero_add] at this
    rw [this, hf0]
  have qy : φ (size L) = y := by simp only [φ, lt_irrefl, ite_false, ite_true]
  have qy' : φ (size L + 1) = y' := by
    have h3 : ¬ size L + 1 < size L := by omega
    have h4 : ¬ size L + 1 = size L := by omega
    simp only [φ, h3, h4, ite_false]
  refine h ⟨φ, fun e he => ?_, fun p hp => ?_⟩
  · simp only [fork, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | rfl | rfl
    · exact block_edges hQ hf hfQ p1 e he
    · change G.Adj (φ 0) (φ (size L))
      rwa [q0, qy]
    · change G.Adj (φ 0) (φ (size L + 1))
      rwa [q0, qy']
  · rcases List.mem_cons.mp hp with rfl | hp
    · change φ (size L) ≠ φ (size L + 1)
      rwa [qy, qy']
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_crossPairs.mp hp
      change φ (size L + a) ≠ φ (0 + b)
      rw [p1 b hb]
      have ha' : a = 0 ∨ a = 1 := by omega
      rcases ha' with rfl | rfl
      · rw [Nat.add_zero, qy]
        exact fun h => hy (h ▸ hfQ b hb)
      · rw [qy']
        exact fun h => hy' (h ▸ hfQ b hb)

lemma fewOut_of_not_crowd (h : ¬ ∃ φ, Realizes (crowd (size L)) G φ) (Q : Finset V)
    (hQ : G.IsNClique (size L) Q) (T : Finset V) (hT : T ⊆ Q)
    (hout : ∀ x ∈ T, ∃ y ∉ Q, G.Adj x y) : T.card ≤ outBound L := by
  classical
  by_contra hcard
  have hsize : size L = outBound L + 2 := rfl
  have hone : (Q \ T).card ≤ 1 := by
    have := Finset.card_sdiff_add_card_eq_card hT
    rw [hQ.card_eq] at this
    omega
  have hw : ∃ w ∈ Q, ∀ x ∈ Q, x ≠ w → x ∈ T := by
    rcases (Q \ T).eq_empty_or_nonempty with he | ⟨w, hw⟩
    · obtain ⟨w, hw⟩ : Q.Nonempty := Finset.card_pos.mp (by rw [hQ.card_eq]; omega)
      exact ⟨w, hw, fun x hx _ => Finset.sdiff_eq_empty_iff_subset.mp he hx⟩
    · refine ⟨w, (Finset.mem_sdiff.mp hw).1, fun x hx hne => ?_⟩
      by_contra hxT
      exact hne (Finset.card_le_one.mp hone x (Finset.mem_sdiff.mpr ⟨hx, hxT⟩) w hw)
  obtain ⟨w, hwQ, hwT⟩ := hw
  obtain ⟨f, hf, hfQ, hflast⟩ := exists_enum hQ (a := size L - 1) (by omega) hwQ
  have hfT : ∀ i < size L - 1, f i ∈ T := by
    intro i hi
    have hi' : i < size L := by omega
    have hlast : size L - 1 < size L := by omega
    refine hwT _ (hfQ i hi') fun h => ?_
    have := hf hi' hlast (h.trans hflast.symm)
    omega
  have hex : ∀ x, ∃ y, x ∈ T → y ∉ Q ∧ G.Adj x y := by
    intro x
    by_cases hx : x ∈ T
    · obtain ⟨y, hy⟩ := hout x hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨x, fun h => absurd h hx⟩
  choose out hspec using hex
  let φ : ℕ → V := fun n => if n < size L then f n else out (f (n - size L))
  have p1 : ∀ a < size L, φ (0 + a) = f a := fun a ha => by
    rw [Nat.zero_add]
    exact ite_eq_left ha
  have p2 : ∀ i, φ (size L + i) = out (f i) := by
    intro i
    have h1 : ¬ size L + i < size L := by omega
    simp only [φ, h1, ite_false, Nat.add_sub_cancel_left]
  refine h ⟨φ, fun e he => ?_, fun p hp => ?_⟩
  · simp only [crowd, List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with he | ⟨i, hi, rfl⟩
    · exact block_edges hQ hf hfQ p1 e he
    · have q := p1 i (by omega)
      rw [Nat.zero_add] at q
      change G.Adj (φ i) (φ (size L + i))
      rw [q, p2]
      exact (hspec _ (hfT i hi)).2
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_crossPairs.mp hp
    change φ (size L + a) ≠ φ (0 + b)
    rw [p1 b hb, p2]
    exact fun h => (hspec _ (hfT a ha)).1 (h ▸ hfQ b hb)

lemma indep_of_not_adjTails (h : ¬ ∃ φ, Realizes (adjTails (size L)) G φ)
    (z : V) (hz : z ∈ ends G (size L)) (z' : V) (hz' : z' ∈ ends G (size L)) :
    ¬ G.Adj z z' := by
  intro hadj
  have hm := two_le_size L
  obtain ⟨Q, hQ, hzQ, x, hx, hzx⟩ := hz
  obtain ⟨Q', hQ', hzQ', x', hx', hzx'⟩ := hz'
  obtain ⟨f, hf, hfQ, hf0⟩ := exists_enum hQ (a := 0) (by omega) hx
  obtain ⟨g, hg, hgQ, hg0⟩ := exists_enum hQ' (a := 0) (by omega) hx'
  let φ : ℕ → V := fun n => if n < size L then f n
    else if n < 2 * size L then g (n - size L) else if n = 2 * size L then z else z'
  have p1 : ∀ a < size L, φ (0 + a) = f a := fun a ha => by
    rw [Nat.zero_add]
    exact ite_eq_left ha
  have p2 : ∀ b < size L, φ (size L + b) = g b := by
    intro b hb
    have h1 : ¬ size L + b < size L := by omega
    have h2 : size L + b < 2 * size L := by omega
    simp only [φ, h1, h2, ite_false, ite_true, Nat.add_sub_cancel_left]
  have q0 : φ 0 = x := by
    have := p1 0 (by omega)
    rw [Nat.zero_add] at this
    rw [this, hf0]
  have qm : φ (size L) = x' := by
    have := p2 0 (by omega)
    rw [Nat.add_zero] at this
    rw [this, hg0]
  have qz : φ (2 * size L) = z := by
    have h1 : ¬ 2 * size L < size L := by omega
    simp only [φ, h1, lt_irrefl, ite_false, ite_true]
  have qz' : φ (2 * size L + 1) = z' := by
    have h1 : ¬ 2 * size L + 1 < size L := by omega
    have h2 : ¬ 2 * size L + 1 < 2 * size L := by omega
    have h3 : ¬ 2 * size L + 1 = 2 * size L := by omega
    simp only [φ, h1, h2, h3, ite_false]
  refine h ⟨φ, fun e he => ?_, fun p hp => ?_⟩
  · simp only [adjTails, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (he | he) | rfl | rfl | rfl
    · exact block_edges hQ hf hfQ p1 e he
    · exact block_edges hQ' hg hgQ p2 e he
    · change G.Adj (φ 0) (φ (2 * size L))
      rw [q0, qz]
      exact hzx.symm
    · change G.Adj (φ (size L)) (φ (2 * size L + 1))
      rw [qm, qz']
      exact hzx'.symm
    · change G.Adj (φ (2 * size L)) (φ (2 * size L + 1))
      rwa [qz, qz']
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_crossPairs.mp hp
      have ha0 : a = 0 := by omega
      subst ha0
      change φ (2 * size L + 0) ≠ φ (0 + b)
      rw [Nat.add_zero, qz, p1 b hb]
      exact fun h => hzQ (h ▸ hfQ b hb)
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_crossPairs.mp hp
      have ha0 : a = 0 := by omega
      subst ha0
      change φ (2 * size L + 1 + 0) ≠ φ (size L + b)
      rw [Nat.add_zero, qz', p2 b hb]
      exact fun h => hzQ' (h ▸ hgQ b hb)

lemma uniqueEnd_of_not_pathTails (h : ¬ ∃ φ, Realizes (pathTails (size L)) G φ)
    (v z : V) (hz : z ∈ ends G (size L)) (z' : V) (hz' : z' ∈ ends G (size L))
    (h1 : G.Adj v z) (h2 : G.Adj v z') : z = z' := by
  by_contra hne
  have hm := two_le_size L
  obtain ⟨Q, hQ, hzQ, x, hx, hzx⟩ := hz
  obtain ⟨Q', hQ', hzQ', x', hx', hzx'⟩ := hz'
  obtain ⟨f, hf, hfQ, hf0⟩ := exists_enum hQ (a := 0) (by omega) hx
  obtain ⟨g, hg, hgQ, hg0⟩ := exists_enum hQ' (a := 0) (by omega) hx'
  let φ : ℕ → V := fun n => if n < size L then f n
    else if n < 2 * size L then g (n - size L)
    else if n = 2 * size L then z else if n = 2 * size L + 1 then z' else v
  have p1 : ∀ a < size L, φ (0 + a) = f a := fun a ha => by
    rw [Nat.zero_add]
    exact ite_eq_left ha
  have p2 : ∀ b < size L, φ (size L + b) = g b := by
    intro b hb
    have h1 : ¬ size L + b < size L := by omega
    have h2 : size L + b < 2 * size L := by omega
    simp only [φ, h1, h2, ite_false, ite_true, Nat.add_sub_cancel_left]
  have q0 : φ 0 = x := by
    have := p1 0 (by omega)
    rw [Nat.zero_add] at this
    rw [this, hf0]
  have qm : φ (size L) = x' := by
    have := p2 0 (by omega)
    rw [Nat.add_zero] at this
    rw [this, hg0]
  have qz : φ (2 * size L) = z := by
    have h1 : ¬ 2 * size L < size L := by omega
    simp only [φ, h1, lt_irrefl, ite_false, ite_true]
  have qz' : φ (2 * size L + 1) = z' := by
    have h1 : ¬ 2 * size L + 1 < size L := by omega
    have h2 : ¬ 2 * size L + 1 < 2 * size L := by omega
    have h3 : ¬ 2 * size L + 1 = 2 * size L := by omega
    simp only [φ, h1, h2, h3, ite_false, ite_true]
  have qv : φ (2 * size L + 2) = v := by
    have h1 : ¬ 2 * size L + 2 < size L := by omega
    have h2 : ¬ 2 * size L + 2 < 2 * size L := by omega
    have h3 : ¬ 2 * size L + 2 = 2 * size L := by omega
    have h4 : ¬ 2 * size L + 2 = 2 * size L + 1 := by omega
    simp only [φ, h1, h2, h3, h4, ite_false]
  refine h ⟨φ, fun e he => ?_, fun p hp => ?_⟩
  · simp only [pathTails, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (he | he) | rfl | rfl | rfl | rfl
    · exact block_edges hQ hf hfQ p1 e he
    · exact block_edges hQ' hg hgQ p2 e he
    · change G.Adj (φ 0) (φ (2 * size L))
      rw [q0, qz]
      exact hzx.symm
    · change G.Adj (φ (size L)) (φ (2 * size L + 1))
      rw [qm, qz']
      exact hzx'.symm
    · change G.Adj (φ (2 * size L)) (φ (2 * size L + 2))
      rw [qz, qv]
      exact h1.symm
    · change G.Adj (φ (2 * size L + 1)) (φ (2 * size L + 2))
      rw [qz', qv]
      exact h2.symm
  · rcases List.mem_cons.mp hp with rfl | hp
    · change φ (2 * size L) ≠ φ (2 * size L + 1)
      rwa [qz, qz']
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_crossPairs.mp hp
      have ha0 : a = 0 := by omega
      subst ha0
      change φ (2 * size L + 0) ≠ φ (0 + b)
      rw [Nat.add_zero, qz, p1 b hb]
      exact fun h => hzQ (h ▸ hfQ b hb)
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_crossPairs.mp hp
      have ha0 : a = 0 := by omega
      subst ha0
      change φ (2 * size L + 1 + 0) ≠ φ (size L + b)
      rw [Nat.add_zero, qz', p2 b hb]
      exact fun h => hzQ' (h ▸ hgQ b hb)

lemma not_meet_of_disjoint
    (hd : ∀ Q Q', G.IsNClique (size L) Q → G.IsNClique (size L) Q' → Q ≠ Q' → Disjoint Q Q') :
    ¬ ∃ φ, Realizes (meet (size L)) G φ := by
  classical
  rintro ⟨φ, hE, hN⟩
  have hm := two_le_size L
  have h1 := clique_of_block (G := G) (φ := φ) (s := 0) (m := size L)
    fun e he => hE e (List.mem_append_left _ he)
  have h2 := clique_of_block (G := G) (φ := φ) (s := size L - 1) (m := size L)
    fun e he => hE e (List.mem_append_right _ he)
  refine Finset.not_disjoint_iff.mpr ⟨φ (size L - 1), ?_, ?_⟩ (hd _ _ h1 h2 fun heq => ?_)
  · exact Finset.mem_image.mpr
      ⟨size L - 1, Finset.mem_range.mpr (by omega), by rw [Nat.zero_add]⟩
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  · have h0 : φ 0 ∈ (Finset.range (size L)).image fun a => φ (0 + a) :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    rw [heq] at h0
    obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp h0
    rw [Finset.mem_range] at hb
    exact hN (0, size L - 1 + b) (mem_crossPairs.mpr ⟨0, by omega, b, hb, rfl⟩) hb'.symm

lemma not_joined_of_noEdge
    (hd : ∀ Q Q', G.IsNClique (size L) Q → G.IsNClique (size L) Q' → Q ≠ Q' →
      ∀ x ∈ Q, ∀ y ∈ Q', ¬ G.Adj x y) :
    ¬ ∃ φ, Realizes (joined (size L)) G φ := by
  classical
  rintro ⟨φ, hE, hN⟩
  have hm := two_le_size L
  have h1 := clique_of_block (G := G) (φ := φ) (s := 0) (m := size L)
    fun e he => hE e (by simp [joined, he])
  have h2 := clique_of_block (G := G) (φ := φ) (s := size L) (m := size L)
    fun e he => hE e (by simp [joined, he])
  have h0 : φ 0 ∈ (Finset.range (size L)).image fun a => φ (0 + a) :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  refine hd _ _ h1 h2 (fun heq => ?_) (φ 0) h0 (φ (size L))
    (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
    (hE (0, size L) (by simp [joined]))
  rw [heq] at h0
  obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp h0
  rw [Finset.mem_range] at hb
  refine hN (0, size L + b) (mem_crossPairs.mpr ⟨0, by omega, b, hb, ?_⟩) hb'.symm
  rw [Nat.zero_add]

lemma not_fork_of_uniqueOut
    (hu : ∀ Q, G.IsNClique (size L) Q → ∀ x ∈ Q, ∀ y y', y ∉ Q → y' ∉ Q →
      G.Adj x y → G.Adj x y' → y = y') :
    ¬ ∃ φ, Realizes (fork (size L)) G φ := by
  classical
  rintro ⟨φ, hE, hN⟩
  have hm := two_le_size L
  have h1 := clique_of_block (G := G) (φ := φ) (s := 0) (m := size L)
    fun e he => hE e (List.mem_append_left _ he)
  have hout : ∀ a < 2, φ (size L + a) ∉ (Finset.range (size L)).image fun a => φ (0 + a) := by
    intro a ha h
    obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp h
    rw [Finset.mem_range] at hb
    exact hN (size L + a, 0 + b) (List.mem_cons_of_mem _
      (mem_crossPairs.mpr ⟨a, ha, b, hb, rfl⟩)) hb'.symm
  refine hN (size L, size L + 1) List.mem_cons_self ?_
  refine hu _ h1 (φ 0) (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩) _ _
    (hout 0 (by omega)) (hout 1 (by omega)) (hE (0, size L) (by simp [fork]))
    (hE (0, size L + 1) (by simp [fork]))

lemma not_crowd_of_fewOut
    (hf : ∀ Q, G.IsNClique (size L) Q → ∀ T ⊆ Q, (∀ x ∈ T, ∃ y ∉ Q, G.Adj x y) →
      T.card ≤ outBound L) :
    ¬ ∃ φ, Realizes (crowd (size L)) G φ := by
  classical
  rintro ⟨φ, hE, hN⟩
  have hsize : size L = outBound L + 2 := rfl
  have hE1 : ∀ e ∈ cliqueEdges 0 (size L), G.Adj (φ e.1) (φ e.2) :=
    fun e he => hE e (List.mem_append_left _ he)
  have h1 := clique_of_block hE1
  let T := (Finset.range (size L - 1)).image fun a => φ (0 + a)
  have hT : T.card = size L - 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    rw [Finset.coe_range]
    exact (injOn_of_block hE1).mono (Set.Iio_subset_Iio (by omega))
  have := hf _ h1 T (Finset.image_subset_image (Finset.range_mono (by omega))) (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hi
    refine ⟨φ (size L + i), fun h => ?_, ?_⟩
    · obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp h
      rw [Finset.mem_range] at hb
      exact hN (size L + i, 0 + b) (mem_crossPairs.mpr ⟨i, hi, b, hb, rfl⟩) hb'.symm
    · rw [Nat.zero_add]
      exact hE (i, size L + i) (List.mem_append_right _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))
  omega

lemma not_adjTails_of_indep
    (hi : ∀ z ∈ ends G (size L), ∀ z' ∈ ends G (size L), ¬ G.Adj z z') :
    ¬ ∃ φ, Realizes (adjTails (size L)) G φ := by
  classical
  rintro ⟨φ, hE, hN⟩
  have hm := two_le_size L
  have h1 := clique_of_block (G := G) (φ := φ) (s := 0) (m := size L)
    fun e he => hE e (by simp [adjTails, he])
  have h2 := clique_of_block (G := G) (φ := φ) (s := size L) (m := size L)
    fun e he => hE e (by simp [adjTails, he])
  have hz : φ (2 * size L) ∈ ends G (size L) := by
    refine ⟨_, h1, fun h => ?_, φ 0,
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩,
      (hE (0, 2 * size L) (by simp [adjTails])).symm⟩
    obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp h
    rw [Finset.mem_range] at hb
    exact hN (2 * size L + 0, 0 + b) (List.mem_append_left _
      (mem_crossPairs.mpr ⟨0, by omega, b, hb, rfl⟩)) hb'.symm
  have hz' : φ (2 * size L + 1) ∈ ends G (size L) := by
    refine ⟨_, h2, fun h => ?_, φ (size L),
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩,
      (hE (size L, 2 * size L + 1) (by simp [adjTails])).symm⟩
    obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp h
    rw [Finset.mem_range] at hb
    exact hN (2 * size L + 1 + 0, size L + b) (List.mem_append_right _
      (mem_crossPairs.mpr ⟨0, by omega, b, hb, rfl⟩)) hb'.symm
  exact hi _ hz _ hz' (hE (2 * size L, 2 * size L + 1) (by simp [adjTails]))

lemma not_pathTails_of_uniqueEnd
    (hu : ∀ v, ∀ z ∈ ends G (size L), ∀ z' ∈ ends G (size L), G.Adj v z →
      G.Adj v z' → z = z') :
    ¬ ∃ φ, Realizes (pathTails (size L)) G φ := by
  classical
  rintro ⟨φ, hE, hN⟩
  have hm := two_le_size L
  have h1 := clique_of_block (G := G) (φ := φ) (s := 0) (m := size L)
    fun e he => hE e (by simp [pathTails, he])
  have h2 := clique_of_block (G := G) (φ := φ) (s := size L) (m := size L)
    fun e he => hE e (by simp [pathTails, he])
  have hz : φ (2 * size L) ∈ ends G (size L) := by
    refine ⟨_, h1, fun h => ?_, φ 0,
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩,
      (hE (0, 2 * size L) (by simp [pathTails])).symm⟩
    obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp h
    rw [Finset.mem_range] at hb
    exact hN (2 * size L + 0, 0 + b) (List.mem_cons_of_mem _ (List.mem_append_left _
      (mem_crossPairs.mpr ⟨0, by omega, b, hb, rfl⟩))) hb'.symm
  have hz' : φ (2 * size L + 1) ∈ ends G (size L) := by
    refine ⟨_, h2, fun h => ?_, φ (size L),
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩,
      (hE (size L, 2 * size L + 1) (by simp [pathTails])).symm⟩
    obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp h
    rw [Finset.mem_range] at hb
    exact hN (2 * size L + 1 + 0, size L + b) (List.mem_cons_of_mem _ (List.mem_append_right _
      (mem_crossPairs.mpr ⟨0, by omega, b, hb, rfl⟩))) hb'.symm
  refine hN (2 * size L, 2 * size L + 1) List.mem_cons_self ?_
  exact hu (φ (2 * size L + 2)) _ hz _ hz'
    (hE (2 * size L, 2 * size L + 2) (by simp [pathTails])).symm
    (hE (2 * size L + 1, 2 * size L + 2) (by simp [pathTails])).symm

end Fixed

end CFree.Transfer
