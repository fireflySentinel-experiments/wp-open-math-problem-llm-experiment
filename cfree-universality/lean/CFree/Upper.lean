module

public import CFree.Obstructions
public import CFree.Theorem1.TreePrimrecA

@[expose] public section

namespace CherlinShelah

open SimpleGraph CFree

abbrev RCode : Type := FinGraph × List ℕ

abbrev Entry : Type := (RCode × RCode) ⊕ (ℕ × RCode)

def edgeB (F : FinGraph) (i j : ℕ) : Bool :=
  !(i == j) && (F.2.any (fun e => e == (i, j)) || F.2.any (fun e => e == (j, i)))

lemma edgeB_iff (F : FinGraph) (i j : Fin F.1) :
    edgeB F i j = true ↔ F.graph.Adj i j := by
  simp [edgeB, FinGraph.graph, Fin.val_inj]

def injLists (k m : ℕ) : List (List ℕ) :=
  (allTuples (List.range m) k).filter isNodupNatB

lemma mem_injLists (k m : ℕ) (f : List ℕ) :
    f ∈ injLists k m ↔ ∃ e : Fin k ↪ Fin m, f = List.ofFn fun i => (e i : ℕ) := by
  simp only [injLists, List.mem_filter, mem_allTuples, isNodupNatB_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨rfl, hlt⟩, hnd⟩
    refine ⟨⟨fun i => ⟨f[i.val], hlt _ (List.getElem_mem _)⟩, fun i j hij => ?_⟩, ?_⟩
    · have h : f[i.val] = f[j.val] := congrArg Fin.val hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)
    · exact (List.ofFn_getElem).symm
  · rintro ⟨e, rfl⟩
    refine ⟨⟨by simp, fun x hx => ?_⟩, ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact (e i).2
    · exact List.nodup_ofFn.mpr fun i j h => e.injective (Fin.ext h)

lemma any_injLists (k m : ℕ) (P : List ℕ → Bool) :
    (injLists k m).any P = true ↔
      ∃ e : Fin k ↪ Fin m, P (List.ofFn fun i => (e i : ℕ)) = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨f, hf, hP⟩
    obtain ⟨e, rfl⟩ := (mem_injLists k m f).mp hf
    exact ⟨e, hP⟩
  · rintro ⟨e, hP⟩
    exact ⟨_, (mem_injLists k m _).mpr ⟨e, rfl⟩, hP⟩

lemma getD_ofFn_val {k : ℕ} (f : Fin k → ℕ) (i : Fin k) :
    (List.ofFn f).getD i.val 0 = f i := by
  simp [List.getD_eq_getElem?_getD]

def homB (F G : FinGraph) (f : List ℕ) : Bool :=
  (List.range F.1).all fun i => (List.range F.1).all fun j =>
    !edgeB F i j || edgeB G (f.getD i 0) (f.getD j 0)

def reflB (F G : FinGraph) (f : List ℕ) : Bool :=
  (List.range F.1).all fun i => (List.range F.1).all fun j =>
    !edgeB G (f.getD i 0) (f.getD j 0) || edgeB F i j

lemma all_range_iff (n : ℕ) (p : ℕ → Bool) :
    (List.range n).all p = true ↔ ∀ i : Fin n, p i = true := by
  simp only [List.all_eq_true, List.mem_range]
  exact ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩

lemma not_or_eq_true_iff (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> simp

lemma homB_iff (F G : FinGraph) (e : Fin F.1 → Fin G.1) :
    homB F G (List.ofFn fun i => (e i : ℕ)) = true ↔
      ∀ i j, F.graph.Adj i j → G.graph.Adj (e i) (e j) := by
  simp only [homB, all_range_iff, not_or_eq_true_iff, getD_ofFn_val, edgeB_iff]

lemma reflB_iff (F G : FinGraph) (e : Fin F.1 → Fin G.1) :
    reflB F G (List.ofFn fun i => (e i : ℕ)) = true ↔
      ∀ i j, G.graph.Adj (e i) (e j) → F.graph.Adj i j := by
  simp only [reflB, all_range_iff, not_or_eq_true_iff, getD_ofFn_val, edgeB_iff]

def copyB (F G : FinGraph) : Bool := (injLists F.1 G.1).any (homB F G)

lemma copyB_iff (F G : FinGraph) : copyB F G = true ↔ F.graph.IsContained G.graph := by
  rw [copyB, any_injLists]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨⟨⟨e, fun {i j} h => (homB_iff F G e).mp he i j h⟩, e.injective⟩⟩
  · rintro ⟨c⟩
    exact ⟨⟨c, c.injective⟩, (homB_iff F G c).mpr fun _ _ h => c.toHom.map_adj h⟩

def avoidsB (C : List FinGraph) (G : FinGraph) : Bool := C.all fun F => !copyB F G

lemma avoidsB_iff (C : List FinGraph) (G : FinGraph) :
    avoidsB C G = true ↔ Avoids C G.graph := by
  simp only [avoidsB, List.all_eq_true, Bool.not_eq_true', Avoids, SimpleGraph.Free]
  exact forall₂_congr fun F _ => by rw [← copyB_iff, Bool.not_eq_true]

def validB (n : ℕ) (A : RCode) : Bool :=
  isNodupNatB A.2 && (A.2.length == n) && A.2.all fun v => decide (v < A.1.1)

lemma validB_iff (n : ℕ) (A : RCode) :
    validB n A = true ↔ A.2.Nodup ∧ A.2.length = n ∧ ∀ v ∈ A.2, v < A.1.1 := by
  simp [validB, isNodupNatB_eq_true, and_assoc]

lemma root_lt {n : ℕ} {A : RCode} (h : validB n A = true) (i : Fin n) :
    A.2.getD i.val 0 < A.1.1 := by
  obtain ⟨_, hlen, hlt⟩ := (validB_iff n A).mp h
  have hi : i.val < A.2.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact hlt _ (List.getElem_mem hi)

def rootedOf {n : ℕ} (A : RCode) (h : validB n A = true) : RootedGraph n where
  size := A.1.1
  graph := A.1.graph
  root :=
    ⟨fun i => ⟨A.2.getD i.val 0, root_lt h i⟩, fun i j hij => by
      obtain ⟨hnd, hlen, _⟩ := (validB_iff n A).mp h
      have hi : i.val < A.2.length := by omega
      have hj : j.val < A.2.length := by omega
      have hv := congrArg Fin.val hij
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hj, Option.getD_some] at hv
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hv)⟩

def allPairs (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun i => (List.range m).map fun j => (i, j)

lemma mem_allPairs (m : ℕ) (p : ℕ × ℕ) : p ∈ allPairs m ↔ p.1 < m ∧ p.2 < m := by
  obtain ⟨a, b⟩ := p
  simp [allPairs]

open Classical in
noncomputable def edgeList {m : ℕ} (G : SimpleGraph (Fin m)) : List (ℕ × ℕ) :=
  (allPairs m).filter fun p => decide (∃ i j : Fin m, i.val = p.1 ∧ j.val = p.2 ∧ G.Adj i j)

lemma graph_edgeList {m : ℕ} (G : SimpleGraph (Fin m)) :
    FinGraph.graph (m, edgeList G) = G := by
  classical
  have key : ∀ i j : Fin m, (i.val, j.val) ∈ edgeList G ↔ G.Adj i j := by
    intro i j
    simp only [edgeList, List.mem_filter, mem_allPairs, i.2, j.2, and_self, true_and,
      decide_eq_true_eq]
    constructor
    · rintro ⟨i', j', hi, hj, h⟩
      rwa [Fin.ext hi, Fin.ext hj] at h
    · exact fun h => ⟨i, j, rfl, rfl, h⟩
  ext i j
  change i ≠ j ∧ ((i.val, j.val) ∈ edgeList G ∨ (j.val, i.val) ∈ edgeList G) ↔ G.Adj i j
  rw [key, key]
  exact ⟨fun h => h.2.elim id fun h' => h'.symm, fun h => ⟨h.ne, Or.inl h⟩⟩

noncomputable def encodeR {n : ℕ} (H : RootedGraph n) : RCode :=
  ((H.size, edgeList H.graph), List.ofFn fun i => (H.root i).val)

lemma validB_encodeR {n : ℕ} (H : RootedGraph n) : validB n (encodeR H) = true := by
  rw [validB_iff]
  refine ⟨?_, by simp [encodeR], fun v hv => ?_⟩
  · exact List.nodup_ofFn.mpr fun i j h => H.root.injective (Fin.ext h)
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact (H.root i).2

lemma rootedOf_encodeR {n : ℕ} (H : RootedGraph n) (h : validB n (encodeR H) = true) :
    rootedOf (encodeR H) h = H := by
  have hg : FinGraph.graph (H.size, edgeList H.graph) = H.graph := graph_edgeList _
  have hr : ∀ i : Fin n, (List.ofFn fun i => (H.root i).val).getD i.val 0 = (H.root i).val :=
    fun i => getD_ofFn_val _ i
  obtain ⟨size, graph, root⟩ := H
  simp only [rootedOf, encodeR, RootedGraph.mk.injEq, heq_eq_eq, true_and]
  exact ⟨hg, DFunLike.ext _ _ fun i => Fin.ext (hr i)⟩

lemma avoids_encodeR {C : List FinGraph} {n : ℕ} (H : RootedGraph n) (h : Avoids C H.graph) :
    avoidsB C (encodeR H).1 = true := by
  rw [avoidsB_iff]
  change Avoids C (FinGraph.graph (H.size, edgeList H.graph))
  rwa [graph_edgeList]

def subsB (l : List (ℕ × ℕ)) : List (List (ℕ × ℕ)) :=
  l.foldr (fun x acc => acc ++ acc.map (x :: ·)) [[]]

lemma filter_mem_subsB (p : ℕ × ℕ → Bool) (l : List (ℕ × ℕ)) : l.filter p ∈ subsB l := by
  induction l with
  | nil => simp [subsB]
  | cons x xs ih =>
    have h : subsB (x :: xs) = subsB xs ++ (subsB xs).map (x :: ·) := rfl
    rw [h, List.mem_append, List.filter_cons]
    split
    · exact Or.inr (List.mem_map_of_mem ih)
    · exact Or.inl ih

def rootsEqB (n : ℕ) (rA rB f g : List ℕ) : Bool :=
  (List.range n).all fun i => f.getD (rA.getD i 0) 0 == g.getD (rB.getD i 0) 0

def rootsToB (n : ℕ) (rA rB f : List ℕ) : Bool :=
  (List.range n).all fun i => f.getD (rA.getD i 0) 0 == rB.getD i 0

def indB (A G : FinGraph) (f : List ℕ) : Bool := homB A G f && reflB A G f

lemma indB_iff (A G : FinGraph) (e : Fin A.1 → Fin G.1) :
    indB A G (List.ofFn fun i => (e i : ℕ)) = true ↔
      ∀ i j, G.graph.Adj (e i) (e j) ↔ A.graph.Adj i j := by
  rw [indB, Bool.and_eq_true, homB_iff, reflB_iff]
  exact ⟨fun h i j => ⟨h.2 i j, h.1 i j⟩, fun h => ⟨fun i j => (h i j).2, fun i j => (h i j).1⟩⟩

lemma any_indB (A G : FinGraph) (Q : List ℕ → Bool) :
    ((injLists A.1 G.1).any fun f => indB A G f && Q f) = true ↔
      ∃ e : A.graph ↪g G.graph, Q (List.ofFn fun i => (e i : ℕ)) = true := by
  rw [any_injLists]
  constructor
  · rintro ⟨e, he⟩
    rw [Bool.and_eq_true] at he
    exact ⟨⟨e, fun {i j} => (indB_iff A G e).mp he.1 i j⟩, he.2⟩
  · rintro ⟨e, he⟩
    refine ⟨e.toEmbedding, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨(indB_iff A G e).mpr fun i j => e.map_adj_iff, he⟩

def leB (n : ℕ) (A B : RCode) : Bool :=
  (injLists A.1.1 B.1.1).any fun f => indB A.1 B.1 f && rootsToB n A.2 B.2 f

lemma leB_iff {n : ℕ} (A B : RCode) (hA : validB n A = true) (hB : validB n B = true) :
    leB n A B = true ↔ (rootedOf A hA).LE (rootedOf B hB) := by
  rw [leB, any_indB]
  refine exists_congr fun e => ?_
  rw [rootsToB, all_range_iff]
  refine forall_congr' fun i => ?_
  have h := getD_ofFn_val (fun x => (e x : ℕ)) ⟨A.2.getD i.val 0, root_lt hA i⟩
  rw [beq_iff_eq, h]
  exact (Fin.ext_iff (b := ⟨B.2.getD i.val 0, root_lt hB i⟩)).symm

def hostB (C : List FinGraph) (n : ℕ) (A B : RCode) (H : FinGraph) : Bool :=
  avoidsB C H && (injLists A.1.1 H.1).any fun f => indB A.1 H f &&
    (injLists B.1.1 H.1).any fun g => indB B.1 H g && rootsEqB n A.2 B.2 f g

def compatB (C : List FinGraph) (n : ℕ) (A B : RCode) : Bool :=
  (List.range (A.1.1 + B.1.1 + 1)).any fun m =>
    (subsB (allPairs m)).any fun E => hostB C n A B (m, E)

lemma hostB_iff {C : List FinGraph} {n : ℕ} (A B : RCode) (hA : validB n A = true)
    (hB : validB n B = true) (H : FinGraph) :
    hostB C n A B H = true ↔ Avoids C H.graph ∧
      ∃ (f : (rootedOf A hA).graph ↪g H.graph) (g : (rootedOf B hB).graph ↪g H.graph),
        ∀ i, f ((rootedOf A hA).root i) = g ((rootedOf B hB).root i) := by
  rw [hostB, Bool.and_eq_true, avoidsB_iff, any_indB]
  refine and_congr_right fun _ => exists_congr fun f => ?_
  rw [any_indB]
  refine exists_congr fun g => ?_
  rw [rootsEqB, all_range_iff]
  refine forall_congr' fun i => ?_
  have h1 := getD_ofFn_val (fun x => (f x : ℕ)) ⟨A.2.getD i.val 0, root_lt hA i⟩
  have h2 := getD_ofFn_val (fun x => (g x : ℕ)) ⟨B.2.getD i.val 0, root_lt hB i⟩
  rw [beq_iff_eq, h1, h2]
  exact Fin.ext_iff.symm

lemma compatB_iff {C : List FinGraph} {n : ℕ} (A B : RCode) (hA : validB n A = true)
    (hB : validB n B = true) :
    compatB C n A B = true ↔ (rootedOf A hA).Compatible C (rootedOf B hB) := by
  rw [compatible_iff_bounded]
  simp only [compatB, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨m, hm, E, _, h⟩
    obtain ⟨h1, f, g, hfg⟩ := (hostB_iff A B hA hB (m, E)).mp h
    exact ⟨m, Nat.lt_succ_iff.mp hm, FinGraph.graph (m, E), h1, f, g, hfg⟩
  · rintro ⟨m, hm, H, h1, f, g, hfg⟩
    classical
    refine ⟨m, Nat.lt_succ_iff.mpr hm, edgeList H, filter_mem_subsB _ _, ?_⟩
    rw [hostB_iff A B hA hB]
    have key : ∀ K : SimpleGraph (Fin m), K = H → Avoids C K ∧
        ∃ (f : (rootedOf A hA).graph ↪g K) (g : (rootedOf B hB).graph ↪g K),
          ∀ i, f ((rootedOf A hA).root i) = g ((rootedOf B hB).root i) := by
      rintro K rfl
      exact ⟨h1, f, g, hfg⟩
    exact key _ (graph_edgeList H)

def nilR : RCode := ((0, []), [])

def levelList (H : RCode) (rest : List ℕ) : List (List RCode) :=
  [H] :: rest.map fun x => Denumerable.ofNat (List RCode) x

def childB (C : List FinGraph) (n : ℕ) (P Q R : RCode) : Bool :=
  validB n Q && avoidsB C Q.1 && validB n R && avoidsB C R.1 && leB n P Q && leB n P R &&
    !compatB C n Q R

def stepB (C : List FinGraph) (n k : ℕ) (prev next : List RCode) : Bool :=
  (next.length == 2 ^ (k + 1)) && (List.range (2 ^ k)).all fun i =>
    childB C n (prev.getD i nilR) (next.getD (2 * i) nilR) (next.getD (2 * i + 1) nilR)

def levelsB (C : List FinGraph) (n : ℕ) (H : RCode) (rest : List ℕ) : Bool :=
  (List.range rest.length).all fun k =>
    stepB C n k ((levelList H rest).getD k []) ((levelList H rest).getD (k + 1) [])

def pairB (C : List FinGraph) (p : RCode × RCode) : Bool :=
  validB 0 p.1 && validB 0 p.2 && avoidsB C p.1.1 && avoidsB C p.2.1 && !compatB C 0 p.1 p.2

def emptyForbiddenB (C : List FinGraph) : Bool := C.any fun F => F.1 == 0

def entryB (C : List FinGraph) (rest : List ℕ) : Entry → Bool
  | .inl p => pairB C p && rest.all (fun x => x == 0)
  | .inr q => decide (1 ≤ q.1) && validB q.1 q.2 && avoidsB C q.2.1 && levelsB C q.1 q.2 rest

def obsTree (C : List FinGraph) : List ℕ → Bool
  | [] => true
  | a :: rest => emptyForbiddenB C || entryB C rest (Denumerable.ofNat Entry a)

lemma levelList_getD_prefix (H : RCode) {rest rest' : List ℕ} (h : rest' <+: rest) {k : ℕ}
    (hk : k ≤ rest'.length) :
    (levelList H rest').getD k [] = (levelList H rest).getD k [] := by
  have hp : levelList H rest' <+: levelList H rest := by
    obtain ⟨t, rfl⟩ := h
    exact ⟨t.map (Denumerable.ofNat (List RCode)), by simp [levelList]⟩
  have hk' : k < (levelList H rest').length := by simp [levelList]; omega
  obtain ⟨t, ht⟩ := hp
  rw [← ht, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hk']

lemma entryB_prefix (C : List FinGraph) {rest rest' : List ℕ} (h : rest' <+: rest) (e : Entry)
    (he : entryB C rest e = true) : entryB C rest' e = true := by
  cases e with
  | inl p =>
    simp only [entryB, Bool.and_eq_true, List.all_eq_true] at he ⊢
    exact ⟨he.1, fun x hx => he.2 x (h.subset hx)⟩
  | inr q =>
    simp only [entryB, Bool.and_eq_true] at he ⊢
    refine ⟨he.1, ?_⟩
    have hl := he.2
    simp only [levelsB, List.all_eq_true, List.mem_range] at hl ⊢
    intro k hk
    rw [levelList_getD_prefix q.2 h hk.le, levelList_getD_prefix q.2 h (Nat.succ_le_of_lt hk)]
    exact hl k (lt_of_lt_of_le hk h.length_le)

lemma isTree_obsTree (C : List FinGraph) : IsTree {s | obsTree C s = true} := by
  intro s t hts hs
  cases t with
  | nil => rfl
  | cons a rest' =>
    obtain ⟨u, rfl⟩ := hts
    change (emptyForbiddenB C || entryB C (rest' ++ u) (Denumerable.ofNat Entry a)) = true at hs
    change (emptyForbiddenB C || entryB C rest' (Denumerable.ofNat Entry a)) = true
    rw [Bool.or_eq_true] at hs ⊢
    exact hs.imp_right (entryB_prefix C (List.prefix_append _ _) _)

def wordIndex (s : List Bool) : ℕ := s.foldl (fun i b => 2 * i + b.toNat) 0

lemma wordIndex_append (s : List Bool) (b : Bool) :
    wordIndex (s ++ [b]) = 2 * wordIndex s + b.toNat := by
  simp [wordIndex]

lemma wordIndex_lt (s : List Bool) : wordIndex s < 2 ^ s.length := by
  induction s using List.reverseRecOn with
  | nil => simp [wordIndex]
  | append_singleton s b ih =>
    rw [wordIndex_append, List.length_append, List.length_singleton, pow_succ]
    have := Bool.toNat_le b
    omega

def wordOf : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, i => wordOf k (i / 2) ++ [i % 2 == 1]

lemma wordOf_even (k i : ℕ) : wordOf (k + 1) (2 * i) = wordOf k i ++ [false] := by
  have h1 : 2 * i / 2 = i := by omega
  have h2 : 2 * i % 2 = 0 := by omega
  simp [wordOf, h1, h2]

lemma wordOf_odd (k i : ℕ) : wordOf (k + 1) (2 * i + 1) = wordOf k i ++ [true] := by
  have h1 : (2 * i + 1) / 2 = i := by omega
  have h2 : (2 * i + 1) % 2 = 1 := by omega
  simp [wordOf, h1, h2]

lemma map_range_succ_eq (x : ℕ → ℕ) (m : ℕ) :
    (List.range (m + 1)).map x = x 0 :: (List.range m).map fun k => x (k + 1) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

lemma no_branch_of_hasStrongUniversal {C : List FinGraph} (hE : emptyForbiddenB C = false)
    (h1 : ∀ A B : RootedGraph 0, Avoids C A.graph → Avoids C B.graph → A.Compatible C B)
    (h2 : ∀ n, 1 ≤ n → ¬ ∃ H : List Bool → RootedGraph n,
        (∀ s, Avoids C (H s).graph) ∧
        ∀ s, (H s).LE (H (s ++ [false])) ∧ (H s).LE (H (s ++ [true])) ∧
          ¬ (H (s ++ [false])).Compatible C (H (s ++ [true]))) :
    ¬ HasInfiniteBranch {s | obsTree C s = true} := by
  rintro ⟨x, hx⟩
  set y : ℕ → ℕ := fun k => x (k + 1) with hy
  have key : ∀ m, entryB C ((List.range m).map y) (Denumerable.ofNat Entry (x 0)) = true := by
    intro m
    have h := hx (m + 1)
    rw [map_range_succ_eq] at h
    change (emptyForbiddenB C || _) = true at h
    rwa [hE, Bool.false_or] at h
  generalize Denumerable.ofNat Entry (x 0) = e at key
  cases e with
  | inl p =>
    have h := key 0
    simp only [entryB, pairB, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hA, hB⟩, aA⟩, aB⟩, hinc⟩, _⟩ := h
    have hc := h1 (rootedOf p.1 hA) (rootedOf p.2 hB) ((avoidsB_iff _ _).mp aA)
      ((avoidsB_iff _ _).mp aB)
    rw [← compatB_iff p.1 p.2 hA hB, hinc] at hc
    exact Bool.false_ne_true hc
  | inr q =>
    obtain ⟨n, H⟩ := q
    have h0 := key 0
    simp only [entryB, Bool.and_eq_true, decide_eq_true_eq] at h0
    obtain ⟨⟨⟨hn, hHv⟩, hHa⟩, _⟩ := h0
    set L : ℕ → List RCode := fun k => (levelList H ((List.range k).map y)).getD k [] with hL
    set c : List Bool → RCode := fun s => (L s.length).getD (wordIndex s) nilR with hc
    have hstep : ∀ k, stepB C n k (L k) (L (k + 1)) = true := by
      intro k
      have h := key (k + 1)
      simp only [entryB, Bool.and_eq_true] at h
      have hl := h.2
      simp only [levelsB, List.all_eq_true, List.mem_range] at hl
      have hk := hl k (by simp)
      have hpre : (List.range k).map y <+: (List.range (k + 1)).map y := by
        rw [List.range_succ, List.map_append]
        exact List.prefix_append _ _
      rw [← levelList_getD_prefix H hpre (by simp)] at hk
      exact hk
    have hchild : ∀ s, childB C n (c s) (c (s ++ [false])) (c (s ++ [true])) = true := by
      intro s
      have h := hstep s.length
      simp only [stepB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
      have h' := h.2 (wordIndex s) (wordIndex_lt s)
      have e0 : c (s ++ [false]) = (L (s.length + 1)).getD (2 * wordIndex s) nilR := by
        simp [hc, wordIndex_append]
      have e1 : c (s ++ [true]) = (L (s.length + 1)).getD (2 * wordIndex s + 1) nilR := by
        simp [hc, wordIndex_append]
      rw [e0, e1]
      exact h'
    have hsplit : ∀ s, validB n (c (s ++ [false])) = true ∧
        avoidsB C (c (s ++ [false])).1 = true ∧ validB n (c (s ++ [true])) = true ∧
        avoidsB C (c (s ++ [true])).1 = true ∧ leB n (c s) (c (s ++ [false])) = true ∧
        leB n (c s) (c (s ++ [true])) = true ∧
        compatB C n (c (s ++ [false])) (c (s ++ [true])) = false := by
      intro s
      have h := hchild s
      simp only [childB, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨⟨a, b⟩, d⟩, e⟩, f⟩, g⟩, i⟩ := h
      exact ⟨a, b, d, e, f, g, i⟩
    have hgood : ∀ s, validB n (c s) = true ∧ avoidsB C (c s).1 = true := by
      intro s
      induction s using List.reverseRecOn with
      | nil =>
        have e : c [] = H := rfl
        rw [e]
        exact ⟨hHv, hHa⟩
      | append_singleton s b _ =>
        cases b
        · exact ⟨(hsplit s).1, (hsplit s).2.1⟩
        · exact ⟨(hsplit s).2.2.1, (hsplit s).2.2.2.1⟩
    refine h2 n hn ⟨fun s => rootedOf (c s) (hgood s).1,
      fun s => (avoidsB_iff _ _).mp (hgood s).2, fun s => ?_⟩
    obtain ⟨_, _, _, _, hle0, hle1, hinc⟩ := hsplit s
    refine ⟨(leB_iff _ _ _ _).mp hle0, (leB_iff _ _ _ _).mp hle1, fun h => ?_⟩
    rw [← compatB_iff, hinc] at h
    exact Bool.false_ne_true h

lemma branch_of_incompatible {C : List FinGraph} (A B : RootedGraph 0) (hA : Avoids C A.graph)
    (hB : Avoids C B.graph) (h : ¬ A.Compatible C B) :
    HasInfiniteBranch {s | obsTree C s = true} := by
  set e : Entry := .inl (encodeR A, encodeR B) with he
  refine ⟨fun k => if k = 0 then Encodable.encode e else 0, fun m => ?_⟩
  cases m with
  | zero => rfl
  | succ m =>
    rw [map_range_succ_eq]
    have hp : pairB C (encodeR A, encodeR B) = true := by
      have hinc : compatB C 0 (encodeR A) (encodeR B) = false := by
        rw [← Bool.not_eq_true, compatB_iff _ _ (validB_encodeR A) (validB_encodeR B),
          rootedOf_encodeR, rootedOf_encodeR]
        exact h
      simp only [pairB, validB_encodeR, avoids_encodeR A hA, avoids_encodeR B hB, hinc,
        Bool.not_false, Bool.and_self]
    change (emptyForbiddenB C || _) = true
    rw [Bool.or_eq_true]
    refine Or.inr ?_
    simp only [↓reduceIte, Denumerable.ofNat_encode, he, entryB, hp, Bool.true_and,
      List.all_eq_true, List.mem_map]
    rintro z ⟨k, _, rfl⟩
    simp

lemma branch_of_splitting {C : List FinGraph} {n : ℕ} (hn : 1 ≤ n) (H : List Bool → RootedGraph n)
    (hav : ∀ s, Avoids C (H s).graph)
    (hH : ∀ s, (H s).LE (H (s ++ [false])) ∧ (H s).LE (H (s ++ [true])) ∧
      ¬ (H (s ++ [false])).Compatible C (H (s ++ [true]))) :
    HasInfiniteBranch {s | obsTree C s = true} := by
  set c : List Bool → RCode := fun s => encodeR (H s) with hc
  set L : ℕ → List RCode := fun k => (List.range (2 ^ k)).map fun i => c (wordOf k i) with hL
  set e : Entry := .inr (n, c []) with he
  set x : ℕ → ℕ := fun k => if k = 0 then Encodable.encode e else Encodable.encode (L k) with hx
  refine ⟨x, fun m => ?_⟩
  cases m with
  | zero => rfl
  | succ m =>
    rw [map_range_succ_eq]
    have hv : ∀ s, validB n (c s) = true := fun s => validB_encodeR _
    have hr : ∀ s, rootedOf (c s) (hv s) = H s := fun s => rootedOf_encodeR _ _
    have ha : ∀ s, avoidsB C (c s).1 = true := fun s => avoids_encodeR _ (hav s)
    have hchild : ∀ s, childB C n (c s) (c (s ++ [false])) (c (s ++ [true])) = true := by
      intro s
      have l0 : leB n (c s) (c (s ++ [false])) = true := by
        rw [leB_iff _ _ (hv _) (hv _), hr, hr]
        exact (hH s).1
      have l1 : leB n (c s) (c (s ++ [true])) = true := by
        rw [leB_iff _ _ (hv _) (hv _), hr, hr]
        exact (hH s).2.1
      have hinc : compatB C n (c (s ++ [false])) (c (s ++ [true])) = false := by
        rw [← Bool.not_eq_true, compatB_iff _ _ (hv _) (hv _), hr, hr]
        exact (hH s).2.2
      simp only [childB, hv, ha, l0, l1, hinc, Bool.not_false, Bool.and_self]
    have hlev : ∀ k ≤ m, (levelList (c []) ((List.range m).map fun k => x (k + 1))).getD k [] =
        L k := by
      intro k hk
      cases k with
      | zero => rfl
      | succ k =>
        have hkm : k < m := hk
        simp [levelList, hkm, hx, List.getD_eq_getElem?_getD]
    have hget : ∀ k i, i < 2 ^ k → (L k).getD i nilR = c (wordOf k i) := by
      intro k i hi
      simp [hL, hi, List.getD_eq_getElem?_getD]
    have hlevels : levelsB C n (c []) ((List.range m).map fun k => x (k + 1)) = true := by
      simp only [levelsB, List.all_eq_true, List.mem_range, List.length_map, List.length_range]
      intro k hk
      rw [hlev k hk.le, hlev (k + 1) hk]
      simp only [stepB, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
      refine ⟨by simp [hL], fun i hi => ?_⟩
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      rw [hget k i hi, hget (k + 1) (2 * i) (by omega), hget (k + 1) (2 * i + 1) (by omega),
        wordOf_even, wordOf_odd]
      exact hchild _
    have hentry : entryB C ((List.range m).map fun k => x (k + 1)) e = true := by
      simp only [he, entryB, decide_eq_true hn, hv, ha, hlevels, Bool.and_self]
    have h0 : x 0 = Encodable.encode e := rfl
    change (emptyForbiddenB C || _) = true
    rw [Bool.or_eq_true, h0, Denumerable.ofNat_encode]
    exact Or.inr hentry

theorem strongUniversal_iff_obsTree (C : List FinGraph) :
    HasStrongUniversal C ↔ ¬ HasInfiniteBranch {s | obsTree C s = true} := by
  by_cases hE : emptyForbiddenB C = true
  · have hbr : HasInfiniteBranch {s | obsTree C s = true} := by
      refine ⟨fun _ => 0, fun m => ?_⟩
      cases m with
      | zero => rfl
      | succ m =>
        rw [map_range_succ_eq]
        change (emptyForbiddenB C || _) = true
        rw [hE, Bool.true_or]
    refine iff_of_false ?_ (not_not_intro hbr)
    rintro ⟨U, K, _, hK, _⟩
    obtain ⟨F, hF, h0⟩ := List.any_eq_true.mp hE
    rw [beq_iff_eq] at h0
    have : IsEmpty (Fin F.1) := by
      rw [h0]
      infer_instance
    refine hK F hF ⟨⟨⟨isEmptyElim, fun {a} => isEmptyElim a⟩, fun a => isEmptyElim a⟩⟩
  · rw [Bool.not_eq_true] at hE
    have hC : ∃ (V : Type) (G : SimpleGraph V), Countable V ∧ Avoids C G := by
      refine ⟨Fin 0, ⊥, inferInstance, fun F hF ⟨f⟩ => ?_⟩
      have h0 : F.1 ≠ 0 := by
        intro h0
        have : emptyForbiddenB C = true := List.any_eq_true.mpr ⟨F, hF, by simp [h0]⟩
        rw [hE] at this
        exact Bool.false_ne_true this
      exact (f ⟨0, Nat.pos_of_ne_zero h0⟩).elim0
    rw [obstructions C hC]
    constructor
    · rintro ⟨h1, h2⟩
      exact no_branch_of_hasStrongUniversal hE h1 h2
    · intro hnb
      refine ⟨fun A B hA hB => ?_, fun n hn ⟨H, hav, hH⟩ => hnb (branch_of_splitting hn H hav hH)⟩
      by_contra h
      exact hnb (branch_of_incompatible A B hA hB h)

lemma primrec_edgeB {α : Type*} [Primcodable α] {F : α → FinGraph} {i j : α → ℕ}
    (hF : Primrec F) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun a => edgeB (F a) (i a) (j a) := by
  have hany : ∀ {u v : α → ℕ}, Primrec u → Primrec v →
      Primrec fun a => (F a).2.any fun e => e == (u a, v a) := fun hu hv =>
    primrec_list_any (Primrec.snd.comp hF)
      (Primrec.beq.comp Primrec.snd
        (Primrec.pair (hu.comp Primrec.fst) (hv.comp Primrec.fst))).to₂
  exact Primrec.and.comp (Primrec.not.comp (Primrec.beq.comp hi hj))
    (Primrec.or.comp (hany hi hj) (hany hj hi))

lemma primrec_injLists {α : Type*} [Primcodable α] {k m : α → ℕ} (hk : Primrec k)
    (hm : Primrec m) : Primrec fun a => injLists (k a) (m a) :=
  primrec_list_filter (primrec_allTuples.comp (Primrec.list_range.comp hm) hk)
    (primrec_isNodupNatB.comp Primrec.snd).to₂

lemma primrec_getD_nat {α : Type*} [Primcodable α] {l : α → List ℕ} {i : α → ℕ} (hl : Primrec l)
    (hi : Primrec i) : Primrec fun a => (l a).getD (i a) 0 :=
  (Primrec.list_getD 0).comp hl hi

lemma primrec_homB {α : Type*} [Primcodable α] {F G : α → FinGraph} {f : α → List ℕ}
    (hF : Primrec F) (hG : Primrec G) (hf : Primrec f) :
    Primrec fun a => homB (F a) (G a) (f a) := by
  have hr : Primrec fun a => List.range (F a).1 := Primrec.list_range.comp (Primrec.fst.comp hF)
  refine primrec_list_all hr (Primrec₂.mk (primrec_list_all (hr.comp Primrec.fst)
    (Primrec₂.mk ?_)))
  have ha : Primrec fun q : (α × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have hi : Primrec fun q : (α × ℕ) × ℕ => q.1.2 := Primrec.snd.comp Primrec.fst
  have hj : Primrec fun q : (α × ℕ) × ℕ => q.2 := Primrec.snd
  exact Primrec.or.comp (Primrec.not.comp (primrec_edgeB (hF.comp ha) hi hj))
    (primrec_edgeB (hG.comp ha) (primrec_getD_nat (hf.comp ha) hi)
      (primrec_getD_nat (hf.comp ha) hj))

lemma primrec_reflB {α : Type*} [Primcodable α] {F G : α → FinGraph} {f : α → List ℕ}
    (hF : Primrec F) (hG : Primrec G) (hf : Primrec f) :
    Primrec fun a => reflB (F a) (G a) (f a) := by
  have hr : Primrec fun a => List.range (F a).1 := Primrec.list_range.comp (Primrec.fst.comp hF)
  refine primrec_list_all hr (Primrec₂.mk (primrec_list_all (hr.comp Primrec.fst)
    (Primrec₂.mk ?_)))
  have ha : Primrec fun q : (α × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have hi : Primrec fun q : (α × ℕ) × ℕ => q.1.2 := Primrec.snd.comp Primrec.fst
  have hj : Primrec fun q : (α × ℕ) × ℕ => q.2 := Primrec.snd
  exact Primrec.or.comp
    (Primrec.not.comp (primrec_edgeB (hG.comp ha) (primrec_getD_nat (hf.comp ha) hi)
      (primrec_getD_nat (hf.comp ha) hj)))
    (primrec_edgeB (hF.comp ha) hi hj)

lemma primrec_indB {α : Type*} [Primcodable α] {F G : α → FinGraph} {f : α → List ℕ}
    (hF : Primrec F) (hG : Primrec G) (hf : Primrec f) :
    Primrec fun a => indB (F a) (G a) (f a) :=
  Primrec.and.comp (primrec_homB hF hG hf) (primrec_reflB hF hG hf)

lemma primrec_avoidsB {α : Type*} [Primcodable α] {C : α → List FinGraph} {G : α → FinGraph}
    (hC : Primrec C) (hG : Primrec G) : Primrec fun a => avoidsB (C a) (G a) := by
  refine primrec_list_all hC (Primrec₂.mk (Primrec.not.comp ?_))
  have hG' : Primrec fun q : α × FinGraph => G q.1 := hG.comp Primrec.fst
  exact primrec_list_any
    (primrec_injLists (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp hG'))
    (Primrec₂.mk (primrec_homB (Primrec.snd.comp Primrec.fst) (hG'.comp Primrec.fst)
      Primrec.snd))

lemma primrec_validB {α : Type*} [Primcodable α] {n : α → ℕ} {A : α → RCode} (hn : Primrec n)
    (hA : Primrec A) : Primrec fun a => validB (n a) (A a) := by
  have h2 : Primrec fun a => (A a).2 := Primrec.snd.comp hA
  exact Primrec.and.comp (Primrec.and.comp (primrec_isNodupNatB.comp h2)
    (Primrec.beq.comp (Primrec.list_length.comp h2) hn))
    (primrec_list_all h2 (Primrec₂.mk (Primrec.nat_lt.comp Primrec.snd
      (Primrec.fst.comp (Primrec.fst.comp (hA.comp Primrec.fst)))).decide))

lemma primrec_rootsEqB {α : Type*} [Primcodable α] {n : α → ℕ} {rA rB f g : α → List ℕ}
    (hn : Primrec n) (hA : Primrec rA) (hB : Primrec rB) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => rootsEqB (n a) (rA a) (rB a) (f a) (g a) := by
  refine primrec_list_all (Primrec.list_range.comp hn) (Primrec₂.mk ?_)
  exact Primrec.beq.comp
    (primrec_getD_nat (hf.comp Primrec.fst) (primrec_getD_nat (hA.comp Primrec.fst) Primrec.snd))
    (primrec_getD_nat (hg.comp Primrec.fst) (primrec_getD_nat (hB.comp Primrec.fst) Primrec.snd))

lemma primrec_rootsToB {α : Type*} [Primcodable α] {n : α → ℕ} {rA rB f : α → List ℕ}
    (hn : Primrec n) (hA : Primrec rA) (hB : Primrec rB) (hf : Primrec f) :
    Primrec fun a => rootsToB (n a) (rA a) (rB a) (f a) := by
  refine primrec_list_all (Primrec.list_range.comp hn) (Primrec₂.mk ?_)
  exact Primrec.beq.comp
    (primrec_getD_nat (hf.comp Primrec.fst) (primrec_getD_nat (hA.comp Primrec.fst) Primrec.snd))
    (primrec_getD_nat (hB.comp Primrec.fst) Primrec.snd)

lemma primrec_leB {α : Type*} [Primcodable α] {n : α → ℕ} {A B : α → RCode} (hn : Primrec n)
    (hA : Primrec A) (hB : Primrec B) : Primrec fun a => leB (n a) (A a) (B a) := by
  have hA1 : Primrec fun a => (A a).1 := Primrec.fst.comp hA
  have hB1 : Primrec fun a => (B a).1 := Primrec.fst.comp hB
  refine primrec_list_any (primrec_injLists (Primrec.fst.comp hA1) (Primrec.fst.comp hB1))
    (Primrec₂.mk (Primrec.and.comp ?_ ?_))
  · exact primrec_indB (hA1.comp Primrec.fst) (hB1.comp Primrec.fst) Primrec.snd
  · exact primrec_rootsToB (hn.comp Primrec.fst) (Primrec.snd.comp (hA.comp Primrec.fst))
      (Primrec.snd.comp (hB.comp Primrec.fst)) Primrec.snd

lemma primrec_subsB : Primrec subsB := by
  have h : Primrec₂ fun (_ : List (ℕ × ℕ)) (q : (ℕ × ℕ) × List (List (ℕ × ℕ))) =>
      q.2 ++ q.2.map (q.1 :: ·) := by
    have hx : Primrec fun q : List (ℕ × ℕ) × ((ℕ × ℕ) × List (List (ℕ × ℕ))) => q.2.1 :=
      Primrec.fst.comp Primrec.snd
    have hacc : Primrec fun q : List (ℕ × ℕ) × ((ℕ × ℕ) × List (List (ℕ × ℕ))) => q.2.2 :=
      Primrec.snd.comp Primrec.snd
    exact Primrec₂.mk (Primrec.list_append.comp hacc
      (Primrec.list_map hacc (Primrec₂.mk (Primrec.list_cons.comp (hx.comp Primrec.fst)
        Primrec.snd))))
  exact Primrec.list_foldr Primrec.id (Primrec.const ([[]] : List (List (ℕ × ℕ)))) h

lemma primrec_allPairs : Primrec allPairs := by
  have h : Primrec₂ fun (m i : ℕ) => (List.range m).map fun j => (i, j) := by
    have hr : Primrec fun q : ℕ × ℕ => List.range q.1 := Primrec.list_range.comp Primrec.fst
    have hp : Primrec₂ fun (q : ℕ × ℕ) (j : ℕ) => (q.2, j) :=
      Primrec₂.mk (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
    exact Primrec₂.mk (Primrec.list_map hr hp)
  exact Primrec.list_flatMap Primrec.list_range h

lemma primrec_hostB {α : Type*} [Primcodable α] {C : α → List FinGraph} {n : α → ℕ}
    {A B : α → RCode} {H : α → FinGraph} (hC : Primrec C) (hn : Primrec n) (hA : Primrec A)
    (hB : Primrec B) (hH : Primrec H) :
    Primrec fun a => hostB (C a) (n a) (A a) (B a) (H a) := by
  have hA1 : Primrec fun a => (A a).1 := Primrec.fst.comp hA
  have hB1 : Primrec fun a => (B a).1 := Primrec.fst.comp hB
  have hH1 : Primrec fun a => (H a).1 := Primrec.fst.comp hH
  refine Primrec.and.comp (primrec_avoidsB hC hH)
    (primrec_list_any (primrec_injLists (Primrec.fst.comp hA1) hH1)
      (Primrec₂.mk (Primrec.and.comp
        (primrec_indB (hA1.comp Primrec.fst) (hH.comp Primrec.fst) Primrec.snd) ?_)))
  refine primrec_list_any
    (primrec_injLists (Primrec.fst.comp (hB1.comp Primrec.fst)) (hH1.comp Primrec.fst))
    (Primrec₂.mk (Primrec.and.comp ?_ ?_))
  · exact primrec_indB (hB1.comp (Primrec.fst.comp Primrec.fst))
      (hH.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  · exact primrec_rootsEqB (hn.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp (hA.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp (hB.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp Primrec.fst) Primrec.snd

lemma primrec_compatB {α : Type*} [Primcodable α] {C : α → List FinGraph} {n : α → ℕ}
    {A B : α → RCode} (hC : Primrec C) (hn : Primrec n) (hA : Primrec A) (hB : Primrec B) :
    Primrec fun a => compatB (C a) (n a) (A a) (B a) := by
  have hr : Primrec fun a => List.range ((A a).1.1 + (B a).1.1 + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp (Primrec.nat_add.comp
      (Primrec.fst.comp (Primrec.fst.comp hA)) (Primrec.fst.comp (Primrec.fst.comp hB))))
  refine primrec_list_any hr (Primrec₂.mk (primrec_list_any
    (primrec_subsB.comp (primrec_allPairs.comp Primrec.snd)) (Primrec₂.mk ?_)))
  have ha : Primrec fun q : (α × ℕ) × List (ℕ × ℕ) => q.1.1 := Primrec.fst.comp Primrec.fst
  exact primrec_hostB (hC.comp ha) (hn.comp ha) (hA.comp ha) (hB.comp ha)
    (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)

lemma primrec_childB {α : Type*} [Primcodable α] {C : α → List FinGraph} {n : α → ℕ}
    {P Q R : α → RCode} (hC : Primrec C) (hn : Primrec n) (hP : Primrec P) (hQ : Primrec Q)
    (hR : Primrec R) : Primrec fun a => childB (C a) (n a) (P a) (Q a) (R a) :=
  Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (primrec_validB hn hQ) (primrec_avoidsB hC (Primrec.fst.comp hQ)))
    (primrec_validB hn hR)) (primrec_avoidsB hC (Primrec.fst.comp hR)))
    (primrec_leB hn hP hQ)) (primrec_leB hn hP hR))
    (Primrec.not.comp (primrec_compatB hC hn hQ hR))

lemma primrec_stepB {α : Type*} [Primcodable α] {C : α → List FinGraph} {n k : α → ℕ}
    {prev next : α → List RCode} (hC : Primrec C) (hn : Primrec n) (hk : Primrec k)
    (hp : Primrec prev) (hq : Primrec next) :
    Primrec fun a => stepB (C a) (n a) (k a) (prev a) (next a) := by
  have hpow : ∀ {e : α → ℕ}, Primrec e → Primrec fun a => 2 ^ e a := fun he =>
    primrec_nat_pow.comp (Primrec.const 2) he
  refine Primrec.and.comp
    (Primrec.beq.comp (Primrec.list_length.comp hq) (hpow (Primrec.succ.comp hk)))
    (primrec_list_all (Primrec.list_range.comp (hpow hk)) (Primrec₂.mk ?_))
  have h2 : Primrec fun q : α × ℕ => 2 * q.2 :=
    Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
  exact primrec_childB (hC.comp Primrec.fst) (hn.comp Primrec.fst)
    ((Primrec.list_getD nilR).comp (hp.comp Primrec.fst) Primrec.snd)
    ((Primrec.list_getD nilR).comp (hq.comp Primrec.fst) h2)
    ((Primrec.list_getD nilR).comp (hq.comp Primrec.fst) (Primrec.succ.comp h2))

lemma primrec_levelList {α : Type*} [Primcodable α] {H : α → RCode} {rest : α → List ℕ}
    (hH : Primrec H) (hr : Primrec rest) : Primrec fun a => levelList (H a) (rest a) :=
  Primrec.list_cons.comp (Primrec.list_cons.comp hH (Primrec.const []))
    (Primrec.list_map hr
      (Primrec₂.mk ((Primrec.ofNat (List RCode)).comp Primrec.snd)))

lemma primrec_levelsB {α : Type*} [Primcodable α] {C : α → List FinGraph} {n : α → ℕ}
    {H : α → RCode} {rest : α → List ℕ} (hC : Primrec C) (hn : Primrec n) (hH : Primrec H)
    (hr : Primrec rest) : Primrec fun a => levelsB (C a) (n a) (H a) (rest a) := by
  refine primrec_list_all (Primrec.list_range.comp (Primrec.list_length.comp hr)) (Primrec₂.mk ?_)
  have hL : Primrec fun q : α × ℕ => levelList (H q.1) (rest q.1) :=
    (primrec_levelList hH hr).comp Primrec.fst
  exact primrec_stepB (hC.comp Primrec.fst) (hn.comp Primrec.fst) Primrec.snd
    ((Primrec.list_getD []).comp hL Primrec.snd)
    ((Primrec.list_getD []).comp hL (Primrec.succ.comp Primrec.snd))

lemma primrec_pairB {α : Type*} [Primcodable α] {C : α → List FinGraph} {p : α → RCode × RCode}
    (hC : Primrec C) (hp : Primrec p) : Primrec fun a => pairB (C a) (p a) := by
  have h1 : Primrec fun a => (p a).1 := Primrec.fst.comp hp
  have h2 : Primrec fun a => (p a).2 := Primrec.snd.comp hp
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (primrec_validB (Primrec.const 0) h1) (primrec_validB (Primrec.const 0) h2))
    (primrec_avoidsB hC (Primrec.fst.comp h1))) (primrec_avoidsB hC (Primrec.fst.comp h2)))
    (Primrec.not.comp (primrec_compatB hC (Primrec.const 0) h1 h2))

lemma primrec_entryB {α : Type*} [Primcodable α] {C : α → List FinGraph} {rest : α → List ℕ}
    {e : α → Entry} (hC : Primrec C) (hr : Primrec rest) (he : Primrec e) :
    Primrec fun a => entryB (C a) (rest a) (e a) := by
  have hl : Primrec₂ fun (a : α) (p : RCode × RCode) =>
      pairB (C a) p && (rest a).all (fun x => x == 0) :=
    Primrec₂.mk (Primrec.and.comp (primrec_pairB (hC.comp Primrec.fst) Primrec.snd)
      (primrec_list_all (hr.comp Primrec.fst)
        (Primrec₂.mk (Primrec.beq.comp Primrec.snd (Primrec.const 0)))))
  have hq : Primrec₂ fun (a : α) (q : ℕ × RCode) =>
      decide (1 ≤ q.1) && validB q.1 q.2 && avoidsB (C a) q.2.1 &&
        levelsB (C a) q.1 q.2 (rest a) := by
    have h1 : Primrec fun r : α × (ℕ × RCode) => r.2.1 := Primrec.fst.comp Primrec.snd
    have h2 : Primrec fun r : α × (ℕ × RCode) => r.2.2 := Primrec.snd.comp Primrec.snd
    exact Primrec₂.mk (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (Primrec.nat_le.comp (Primrec.const 1) h1).decide (primrec_validB h1 h2))
      (primrec_avoidsB (hC.comp Primrec.fst) (Primrec.fst.comp h2)))
      (primrec_levelsB (hC.comp Primrec.fst) h1 h2 (hr.comp Primrec.fst)))
  refine (Primrec.sumCasesOn he hl hq).of_eq fun a => ?_
  cases e a <;> rfl

lemma primrec_emptyForbiddenB : Primrec emptyForbiddenB :=
  primrec_list_any Primrec.id
    (Primrec₂.mk (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0)))

lemma primrec_obsTree : Primrec₂ obsTree := by
  have hcons : Primrec₂ fun (p : List FinGraph × List ℕ) (q : ℕ × List ℕ) =>
      emptyForbiddenB p.1 || entryB p.1 q.2 (Denumerable.ofNat Entry q.1) := by
    refine Primrec₂.mk (Primrec.or.comp
      (primrec_emptyForbiddenB.comp (Primrec.fst.comp Primrec.fst)) ?_)
    exact primrec_entryB (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
      ((Primrec.ofNat Entry).comp (Primrec.fst.comp Primrec.snd))
  refine Primrec₂.mk ((Primrec.list_casesOn Primrec.snd (Primrec.const true) hcons).of_eq
    fun p => ?_)
  obtain ⟨C, s⟩ := p
  cases s <;> rfl

def reachList (F : FinGraph) : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => reachList F k ++
      (List.range F.1).filter fun v => (reachList F k).any fun u => edgeB F u v

def connectedB (F : FinGraph) : Bool :=
  decide (0 < F.1) && (List.range F.1).all fun v => (reachList F F.1).any fun u => u == v

lemma reachList_mono (F : FinGraph) {k l : ℕ} (h : k ≤ l) : reachList F k ⊆ reachList F l := by
  induction h with
  | refl => exact fun _ h => h
  | step _ ih => exact fun x hx => List.mem_append_left _ (ih hx)

lemma reachable_of_mem_reachList (F : FinGraph) (h0 : 0 < F.1) (k v : ℕ) (hv : v ∈ reachList F k) :
    ∃ h : v < F.1, F.graph.Reachable ⟨0, h0⟩ ⟨v, h⟩ := by
  induction k generalizing v with
  | zero =>
    obtain rfl : v = 0 := by simpa [reachList] using hv
    exact ⟨h0, Reachable.refl _⟩
  | succ k ih =>
    rw [reachList, List.mem_append, List.mem_filter, List.mem_range, List.any_eq_true] at hv
    rcases hv with hv | ⟨hv, u, hu, he⟩
    · exact ih v hv
    · obtain ⟨hu', hr⟩ := ih u hu
      have ha : F.graph.Adj ⟨u, hu'⟩ ⟨v, hv⟩ := (edgeB_iff F ⟨u, hu'⟩ ⟨v, hv⟩).mp he
      exact ⟨hv, hr.trans ha.reachable⟩

lemma mem_reachList_of_walk (F : FinGraph) {u v : Fin F.1} (w : F.graph.Walk u v) (k : ℕ)
    (hu : u.val ∈ reachList F k) : v.val ∈ reachList F (k + w.length) := by
  induction w generalizing k with
  | nil => simpa using hu
  | @cons a b d h w ih =>
    have hb : b.val ∈ reachList F (k + 1) := by
      rw [reachList, List.mem_append, List.mem_filter, List.mem_range, List.any_eq_true]
      exact Or.inr ⟨b.2, a.val, hu, (edgeB_iff F a b).mpr h⟩
    have := ih (k + 1) hb
    rwa [Walk.length_cons, ← Nat.add_assoc, Nat.add_right_comm]

lemma connectedB_iff (F : FinGraph) : connectedB F = true ↔ F.Connected := by
  simp only [connectedB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.any_eq_true, beq_iff_eq, exists_eq_right]
  constructor
  · rintro ⟨h0, h⟩
    have hr : ∀ v : Fin F.1, F.graph.Reachable ⟨0, h0⟩ v := fun v =>
      (reachable_of_mem_reachList F h0 F.1 v.val (h v.val v.2)).2
    have : Nonempty (Fin F.1) := ⟨⟨0, h0⟩⟩
    exact ⟨fun a b => (hr a).symm.trans (hr b)⟩
  · intro h
    have h0 : 0 < F.1 := by
      obtain ⟨v⟩ := h.nonempty
      exact Fin.pos v
    refine ⟨h0, fun v hv => ?_⟩
    obtain ⟨w, hw⟩ := (h.preconnected ⟨0, h0⟩ ⟨v, hv⟩).exists_isPath
    have hlen := hw.length_lt
    rw [Fintype.card_fin] at hlen
    have hmem := mem_reachList_of_walk F w 0 (by simp [reachList])
    rw [Nat.zero_add] at hmem
    exact reachList_mono F hlen.le hmem

lemma primrec_reachList : Primrec₂ reachList := by
  have h : ∀ F k, reachList F k = Nat.rec (motive := fun _ => List ℕ) [0]
      (fun _ prev => prev ++ (List.range F.1).filter fun v => prev.any fun u => edgeB F u v) k := by
    intro F k
    induction k with
    | zero => rfl
    | succ k ih => rw [reachList, ih]
  refine Primrec₂.of_eq ?_ fun F k => (h F k).symm
  refine Primrec.nat_rec (f := fun _ : FinGraph => [0]) (g := fun F r =>
    r.2 ++ (List.range F.1).filter fun v => r.2.any fun u => edgeB F u v)
    (Primrec.const [0]) (Primrec₂.mk ?_)
  have hprev : Primrec fun q : FinGraph × (ℕ × List ℕ) => q.2.2 := Primrec.snd.comp Primrec.snd
  refine Primrec.list_append.comp hprev (primrec_list_filter
    (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
    (Primrec₂.mk (primrec_list_any (hprev.comp Primrec.fst) (Primrec₂.mk ?_))))
  exact primrec_edgeB (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
    (Primrec.snd.comp Primrec.fst)

lemma primrec_connectedB : Primrec connectedB := by
  have h0 : Primrec fun F : FinGraph => decide (0 < F.1) :=
    (Primrec.nat_lt.comp (Primrec.const 0) Primrec.fst).decide
  refine Primrec.and.comp h0 (primrec_list_all (Primrec.list_range.comp Primrec.fst)
    (Primrec₂.mk (primrec_list_any (primrec_reachList.comp Primrec.fst
      (Primrec.fst.comp Primrec.fst)) (Primrec₂.mk ?_))))
  exact Primrec.beq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)

end CherlinShelah
