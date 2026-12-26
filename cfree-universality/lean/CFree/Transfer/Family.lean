module

public import CFree.Theorem2.CliqueEncoding
public import CFree.Statement.Defs
public import CFree.Statement.Relational

@[expose] public section

namespace CFree.Transfer

open CherlinShelah

def arityMax (L : List ℕ) : ℕ := L.foldr max 0

def outBound (L : List ℕ) : ℕ :=
  10 * (arityMax L + L.length + 1) * (arityMax L + L.length + 1)

def size (L : List ℕ) : ℕ := outBound L + 2

def wt (L : List ℕ) (j k : ℕ) : ℕ :=
  if k < L.getD j 0 - 2 then k + 1
  else if k = L.getD j 0 - 2 then L.getD j 0 + j
  else outBound L - ((L.getD j 0 - 2) * (L.getD j 0 - 1) / 2 + (L.getD j 0 + j))

def pre (L : List ℕ) (j k : ℕ) : ℕ := ((List.range k).map (wt L j)).sum

def pairsBelow (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun a => (List.range a).map fun b => (b, a)

def cliqueEdges (s m : ℕ) : List (ℕ × ℕ) :=
  (pairsBelow m).map fun p => (s + p.1, s + p.2)

def crossPairs (s m t n : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun a => (List.range n).map fun b => (s + a, t + b)

def meet (m : ℕ) : RawDiagram :=
  (2 * m - 1, cliqueEdges 0 m ++ cliqueEdges (m - 1) m, crossPairs 0 1 (m - 1) m)

def joined (m : ℕ) : RawDiagram :=
  (2 * m, cliqueEdges 0 m ++ cliqueEdges m m ++ [(0, m)], crossPairs 0 m m m)

def fork (m : ℕ) : RawDiagram :=
  (m + 2, cliqueEdges 0 m ++ [(0, m), (0, m + 1)], (m, m + 1) :: crossPairs m 2 0 m)

def crowd (m : ℕ) : RawDiagram :=
  (m + (m - 1), cliqueEdges 0 m ++ (List.range (m - 1)).map (fun i => (i, m + i)),
    crossPairs m (m - 1) 0 m)

def adjTails (m : ℕ) : RawDiagram :=
  (2 * m + 2,
    cliqueEdges 0 m ++ cliqueEdges m m ++
      [(0, 2 * m), (m, 2 * m + 1), (2 * m, 2 * m + 1)],
    crossPairs (2 * m) 1 0 m ++ crossPairs (2 * m + 1) 1 m m)

def pathTails (m : ℕ) : RawDiagram :=
  (2 * m + 3,
    cliqueEdges 0 m ++ cliqueEdges m m ++
      [(0, 2 * m), (m, 2 * m + 1), (2 * m, 2 * m + 2), (2 * m + 1, 2 * m + 2)],
    (2 * m, 2 * m + 1) :: (crossPairs (2 * m) 1 0 m ++ crossPairs (2 * m + 1) 1 m m))

def isFact (L : List ℕ) (n : ℕ) (f : ℕ × List ℕ) : Bool :=
  decide (f.1 < L.length) && (f.2.length == L.getD f.1 0) &&
    listAll (fun i => f.2.idxOf (listGetDNat f.2 i) == i) (List.range f.2.length) &&
    listAll (fun x => decide (x < n)) f.2

def facts (L : List ℕ) (A : FinStructure) : List (ℕ × List ℕ) :=
  (A.2.flatMap fun f => bif isFact L A.1 f then [f] else []).dedup

def spokes (L : List ℕ) (s : ℕ) (f : ℕ × List ℕ) : List (ℕ × ℕ) :=
  (List.range (L.getD f.1 0)).flatMap fun k =>
    (List.range (wt L f.1 k)).map fun t => (s + pre L f.1 k + t, listGetDNat f.2 k)

def patternEdges (L : List ℕ) (n : ℕ) (fs : List (ℕ × List ℕ)) : List (ℕ × ℕ) :=
  (List.range fs.length).flatMap fun i =>
    cliqueEdges (n + i * size L) (size L) ++ spokes L (n + i * size L) (fs.getD i (0, []))

def patternNeqs (L : List ℕ) (n : ℕ) (fs : List (ℕ × List ℕ)) : List (ℕ × ℕ) :=
  pairsBelow n ++
    (List.range fs.length).flatMap fun i => crossPairs (n + i * size L) (size L) 0 n

def pattern (L : List ℕ) (A : FinStructure) : RawDiagram :=
  (A.1 + (facts L A).length * size L, patternEdges L A.1 (facts L A),
    patternNeqs L A.1 (facts L A))

def diagrams (x : List ℕ × List FinStructure) : List RawDiagram :=
  [meet (size x.1), joined (size x.1), fork (size x.1), crowd (size x.1),
    adjTails (size x.1), pathTails (size x.1)] ++ x.2.map (pattern x.1)

def bound (x : List ℕ × List FinStructure) : ℕ :=
  (x.2.map fun A => A.1 + (facts x.1 A).length * size x.1).foldr max (2 * size x.1 + 3)

def subsets (l : List (ℕ × ℕ)) : List (List (ℕ × ℕ)) :=
  l.foldr (fun a acc => acc ++ acc.map fun s => a :: s) [[]]

def hasPair (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  listAny (fun e => e.1 == u && e.2 == v) E

def expand (k : ℕ) (E : List (ℕ × ℕ)) (S : List ℕ) : List ℕ :=
  (List.range k).flatMap fun v =>
    bif listAny (fun u => u == v) S || listAny (fun u => hasPair E u v || hasPair E v u) S then
      [v]
    else []

def reached (k : ℕ) (E : List (ℕ × ℕ)) (n : ℕ) : List ℕ :=
  (List.range n).foldl (fun S _ => expand k E S) [0]

def isConnected (k : ℕ) (E : List (ℕ × ℕ)) : Bool :=
  decide (0 < k) && listAll (fun v => listAny (fun u => u == v) (reached k E k)) (List.range k)

def realizesB (D : RawDiagram) (E : List (ℕ × ℕ)) (f : List ℕ) : Bool :=
  listAll (fun e => (hasPair E (listGetDNat f e.1) (listGetDNat f e.2) ||
      hasPair E (listGetDNat f e.2) (listGetDNat f e.1)) &&
      !(listGetDNat f e.1 == listGetDNat f e.2)) D.2.1 &&
    listAll (fun p => !(listGetDNat f p.1 == listGetDNat f p.2)) D.2.2

def violates (x : List ℕ × List FinStructure) (k : ℕ) (E : List (ℕ × ℕ)) : Bool :=
  listAny (fun D => listAny (fun f => realizesB D E f) (allLists k D.1)) (diagrams x)

def family (x : List ℕ × List FinStructure) : List CherlinShelah.FinGraph :=
  (List.range (bound x + 1)).flatMap fun k =>
    (subsets (pairsBelow k)).flatMap fun E =>
      bif isConnected k E && violates x k E then [(k, E)] else []

lemma primrec_outBound : Primrec outBound := by
  have h1 : Primrec arityMax :=
    Primrec.list_foldr Primrec.id (Primrec.const 0)
      (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂
  have h2 : Primrec fun L : List ℕ => arityMax L + L.length + 1 :=
    Primrec.succ.comp (Primrec.nat_add.comp h1 Primrec.list_length)
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 10) h2) h2

lemma primrec_size : Primrec size :=
  Primrec.nat_add.comp primrec_outBound (Primrec.const 2)

section Primrec

variable {α : Type*} [Primcodable α]

lemma primrec_wt {L : α → List ℕ} {j k : α → ℕ} (hL : Primrec L) (hj : Primrec j)
    (hk : Primrec k) : Primrec fun a => wt (L a) (j a) (k a) := by
  have hr : Primrec fun a => (L a).getD (j a) 0 := (Primrec.list_getD 0).comp hL hj
  have hr2 : Primrec fun a => (L a).getD (j a) 0 - 2 :=
    Primrec.nat_sub.comp hr (Primrec.const 2)
  have hr1 : Primrec fun a => (L a).getD (j a) 0 - 1 :=
    Primrec.nat_sub.comp hr (Primrec.const 1)
  have hrj : Primrec fun a => (L a).getD (j a) 0 + j a := Primrec.nat_add.comp hr hj
  refine Primrec.ite (Primrec.nat_lt.comp hk hr2) (Primrec.succ.comp hk) ?_
  refine Primrec.ite (Primrec.eq.comp hk hr2) hrj ?_
  exact Primrec.nat_sub.comp (primrec_outBound.comp hL)
    (Primrec.nat_add.comp
      (Primrec.nat_div.comp (Primrec.nat_mul.comp hr2 hr1) (Primrec.const 2)) hrj)

lemma primrec_pre {L : α → List ℕ} {j k : α → ℕ} (hL : Primrec L) (hj : Primrec j)
    (hk : Primrec k) : Primrec fun a => pre (L a) (j a) (k a) := by
  have hm : Primrec fun a => (List.range (k a)).map (wt (L a) (j a)) :=
    Primrec.list_map (Primrec.list_range.comp hk)
      (primrec_wt (hL.comp Primrec.fst) (hj.comp Primrec.fst) Primrec.snd).to₂
  exact Primrec.list_foldr hm (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂

lemma primrec_pairsBelow {n : α → ℕ} (hn : Primrec n) :
    Primrec fun a => pairsBelow (n a) := by
  refine Primrec.list_flatMap (Primrec.list_range.comp hn) ?_
  exact (Primrec.list_map (Primrec.list_range.comp Primrec.snd)
    (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂

lemma primrec_cliqueEdges {s m : α → ℕ} (hs : Primrec s) (hm : Primrec m) :
    Primrec fun a => cliqueEdges (s a) (m a) := by
  refine Primrec.list_map (primrec_pairsBelow hm) ?_
  exact (Primrec.pair
    (Primrec.nat_add.comp (hs.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (Primrec.nat_add.comp (hs.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂

lemma primrec_crossPairs {s m t n : α → ℕ} (hs : Primrec s) (hm : Primrec m)
    (ht : Primrec t) (hn : Primrec n) :
    Primrec fun a => crossPairs (s a) (m a) (t a) (n a) := by
  refine Primrec.list_flatMap (Primrec.list_range.comp hm) ?_
  unfold Primrec₂
  refine Primrec.list_map (Primrec.list_range.comp (hn.comp Primrec.fst)) ?_
  exact (Primrec.pair
    (Primrec.nat_add.comp (hs.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst))
    (Primrec.nat_add.comp (ht.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)).to₂

lemma primrec_isFact {L : α → List ℕ} {n : α → ℕ} {f : α → ℕ × List ℕ} (hL : Primrec L)
    (hn : Primrec n) (hf : Primrec f) : Primrec fun a => isFact (L a) (n a) (f a) := by
  have h1 : Primrec fun a => (f a).1 := Primrec.fst.comp hf
  have h2 : Primrec fun a => (f a).2 := Primrec.snd.comp hf
  have ha : Primrec fun a => decide ((f a).1 < (L a).length) :=
    (Primrec.nat_lt.comp h1 (Primrec.list_length.comp hL)).decide
  have hb : Primrec fun a => (f a).2.length == (L a).getD (f a).1 0 :=
    Primrec.beq.comp (Primrec.list_length.comp h2) ((Primrec.list_getD 0).comp hL h1)
  have hc : Primrec fun a =>
      listAll (fun i => (f a).2.idxOf (listGetDNat (f a).2 i) == i)
        (List.range (f a).2.length) := by
    refine primrec_listAll (Primrec.list_range.comp (Primrec.list_length.comp h2)) ?_
    exact (Primrec.beq.comp
      (Primrec.list_idxOf.comp
        (primrec_listGetDNat.comp (h2.comp Primrec.fst) Primrec.snd)
        (h2.comp Primrec.fst))
      Primrec.snd).to₂
  have hd : Primrec fun a => listAll (fun x => decide (x < n a)) (f a).2 := by
    refine primrec_listAll h2 ?_
    exact ((Primrec.nat_lt.comp Primrec.snd (hn.comp Primrec.fst)).decide).to₂
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp ha hb) hc) hd

lemma dedup_eq_foldr (l : List (ℕ × List ℕ)) :
    l.dedup = l.foldr
      (fun a acc => bif listAny (fun b => decide (b = a)) acc then acc else a :: acc) [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h : listAny (fun b => decide (b = a)) l.dedup = decide (a ∈ l.dedup) := by
      apply Bool.eq_iff_iff.mpr
      simp [listAny_eq_true]
    rw [List.foldr_cons, ← ih, h]
    by_cases ha : a ∈ l.dedup
    · rw [decide_eq_true ha, Bool.cond_true, List.dedup_cons_of_mem (List.mem_dedup.mp ha)]
    · rw [decide_eq_false ha, Bool.cond_false,
        List.dedup_cons_of_notMem (mt List.mem_dedup.mpr ha)]

lemma primrec_facts {L : α → List ℕ} {A : α → FinStructure} (hL : Primrec L)
    (hA : Primrec A) : Primrec fun a => facts (L a) (A a) := by
  have h1 : Primrec fun a =>
      (A a).2.flatMap fun f => bif isFact (L a) (A a).1 f then [f] else [] := by
    refine Primrec.list_flatMap (Primrec.snd.comp hA) ?_
    exact (Primrec.cond
      (primrec_isFact (hL.comp Primrec.fst) (Primrec.fst.comp (hA.comp Primrec.fst))
        Primrec.snd)
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
      (Primrec.const [])).to₂
  simp only [facts, dedup_eq_foldr]
  refine Primrec.list_foldr
    (h := fun _ p => bif listAny (fun b => decide (b = p.1)) p.2 then p.2 else p.1 :: p.2)
    h1 (Primrec.const ([] : List (ℕ × List ℕ))) ?_
  unfold Primrec₂
  have ha : Primrec fun q : α × ((ℕ × List ℕ) × List (ℕ × List ℕ)) => q.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hacc : Primrec fun q : α × ((ℕ × List ℕ) × List (ℕ × List ℕ)) => q.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hmem : Primrec fun q : α × ((ℕ × List ℕ) × List (ℕ × List ℕ)) =>
      listAny (fun b => decide (b = q.2.1)) q.2.2 := by
    refine primrec_listAny hacc ?_
    exact ((Primrec.eq.comp Primrec.snd (ha.comp Primrec.fst)).decide).to₂
  exact Primrec.cond hmem hacc (Primrec.list_cons.comp ha hacc)

lemma primrec_spokes {L : α → List ℕ} {s : α → ℕ} {f : α → ℕ × List ℕ} (hL : Primrec L)
    (hs : Primrec s) (hf : Primrec f) : Primrec fun a => spokes (L a) (s a) (f a) := by
  have h1 : Primrec fun a => (f a).1 := Primrec.fst.comp hf
  have h2 : Primrec fun a => (f a).2 := Primrec.snd.comp hf
  refine Primrec.list_flatMap
    (Primrec.list_range.comp ((Primrec.list_getD 0).comp hL h1)) ?_
  unfold Primrec₂
  refine Primrec.list_map (Primrec.list_range.comp
    (primrec_wt (hL.comp Primrec.fst) (h1.comp Primrec.fst) Primrec.snd)) ?_
  have e : Primrec fun q : (α × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have ek : Primrec fun q : (α × ℕ) × ℕ => q.1.2 := Primrec.snd.comp Primrec.fst
  exact (Primrec.pair
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (hs.comp e) (primrec_pre (hL.comp e) (h1.comp e) ek))
      Primrec.snd)
    (primrec_listGetDNat.comp (h2.comp e) ek)).to₂

lemma primrec_patternEdges {L : α → List ℕ} {n : α → ℕ} {fs : α → List (ℕ × List ℕ)}
    (hL : Primrec L) (hn : Primrec n) (hfs : Primrec fs) :
    Primrec fun a => patternEdges (L a) (n a) (fs a) := by
  refine Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.list_length.comp hfs)) ?_
  have hsz : Primrec fun q : α × ℕ => size (L q.1) :=
    primrec_size.comp (hL.comp Primrec.fst)
  have hs : Primrec fun q : α × ℕ => n q.1 + q.2 * size (L q.1) :=
    Primrec.nat_add.comp (hn.comp Primrec.fst) (Primrec.nat_mul.comp Primrec.snd hsz)
  exact (Primrec.list_append.comp (primrec_cliqueEdges hs hsz)
    (primrec_spokes (hL.comp Primrec.fst) hs
      ((Primrec.list_getD (0, [])).comp (hfs.comp Primrec.fst) Primrec.snd))).to₂

lemma primrec_patternNeqs {L : α → List ℕ} {n : α → ℕ} {fs : α → List (ℕ × List ℕ)}
    (hL : Primrec L) (hn : Primrec n) (hfs : Primrec fs) :
    Primrec fun a => patternNeqs (L a) (n a) (fs a) := by
  refine Primrec.list_append.comp (primrec_pairsBelow hn) ?_
  refine Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.list_length.comp hfs)) ?_
  have hsz : Primrec fun q : α × ℕ => size (L q.1) :=
    primrec_size.comp (hL.comp Primrec.fst)
  have hs : Primrec fun q : α × ℕ => n q.1 + q.2 * size (L q.1) :=
    Primrec.nat_add.comp (hn.comp Primrec.fst) (Primrec.nat_mul.comp Primrec.snd hsz)
  exact (primrec_crossPairs hs hsz (Primrec.const 0) (hn.comp Primrec.fst)).to₂

lemma primrec_pattern {L : α → List ℕ} {A : α → FinStructure} (hL : Primrec L)
    (hA : Primrec A) : Primrec fun a => pattern (L a) (A a) := by
  have hn : Primrec fun a => (A a).1 := Primrec.fst.comp hA
  have hfs := primrec_facts hL hA
  exact Primrec.pair
    (Primrec.nat_add.comp hn
      (Primrec.nat_mul.comp (Primrec.list_length.comp hfs) (primrec_size.comp hL)))
    (Primrec.pair (primrec_patternEdges hL hn hfs) (primrec_patternNeqs hL hn hfs))

end Primrec

lemma primrec_meet : Primrec meet := by
  have h2 : Primrec fun m : ℕ => 2 * m := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  have h1 : Primrec fun m : ℕ => m - 1 := Primrec.nat_sub.comp Primrec.id (Primrec.const 1)
  exact Primrec.pair (Primrec.nat_sub.comp h2 (Primrec.const 1))
    (Primrec.pair
      (Primrec.list_append.comp (primrec_cliqueEdges (Primrec.const 0) Primrec.id)
        (primrec_cliqueEdges h1 Primrec.id))
      (primrec_crossPairs (Primrec.const 0) (Primrec.const 1) h1 Primrec.id))

lemma primrec_joined : Primrec joined := by
  have h2 : Primrec fun m : ℕ => 2 * m := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  exact Primrec.pair h2
    (Primrec.pair
      (Primrec.list_append.comp
        (Primrec.list_append.comp (primrec_cliqueEdges (Primrec.const 0) Primrec.id)
          (primrec_cliqueEdges Primrec.id Primrec.id))
        (Primrec.list_cons.comp (Primrec.pair (Primrec.const 0) Primrec.id)
          (Primrec.const [])))
      (primrec_crossPairs (Primrec.const 0) Primrec.id Primrec.id Primrec.id))

lemma primrec_fork : Primrec fork := by
  have h1 : Primrec fun m : ℕ => m + 1 := Primrec.succ
  have h2 : Primrec fun m : ℕ => m + 2 := Primrec.nat_add.comp Primrec.id (Primrec.const 2)
  exact Primrec.pair h2
    (Primrec.pair
      (Primrec.list_append.comp (primrec_cliqueEdges (Primrec.const 0) Primrec.id)
        (Primrec.list_cons.comp (Primrec.pair (Primrec.const 0) Primrec.id)
          (Primrec.list_cons.comp (Primrec.pair (Primrec.const 0) h1) (Primrec.const []))))
      (Primrec.list_cons.comp (Primrec.pair Primrec.id h1)
        (primrec_crossPairs Primrec.id (Primrec.const 2) (Primrec.const 0) Primrec.id)))

lemma primrec_crowd : Primrec crowd := by
  have h1 : Primrec fun m : ℕ => m - 1 := Primrec.nat_sub.comp Primrec.id (Primrec.const 1)
  refine Primrec.pair (Primrec.nat_add.comp Primrec.id h1) (Primrec.pair ?_
    (primrec_crossPairs Primrec.id h1 (Primrec.const 0) Primrec.id))
  refine Primrec.list_append.comp (primrec_cliqueEdges (Primrec.const 0) Primrec.id) ?_
  exact Primrec.list_map (Primrec.list_range.comp h1)
    (Primrec.pair Primrec.snd (Primrec.nat_add.comp Primrec.fst Primrec.snd)).to₂

lemma primrec_adjTails : Primrec adjTails := by
  have h2 : Primrec fun m : ℕ => 2 * m := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  have h21 : Primrec fun m : ℕ => 2 * m + 1 := Primrec.succ.comp h2
  have h22 : Primrec fun m : ℕ => 2 * m + 2 := Primrec.succ.comp h21
  refine Primrec.pair h22 (Primrec.pair ?_
    (Primrec.list_append.comp
      (primrec_crossPairs h2 (Primrec.const 1) (Primrec.const 0) Primrec.id)
      (primrec_crossPairs h21 (Primrec.const 1) Primrec.id Primrec.id)))
  refine Primrec.list_append.comp
    (Primrec.list_append.comp (primrec_cliqueEdges (Primrec.const 0) Primrec.id)
      (primrec_cliqueEdges Primrec.id Primrec.id)) ?_
  exact Primrec.list_cons.comp (Primrec.pair (Primrec.const 0) h2)
    (Primrec.list_cons.comp (Primrec.pair Primrec.id h21)
      (Primrec.list_cons.comp (Primrec.pair h2 h21) (Primrec.const [])))

lemma primrec_pathTails : Primrec pathTails := by
  have h2 : Primrec fun m : ℕ => 2 * m := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  have h21 : Primrec fun m : ℕ => 2 * m + 1 := Primrec.succ.comp h2
  have h22 : Primrec fun m : ℕ => 2 * m + 2 := Primrec.succ.comp h21
  have h23 : Primrec fun m : ℕ => 2 * m + 3 := Primrec.succ.comp h22
  refine Primrec.pair h23 (Primrec.pair ?_
    (Primrec.list_cons.comp (Primrec.pair h2 h21)
      (Primrec.list_append.comp
        (primrec_crossPairs h2 (Primrec.const 1) (Primrec.const 0) Primrec.id)
        (primrec_crossPairs h21 (Primrec.const 1) Primrec.id Primrec.id))))
  refine Primrec.list_append.comp
    (Primrec.list_append.comp (primrec_cliqueEdges (Primrec.const 0) Primrec.id)
      (primrec_cliqueEdges Primrec.id Primrec.id)) ?_
  exact Primrec.list_cons.comp (Primrec.pair (Primrec.const 0) h2)
    (Primrec.list_cons.comp (Primrec.pair Primrec.id h21)
      (Primrec.list_cons.comp (Primrec.pair h2 h22)
        (Primrec.list_cons.comp (Primrec.pair h21 h22) (Primrec.const []))))

lemma primrec_diagrams : Primrec diagrams := by
  have hm : Primrec fun x : List ℕ × List FinStructure => size x.1 :=
    primrec_size.comp Primrec.fst
  refine Primrec.list_append.comp ?_ ?_
  · exact Primrec.list_cons.comp (primrec_meet.comp hm)
      (Primrec.list_cons.comp (primrec_joined.comp hm)
        (Primrec.list_cons.comp (primrec_fork.comp hm)
          (Primrec.list_cons.comp (primrec_crowd.comp hm)
            (Primrec.list_cons.comp (primrec_adjTails.comp hm)
              (Primrec.list_cons.comp (primrec_pathTails.comp hm) (Primrec.const []))))))
  · exact Primrec.list_map Primrec.snd
      (primrec_pattern (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

lemma primrec_bound : Primrec bound := by
  have hm : Primrec fun x : List ℕ × List FinStructure => size x.1 :=
    primrec_size.comp Primrec.fst
  have hl : Primrec fun x : List ℕ × List FinStructure =>
      x.2.map fun A => A.1 + (facts x.1 A).length * size x.1 := by
    refine Primrec.list_map Primrec.snd ?_
    exact (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_mul.comp
        (Primrec.list_length.comp
          (primrec_facts (Primrec.fst.comp Primrec.fst) Primrec.snd))
        (hm.comp Primrec.fst))).to₂
  exact Primrec.list_foldr hl
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hm) (Primrec.const 3))
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂

lemma primrec_subsets : Primrec subsets := by
  have hid : Primrec fun l : List (ℕ × ℕ) => l := Primrec.id
  refine Primrec.list_foldr
    (h := fun (_ : List (ℕ × ℕ)) p => p.2 ++ p.2.map fun s => p.1 :: s)
    hid (Primrec.const ([[]] : List (List (ℕ × ℕ)))) ?_
  unfold Primrec₂
  have hacc : Primrec fun q : List (ℕ × ℕ) × ((ℕ × ℕ) × List (List (ℕ × ℕ))) => q.2.2 :=
    Primrec.snd.comp Primrec.snd
  refine Primrec.list_append.comp hacc (Primrec.list_map hacc ?_)
  exact (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    Primrec.snd).to₂

section PrimrecGraph

variable {α : Type*} [Primcodable α]

lemma primrec_hasPair {E : α → List (ℕ × ℕ)} {u v : α → ℕ} (hE : Primrec E)
    (hu : Primrec u) (hv : Primrec v) : Primrec fun a => hasPair (E a) (u a) (v a) := by
  refine primrec_listAny hE ?_
  exact (Primrec.and.comp
    (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (hu.comp Primrec.fst))
    (Primrec.beq.comp (Primrec.snd.comp Primrec.snd) (hv.comp Primrec.fst))).to₂

lemma primrec_expand {k : α → ℕ} {E : α → List (ℕ × ℕ)} {S : α → List ℕ} (hk : Primrec k)
    (hE : Primrec E) (hS : Primrec S) : Primrec fun a => expand (k a) (E a) (S a) := by
  refine Primrec.list_flatMap (Primrec.list_range.comp hk) ?_
  unfold Primrec₂
  have hv : Primrec fun q : α × ℕ => q.2 := Primrec.snd
  have h1 : Primrec fun q : α × ℕ => listAny (fun u => u == q.2) (S q.1) := by
    refine primrec_listAny (hS.comp Primrec.fst) ?_
    exact (Primrec.beq.comp Primrec.snd (hv.comp Primrec.fst)).to₂
  have h2 : Primrec fun q : α × ℕ =>
      listAny (fun u => hasPair (E q.1) u q.2 || hasPair (E q.1) q.2 u) (S q.1) := by
    refine primrec_listAny (hS.comp Primrec.fst) ?_
    have eE : Primrec fun r : (α × ℕ) × ℕ => E r.1.1 :=
      hE.comp (Primrec.fst.comp Primrec.fst)
    have ev : Primrec fun r : (α × ℕ) × ℕ => r.1.2 := hv.comp Primrec.fst
    exact (Primrec.or.comp (primrec_hasPair eE Primrec.snd ev)
      (primrec_hasPair eE ev Primrec.snd)).to₂
  exact Primrec.cond (Primrec.or.comp h1 h2) (Primrec.list_cons.comp hv (Primrec.const []))
    (Primrec.const [])

lemma primrec_isConnected {k : α → ℕ} {E : α → List (ℕ × ℕ)} (hk : Primrec k)
    (hE : Primrec E) : Primrec fun a => isConnected (k a) (E a) := by
  have hr : Primrec fun a => reached (k a) (E a) (k a) := by
    unfold reached
    refine Primrec.list_foldl (h := fun a p => expand (k a) (E a) p.1)
      (Primrec.list_range.comp hk) (Primrec.const ([0] : List ℕ)) ?_
    unfold Primrec₂
    exact primrec_expand (hk.comp Primrec.fst) (hE.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)
  have h0 : Primrec fun a => decide (0 < k a) :=
    (Primrec.nat_lt.comp (Primrec.const 0) hk).decide
  have h1 : Primrec fun a =>
      listAll (fun v => listAny (fun u => u == v) (reached (k a) (E a) (k a)))
        (List.range (k a)) := by
    refine primrec_listAll (Primrec.list_range.comp hk) ?_
    unfold Primrec₂
    refine primrec_listAny (hr.comp Primrec.fst) ?_
    exact (Primrec.beq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂
  exact Primrec.and.comp h0 h1

lemma primrec_realizesB {D : α → RawDiagram} {E : α → List (ℕ × ℕ)} {f : α → List ℕ}
    (hD : Primrec D) (hE : Primrec E) (hf : Primrec f) :
    Primrec fun a => realizesB (D a) (E a) (f a) := by
  have hat : ∀ {i : α × (ℕ × ℕ) → ℕ}, Primrec i →
      Primrec fun q : α × (ℕ × ℕ) => listGetDNat (f q.1) (i q) :=
    fun hi => primrec_listGetDNat.comp (hf.comp Primrec.fst) hi
  have h1 := hat (Primrec.fst.comp Primrec.snd)
  have h2 := hat (Primrec.snd.comp Primrec.snd)
  have hne : Primrec fun q : α × (ℕ × ℕ) =>
      !(listGetDNat (f q.1) q.2.1 == listGetDNat (f q.1) q.2.2) :=
    Primrec.not.comp (Primrec.beq.comp h1 h2)
  refine Primrec.and.comp (primrec_listAll (Primrec.fst.comp (Primrec.snd.comp hD)) ?_)
    (primrec_listAll (Primrec.snd.comp (Primrec.snd.comp hD)) ?_)
  · unfold Primrec₂
    have eE : Primrec fun q : α × (ℕ × ℕ) => E q.1 := hE.comp Primrec.fst
    exact Primrec.and.comp
      (Primrec.or.comp (primrec_hasPair eE h1 h2) (primrec_hasPair eE h2 h1)) hne
  · exact hne.to₂

end PrimrecGraph

lemma primrec_violates : Primrec fun q : (List ℕ × List FinStructure) × (ℕ × List (ℕ × ℕ)) =>
    violates q.1 q.2.1 q.2.2 := by
  refine primrec_listAny (primrec_diagrams.comp Primrec.fst) ?_
  unfold Primrec₂
  refine primrec_listAny
    (primrec_allLists.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd)) ?_
  unfold Primrec₂
  exact primrec_realizesB (Primrec.snd.comp Primrec.fst)
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd

lemma primrec_family : Primrec family := by
  refine Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.succ.comp primrec_bound)) ?_
  unfold Primrec₂
  refine Primrec.list_flatMap
    (primrec_subsets.comp (primrec_pairsBelow Primrec.snd)) ?_
  unfold Primrec₂
  have ex : Primrec fun q : ((List ℕ × List FinStructure) × ℕ) × List (ℕ × ℕ) => q.1.1 :=
    Primrec.fst.comp Primrec.fst
  have ek : Primrec fun q : ((List ℕ × List FinStructure) × ℕ) × List (ℕ × ℕ) => q.1.2 :=
    Primrec.snd.comp Primrec.fst
  have ev : Primrec fun q : ((List ℕ × List FinStructure) × ℕ) × List (ℕ × ℕ) =>
      violates q.1.1 q.1.2 q.2 :=
    primrec_violates.comp (Primrec.pair ex (Primrec.pair ek Primrec.snd))
  exact Primrec.cond (Primrec.and.comp (primrec_isConnected ek Primrec.snd) ev)
    (Primrec.list_cons.comp (Primrec.pair ek Primrec.snd) (Primrec.const []))
    (Primrec.const [])

lemma computable_family : Computable family := primrec_family.to_comp

def Realizes (D : RawDiagram) {V : Type*} (G : SimpleGraph V) (φ : ℕ → V) : Prop :=
  (∀ e ∈ D.2.1, G.Adj (φ e.1) (φ e.2)) ∧ ∀ p ∈ D.2.2, φ p.1 ≠ φ p.2

lemma graph_adj {k a b : ℕ} {es : List (ℕ × ℕ)} (ha : a < k) (hb : b < k) :
    (CherlinShelah.FinGraph.graph (k, es)).Adj ⟨a, ha⟩ ⟨b, hb⟩ ↔
      a ≠ b ∧ ((a, b) ∈ es ∨ (b, a) ∈ es) := by
  simp [CherlinShelah.FinGraph.graph, SimpleGraph.fromRel_adj]

lemma listGetDNat_lt {f : List ℕ} {k u : ℕ} (hf : ∀ x ∈ f, x < k) (hu : u < f.length) :
    listGetDNat f u < k := by
  have h : listGetDNat f u = f[u] := by simp [listGetDNat, hu]
  rw [h]
  exact hf _ (List.getElem_mem hu)

lemma filter_mem_subsets (p : ℕ × ℕ → Bool) (l : List (ℕ × ℕ)) : l.filter p ∈ subsets l := by
  induction l with
  | nil => exact List.mem_singleton_self _
  | cons a l ih =>
    change _ ∈ subsets l ++ (subsets l).map fun s => a :: s
    rw [List.filter_cons]
    split
    · exact List.mem_append_right _ (List.mem_map_of_mem ih)
    · exact List.mem_append_left _ ih

lemma hasPair_iff {E : List (ℕ × ℕ)} {u v : ℕ} : hasPair E u v = true ↔ (u, v) ∈ E := by
  simp only [hasPair, listAny_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨e, he, rfl, rfl⟩
    exact he
  · exact fun h => ⟨_, h, rfl, rfl⟩

lemma mem_expand {k v : ℕ} {E : List (ℕ × ℕ)} {S : List ℕ} :
    v ∈ expand k E S ↔ v < k ∧ (v ∈ S ∨ ∃ u ∈ S, (u, v) ∈ E ∨ (v, u) ∈ E) := by
  have h : (listAny (fun u => u == v) S ||
      listAny (fun u => hasPair E u v || hasPair E v u) S) = true ↔
      v ∈ S ∨ ∃ u ∈ S, (u, v) ∈ E ∨ (v, u) ∈ E := by
    simp only [Bool.or_eq_true, listAny_eq_true, beq_iff_eq, hasPair_iff, exists_eq_right]
  rw [← h]
  simp only [expand, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨w, hw, hv⟩
    cases hc : listAny (fun u => u == w) S ||
      listAny (fun u => hasPair E u w || hasPair E w u) S
    · simp [hc] at hv
    · rw [hc, Bool.cond_true, List.mem_singleton] at hv
      subst hv
      exact ⟨hw, hc⟩
  · rintro ⟨hv, hc⟩
    exact ⟨v, hv, by simp [hc]⟩

lemma reached_succ (k : ℕ) (E : List (ℕ × ℕ)) (n : ℕ) :
    reached k E (n + 1) = expand k E (reached k E n) := by
  simp [reached, List.range_succ]

lemma isConnected_iff (k : ℕ) (E : List (ℕ × ℕ)) :
    isConnected k E = true ↔ (CherlinShelah.FinGraph.graph (k, E)).Connected := by
  have h : isConnected k E = true ↔ 0 < k ∧ ∀ v < k, v ∈ reached k E k := by
    simp only [isConnected, Bool.and_eq_true, decide_eq_true_eq, listAll_eq_true,
      listAny_eq_true, List.mem_range, beq_iff_eq, exists_eq_right]
  rw [h]
  constructor
  · rintro ⟨hk, hall⟩
    have sound : ∀ n, ∀ v ∈ reached k E n, ∀ hv : v < k,
        (CherlinShelah.FinGraph.graph (k, E)).Reachable ⟨0, hk⟩ ⟨v, hv⟩ := by
      intro n
      induction n with
      | zero =>
        intro v hv _
        obtain rfl : v = 0 := by simpa [reached] using hv
        exact SimpleGraph.Reachable.refl _
      | succ n ih =>
        intro v hv hvk
        rw [reached_succ] at hv
        obtain ⟨_, hv | ⟨u, hu, hadj⟩⟩ := mem_expand.mp hv
        · exact ih v hv hvk
        · have huk : u < k := by
            cases n with
            | zero =>
              obtain rfl : u = 0 := by simpa [reached] using hu
              exact hk
            | succ n =>
              rw [reached_succ] at hu
              exact (mem_expand.mp hu).1
          rcases eq_or_ne u v with rfl | hne
          · exact ih _ hu hvk
          · exact (ih u hu huk).trans ((graph_adj huk hvk).mpr ⟨hne, hadj⟩).reachable
    have hreach : ∀ v : Fin k,
        (CherlinShelah.FinGraph.graph (k, E)).Reachable ⟨0, hk⟩ v :=
      fun v => sound k v.val (hall _ v.2) v.2
    exact { preconnected := fun a b => (hreach a).symm.trans (hreach b)
            nonempty := ⟨⟨0, hk⟩⟩ }
  · intro hc
    have hk : 0 < k := by
      obtain ⟨v⟩ := hc.nonempty
      exact Fin.pos v
    have mono : ∀ n, ∀ v < k, v ∈ reached k E n → v ∈ reached k E (n + 1) := by
      intro n v hv h
      rw [reached_succ]
      exact mem_expand.mpr ⟨hv, Or.inl h⟩
    have complete : ∀ (a b : Fin k) (p : (CherlinShelah.FinGraph.graph (k, E)).Walk a b),
        ∀ n, a.val ∈ reached k E n → b.val ∈ reached k E (n + p.length) := by
      intro a b p
      induction p with
      | nil => exact fun n h => h
      | @cons a c b hadj p ih =>
        intro n h
        have hc : c.val ∈ reached k E (n + 1) := by
          rw [reached_succ]
          exact mem_expand.mpr ⟨c.2, Or.inr ⟨a.val, h, ((graph_adj a.2 c.2).mp hadj).2⟩⟩
        have := ih (n + 1) hc
        rwa [show n + 1 + p.length = n + (p.length + 1) by omega] at this
    refine ⟨hk, fun v hv => ?_⟩
    obtain ⟨p, hp⟩ := (hc.preconnected ⟨0, hk⟩ ⟨v, hv⟩).exists_isPath
    have hlen : p.length < k := by simpa using hp.length_lt
    have h1 := complete _ _ p 0 (by simp [reached])
    rw [Nat.zero_add] at h1
    have up : ∀ d, v ∈ reached k E (p.length + d) := by
      intro d
      induction d with
      | zero => exact h1
      | succ d ih => exact mono _ v hv ih
    have := up (k - p.length)
    rwa [Nat.add_sub_cancel' hlen.le] at this

lemma realizesB_iff {D : RawDiagram} {E : List (ℕ × ℕ)} {f : List ℕ} :
    realizesB D E f = true ↔
      (∀ e ∈ D.2.1, ((listGetDNat f e.1, listGetDNat f e.2) ∈ E ∨
        (listGetDNat f e.2, listGetDNat f e.1) ∈ E) ∧
          listGetDNat f e.1 ≠ listGetDNat f e.2) ∧
        ∀ p ∈ D.2.2, listGetDNat f p.1 ≠ listGetDNat f p.2 := by
  simp only [realizesB, Bool.and_eq_true, listAll_eq_true, Bool.or_eq_true, hasPair_iff,
    Bool.not_eq_true', beq_eq_false_iff_ne]

lemma violates_iff {x : List ℕ × List FinStructure} {k : ℕ} {E : List (ℕ × ℕ)}
    (h : ∀ D ∈ diagrams x, PosDiagram.RawValid D ∧ 0 < D.1) :
    violates x k E = true ↔
      ∃ D ∈ diagrams x, ∃ φ, Realizes D (CherlinShelah.FinGraph.graph (k, E)) φ := by
  simp only [violates, listAny_eq_true, mem_allLists]
  refine exists_congr fun D => and_congr_right fun hD => ?_
  obtain ⟨hv, h0⟩ := h D hD
  constructor
  · rintro ⟨f, ⟨hlen, hlt⟩, hr⟩
    obtain ⟨hE, hN⟩ := realizesB_iff.mp hr
    have hat : ∀ u < D.1, listGetDNat f u < k := fun u hu =>
      listGetDNat_lt hlt (hlen ▸ hu)
    have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (hat 0 h0)
    let ψ : ℕ → Fin k := fun u => if h : listGetDNat f u < k then ⟨_, h⟩ else ⟨0, hk⟩
    have hψ : ∀ u (hu : u < D.1), ψ u = ⟨listGetDNat f u, hat u hu⟩ := fun u hu =>
      dite_eq_left (hat u hu)
    refine ⟨ψ, fun e he => ?_, fun p hp heq => ?_⟩
    · rw [hψ _ (hv.1 e he).1, hψ _ (hv.1 e he).2]
      exact (graph_adj _ _).mpr ⟨(hE e he).2, (hE e he).1⟩
    · rw [hψ _ (hv.2 p hp).1, hψ _ (hv.2 p hp).2] at heq
      exact hN p hp (Fin.ext_iff.mp heq)
  · rintro ⟨φ, hE, hN⟩
    let f : List ℕ := (List.range D.1).map fun u => (φ u).val
    have hget : ∀ u < D.1, listGetDNat f u = (φ u).val := by
      intro u hu
      simp [listGetDNat, f, hu]
    refine ⟨f, ⟨by simp [f], fun y hy => ?_⟩, realizesB_iff.mpr ⟨fun e he => ?_,
      fun p hp => ?_⟩⟩
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy
      exact (φ u).2
    · rw [hget _ (hv.1 e he).1, hget _ (hv.1 e he).2]
      have hadj := (graph_adj (φ e.1).2 (φ e.2).2).mp (hE e he)
      exact ⟨hadj.2, hadj.1⟩
    · rw [hget _ (hv.2 p hp).1, hget _ (hv.2 p hp).2]
      exact fun h => hN p hp (Fin.ext h)

lemma mem_family {x : List ℕ × List FinStructure} {B : CherlinShelah.FinGraph} :
    B ∈ family x ↔ ∃ k E, k ≤ bound x ∧ E ∈ subsets (pairsBelow k) ∧
      isConnected k E = true ∧ violates x k E = true ∧ (k, E) = B := by
  simp only [family, List.mem_flatMap, List.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨k, hk, E, hE, h⟩
    cases hc : isConnected k E && violates x k E
    · simp [hc] at h
    · rw [hc, Bool.cond_true, List.mem_singleton] at h
      rw [Bool.and_eq_true] at hc
      exact ⟨k, E, hk, hE, hc.1, hc.2, h.symm⟩
  · rintro ⟨k, E, hk, hE, h1, h2, rfl⟩
    exact ⟨k, hk, E, hE, by simp [h1, h2]⟩

def Link (D : RawDiagram) (a b : ℕ) : Prop := (a, b) ∈ D.2.1 ∨ (b, a) ∈ D.2.1

end CFree.Transfer
