module

public import CFree.Amalgam
public import CFree.TreeLemmas
public import CFree.Theorem1.Stability
public import CFree.Statement.Closure

@[expose] public section

namespace CherlinShelah

open SimpleGraph CFree

variable {C : List FinGraph}

lemma Avoids.of_copy {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G.Copy H)
    (h : Avoids C H) : Avoids C G :=
  fun F hF ⟨g⟩ => h F hF ⟨f.comp g⟩

lemma Avoids.of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    (h : Avoids C H) : Avoids C G :=
  h.of_copy f.toCopy

instance (n : ℕ) : Countable (RootedGraph n) :=
  Function.Injective.countable
    (f := fun A => (⟨A.size, A.graph, A.root⟩ :
      Σ k : ℕ, SimpleGraph (Fin k) × (Fin n ↪ Fin k)))
    fun A B h => by
      cases A
      cases B
      cases h
      rfl

instance (n : ℕ) (V : Type*) [Countable V] : Countable (Fin n ↪ V) :=
  Function.Injective.countable (f := fun e => (e : Fin n → V)) DFunLike.coe_injective

lemma rootedAge_subset {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}
    (a : Fin n ↪ V) (b : Fin n ↪ W) (ι : G ↪g H) (h : ∀ i, ι (a i) = b i) :
    rootedAge G a ⊆ rootedAge H b := by
  rintro A ⟨f, hf⟩
  exact ⟨ι.comp f, fun i => by
    change ι (f (A.root i)) = b i
    rw [hf i, h i]⟩

lemma mem_rootedAge_of_le {V : Type*} {G : SimpleGraph V} {n : ℕ} {a : Fin n ↪ V}
    {A B : RootedGraph n} (h : A.LE B) (hB : B ∈ rootedAge G a) : A ∈ rootedAge G a := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := hB
  exact ⟨g.comp f, fun i => by
    change g (f (A.root i)) = a i
    rw [hf i, hg i]⟩

lemma avoids_of_mem_rootedAge {V : Type*} {G : SimpleGraph V} {n : ℕ} {a : Fin n ↪ V}
    {A : RootedGraph n} (hG : Avoids C G) (hA : A ∈ rootedAge G a) : Avoids C A.graph :=
  hG.of_embedding hA.choose

section Induced

variable {V : Type*} (G : SimpleGraph V) {n : ℕ} (a : Fin n ↪ V) (s : Finset V)
  (h : ∀ i, a i ∈ s)

noncomputable def inducedRooted : RootedGraph n where
  size := s.card
  graph := G.comap fun x => (s.equivFin.symm x).1
  root := ⟨fun i => s.equivFin ⟨a i, h i⟩, fun _ _ hij =>
    a.injective (congrArg Subtype.val (s.equivFin.injective hij))⟩

noncomputable def inducedRootedEmbedding : (inducedRooted G a s h).graph ↪g G where
  toFun x := (s.equivFin.symm x).1
  inj' _ _ hxy := s.equivFin.symm.injective (Subtype.ext hxy)
  map_rel_iff' := Iff.rfl

lemma inducedRootedEmbedding_root (i : Fin n) :
    inducedRootedEmbedding G a s h ((inducedRooted G a s h).root i) = a i :=
  congrArg Subtype.val (s.equivFin.symm_apply_apply ⟨a i, h i⟩)

lemma inducedRooted_mem : inducedRooted G a s h ∈ rootedAge G a :=
  ⟨inducedRootedEmbedding G a s h, inducedRootedEmbedding_root G a s h⟩

noncomputable def toInducedRooted : G.induce (s : Set V) ↪g (inducedRooted G a s h).graph where
  toFun x := s.equivFin ⟨x.1, x.2⟩
  inj' _ _ hxy := Subtype.ext
    (by exact congrArg (fun y : s => y.1) (s.equivFin.injective hxy))
  map_rel_iff' := by
    intro x y
    change G.Adj (s.equivFin.symm (s.equivFin _)).1 (s.equivFin.symm (s.equivFin _)).1 ↔ _
    rw [s.equivFin.symm_apply_apply, s.equivFin.symm_apply_apply]
    rfl

lemma le_inducedRooted (A : RootedGraph n) (f : A.graph ↪g G) (hf : ∀ i, f (A.root i) = a i)
    (hs : ∀ x, f x ∈ s) : A.LE (inducedRooted G a s h) := by
  let f' : A.graph ↪g G.induce (s : Set V) :=
    { toFun := fun x => ⟨f x, hs x⟩
      inj' := fun x y hxy => f.injective (congrArg Subtype.val hxy)
      map_rel_iff' := f.map_rel_iff }
  refine ⟨(toInducedRooted G a s h).comp f', fun i => ?_⟩
  change s.equivFin ⟨f (A.root i), _⟩ = s.equivFin ⟨a i, _⟩
  exact congrArg _ (Subtype.ext (hf i))

end Induced

lemma adj_iff_of_rootedAge {V : Type*} (G : SimpleGraph V) (z : Fin 2 ↪ V) :
    (∀ A ∈ rootedAge G z, A.graph.Adj (A.root 0) (A.root 1)) ↔ G.Adj (z 0) (z 1) := by
  classical
  constructor
  · intro h
    have hz : ∀ i, z i ∈ Finset.univ.image z := fun i =>
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have h1 := h _ (inducedRooted_mem G z _ hz)
    rw [← (inducedRootedEmbedding G z _ hz).map_adj_iff] at h1
    rwa [inducedRootedEmbedding_root, inducedRootedEmbedding_root] at h1
  · rintro h A ⟨f, hf⟩
    rw [← f.map_adj_iff, hf 0, hf 1]
    exact h

lemma compatible_iff_bounded {n : ℕ} (A B : RootedGraph n) :
    A.Compatible C B ↔ ∃ m ≤ A.size + B.size, ∃ H : SimpleGraph (Fin m), Avoids C H ∧
      ∃ (f : A.graph ↪g H) (g : B.graph ↪g H), ∀ i, f (A.root i) = g (B.root i) := by
  classical
  constructor
  · rintro ⟨U, K, hK, f, g, hfg⟩
    let s : Finset U := Finset.univ.image f ∪ Finset.univ.image g
    have hf : ∀ x, f x ∈ s := fun x =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    have hg : ∀ x, g x ∈ s := fun x =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    have hs : s.card ≤ A.size + B.size := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · exact Finset.card_image_le.trans (by simp)
      · exact Finset.card_image_le.trans (by simp)
    let H : SimpleGraph (Fin s.card) := K.comap fun x => (s.equivFin.symm x).1
    let ι : H ↪g K :=
      { toFun := fun x => (s.equivFin.symm x).1
        inj' := fun _ _ hxy => s.equivFin.symm.injective (Subtype.ext hxy)
        map_rel_iff' := Iff.rfl }
    have hι : ∀ x (hx : x ∈ s), ι (s.equivFin ⟨x, hx⟩) = x := fun x hx =>
      congrArg Subtype.val (s.equivFin.symm_apply_apply ⟨x, hx⟩)
    have lift : ∀ {k : ℕ} {Γ : SimpleGraph (Fin k)} (e : Γ ↪g K) (he : ∀ x, e x ∈ s),
        ∃ e' : Γ ↪g H, ∀ x, e' x = s.equivFin ⟨e x, he x⟩ := by
      intro k Γ e he
      refine ⟨{ toFun := fun x => s.equivFin ⟨e x, he x⟩
                inj' := fun x y hxy => e.injective
                  (by exact congrArg (fun w : s => w.1) (s.equivFin.injective hxy))
                map_rel_iff' := ?_ }, fun _ => rfl⟩
      intro x y
      change K.Adj (ι (s.equivFin ⟨e x, he x⟩)) (ι (s.equivFin ⟨e y, he y⟩)) ↔ _
      rw [hι, hι]
      exact e.map_adj_iff
    obtain ⟨f', hf'⟩ := lift f hf
    obtain ⟨g', hg'⟩ := lift g hg
    refine ⟨s.card, hs, H, hK.of_embedding ι, f', g', fun i => ?_⟩
    rw [hf', hg']
    exact congrArg _ (Subtype.ext (hfg i))
  · rintro ⟨m, _, H, hH, f, g, hfg⟩
    exact ⟨Fin m, H, hH, f, g, hfg⟩

def CompatibleOver (C : List FinGraph) {V W : Type*} (G : SimpleGraph V) {n : ℕ} (a : Fin n ↪ V)
    (H : SimpleGraph W) (b : Fin n ↪ W) : Prop :=
  ∃ (U : Type) (K : SimpleGraph U), Countable U ∧ Avoids C K ∧
    ∃ (f : G ↪g K) (g : H ↪g K), ∀ i, f (a i) = g (b i)

lemma compatible_iff_compatibleOver {n : ℕ} (A B : RootedGraph n) :
    A.Compatible C B ↔ CompatibleOver C A.graph A.root B.graph B.root := by
  constructor
  · intro h
    obtain ⟨m, _, H, hH, f, g, hfg⟩ := (compatible_iff_bounded A B).mp h
    exact ⟨Fin m, H, inferInstance, hH, f, g, hfg⟩
  · rintro ⟨U, K, _, hK, h⟩
    exact ⟨U, K, hK, h⟩

lemma CompatibleOver.compatible {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}
    {a : Fin n ↪ V} {b : Fin n ↪ W} (h : CompatibleOver C G a H b) {A B : RootedGraph n}
    (hA : A ∈ rootedAge G a) (hB : B ∈ rootedAge H b) : A.Compatible C B := by
  obtain ⟨U, K, _, hK, f, g, hfg⟩ := h
  obtain ⟨α, hα⟩ := hA
  obtain ⟨β, hβ⟩ := hB
  refine ⟨U, K, hK, f.comp α, g.comp β, fun i => ?_⟩
  change f (α (A.root i)) = g (β (B.root i))
  rw [hα i, hβ i, hfg i]

theorem compatibleOver_of_forall {V W : Type} [Countable V] [Countable W] (G : SimpleGraph V)
    (H : SimpleGraph W) {n : ℕ} (a : Fin n ↪ V) (b : Fin n ↪ W)
    (h : ∀ A ∈ rootedAge G a, ∀ B ∈ rootedAge H b, A.Compatible C B) :
    CompatibleOver C G a H b := by
  classical
  have exh : ∀ (X : Type) [Countable X] (c : Fin n ↪ X), ∃ s : ℕ → Finset X,
      (∀ N i, c i ∈ s N) ∧ Monotone s ∧ ∀ x, ∃ N, x ∈ s N := by
    intro X _ c
    obtain ⟨enc, henc⟩ := Countable.exists_injective_nat X
    have hfin : ∀ N, {x : X | enc x < N}.Finite := fun N =>
      Set.Finite.preimage henc.injOn (Set.finite_Iio N)
    refine ⟨fun N => Finset.univ.image c ∪ (hfin N).toFinset, fun N i =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), ?_, fun x =>
      ⟨enc x + 1, Finset.mem_union_right _ ?_⟩⟩
    · intro N M hNM
      refine Finset.union_subset_union subset_rfl fun x hx => ?_
      rw [Set.Finite.mem_toFinset] at hx ⊢
      exact lt_of_lt_of_le hx hNM
    · rw [Set.Finite.mem_toFinset]
      exact Nat.lt_succ_self _
  obtain ⟨s, hsa, hsm, hsx⟩ := exh V a
  obtain ⟨t, htb, htm, htx⟩ := exh W b
  let X : ℕ → Type := fun N => s N ⊕ t N
  let val : ∀ N, X N → V ⊕ W := fun N => Sum.map Subtype.val Subtype.val
  let incl : ∀ N M, N ≤ M → X N → X M := fun N M hNM =>
    Sum.map (fun v => ⟨v.1, hsm hNM v.2⟩) (fun w => ⟨w.1, htm hNM w.2⟩)
  have val_incl : ∀ N M (hNM : N ≤ M) (x : X N), val M (incl N M hNM x) = val N x := by
    intro N M hNM x
    cases x <;> rfl
  have val_inj : ∀ N, Function.Injective (val N) := fun N =>
    Function.Injective.sumMap Subtype.val_injective Subtype.val_injective
  let Real : ∀ N, (X N → X N → Prop) × (X N → X N → Prop) → Prop := fun N p =>
    ∃ (U : Type) (K : SimpleGraph U) (φ : X N → U), Avoids C K ∧
      (∀ v v', φ (Sum.inl v) = φ (Sum.inl v') → v = v') ∧
      (∀ w w', φ (Sum.inr w) = φ (Sum.inr w') → w = w') ∧
      (∀ v v', K.Adj (φ (Sum.inl v)) (φ (Sum.inl v')) ↔ G.Adj v.1 v'.1) ∧
      (∀ w w', K.Adj (φ (Sum.inr w)) (φ (Sum.inr w')) ↔ H.Adj w.1 w'.1) ∧
      (∀ i, φ (Sum.inl ⟨a i, hsa N i⟩) = φ (Sum.inr ⟨b i, htb N i⟩)) ∧
      (∀ x y, p.1 x y ↔ φ x = φ y) ∧ (∀ x y, p.2 x y ↔ K.Adj (φ x) (φ y))
  let T : LeveledTree :=
    { Node := fun N => {p : (X N → X N → Prop) × (X N → X N → Prop) // Real N p}
      parent := fun {N} p =>
        ⟨(fun x y => p.1.1 (incl N (N + 1) (Nat.le_succ N) x) (incl N (N + 1) (Nat.le_succ N) y),
          fun x y => p.1.2 (incl N (N + 1) (Nat.le_succ N) x) (incl N (N + 1) (Nat.le_succ N) y)),
          by
          obtain ⟨p, U, K, φ, hK, h1, h2, h3, h4, h5, h6, h7⟩ := p
          refine ⟨U, K, φ ∘ incl N (N + 1) (Nat.le_succ N), hK, ?_, ?_, ?_, ?_, ?_,
            fun x y => h6 _ _, fun x y => h7 _ _⟩
          · intro v v' e
            exact Subtype.ext (by exact congrArg (fun x : s (N + 1) => x.1) (h1 _ _ e))
          · intro w w' e
            exact Subtype.ext (by exact congrArg (fun x : t (N + 1) => x.1) (h2 _ _ e))
          · intro v v'
            exact h3 _ _
          · intro w w'
            exact h4 _ _
          · intro i
            exact h5 i⟩ }
  have : ∀ N, Finite (T.Node N) := fun N => by
    have : Finite (X N) := inferInstanceAs (Finite (s N ⊕ t N))
    exact inferInstanceAs (Finite {p : (X N → X N → Prop) × (X N → X N → Prop) // Real N p})
  have hne : ∀ N, Nonempty (T.Node N) := by
    intro N
    obtain ⟨U, K, hK, f, g, hfg⟩ := h _ (inducedRooted_mem G a (s N) (hsa N)) _
      (inducedRooted_mem H b (t N) (htb N))
    let f' := f.comp (toInducedRooted G a (s N) (hsa N))
    let g' := g.comp (toInducedRooted H b (t N) (htb N))
    let φ : X N → U := Sum.elim f' g'
    refine ⟨⟨(fun x y => φ x = φ y, fun x y => K.Adj (φ x) (φ y)), U, K, φ, hK, ?_, ?_, ?_, ?_,
      ?_, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩⟩
    · intro v v' e
      exact f'.injective e
    · intro w w' e
      exact g'.injective e
    · intro v v'
      exact f'.map_adj_iff
    · intro w w'
      exact g'.map_adj_iff
    · intro i
      exact hfg i
  obtain ⟨br⟩ := T.konig_inverse_limit hne
  have coh : ∀ N M (hNM : N ≤ M) (x y : X N),
      ((br.1 M).1.1 (incl N M hNM x) (incl N M hNM y) ↔ (br.1 N).1.1 x y) ∧
      ((br.1 M).1.2 (incl N M hNM x) (incl N M hNM y) ↔ (br.1 N).1.2 x y) := by
    intro N M hNM
    induction M, hNM using Nat.le_induction with
    | base =>
      intro x y
      have e : ∀ z : X N, incl N N le_rfl z = z := fun z => by cases z <;> rfl
      rw [e x, e y]
      exact ⟨Iff.rfl, Iff.rfl⟩
    | succ M hNM ih =>
      intro x y
      have e : ∀ z : X N, incl N (M + 1) (Nat.le_succ_of_le hNM) z =
          incl M (M + 1) (Nat.le_succ M) (incl N M hNM z) := fun z => by cases z <;> rfl
      have hp := br.2 M
      have h1 := congrArg (fun q : T.Node M => q.1.1 (incl N M hNM x) (incl N M hNM y)) hp
      have h2 := congrArg (fun q : T.Node M => q.1.2 (incl N M hNM x) (incl N M hNM y)) hp
      rw [e x, e y]
      exact ⟨(Iff.of_eq h1).trans (ih x y).1, (Iff.of_eq h2).trans (ih x y).2⟩
  let R : V ⊕ W → V ⊕ W → Prop := fun x y =>
    ∃ N, ∃ x' y' : X N, val N x' = x ∧ val N y' = y ∧ (br.1 N).1.1 x' y'
  let E : V ⊕ W → V ⊕ W → Prop := fun x y =>
    ∃ N, ∃ x' y' : X N, val N x' = x ∧ val N y' = y ∧ (br.1 N).1.2 x' y'
  have same : ∀ (q : ∀ N, X N → X N → Prop),
      (∀ N M (hNM : N ≤ M) x y, q M (incl N M hNM x) (incl N M hNM y) ↔ q N x y) →
      ∀ N (x y : X N),
        (∃ M, ∃ x' y' : X M, val M x' = val N x ∧ val M y' = val N y ∧ q M x' y') ↔ q N x y := by
    intro q hq N x y
    refine ⟨?_, fun hxy => ⟨N, x, y, rfl, rfl, hxy⟩⟩
    rintro ⟨M, x', y', hx, hy, hxy⟩
    have ex : incl M (max M N) (le_max_left _ _) x' = incl N (max M N) (le_max_right _ _) x :=
      val_inj _ ((val_incl M _ (le_max_left _ _) x').trans
        (hx.trans (val_incl N _ (le_max_right _ _) x).symm))
    have ey : incl M (max M N) (le_max_left _ _) y' = incl N (max M N) (le_max_right _ _) y :=
      val_inj _ ((val_incl M _ (le_max_left _ _) y').trans
        (hy.trans (val_incl N _ (le_max_right _ _) y).symm))
    rw [← hq N (max M N) (le_max_right _ _), ← ex, ← ey, hq M (max M N) (le_max_left _ _)]
    exact hxy
  have hR : ∀ N (x y : X N), R (val N x) (val N y) ↔ (br.1 N).1.1 x y :=
    same (fun N => (br.1 N).1.1) fun N M hNM x y => (coh N M hNM x y).1
  have hE : ∀ N (x y : X N), E (val N x) (val N y) ↔ (br.1 N).1.2 x y :=
    same (fun N => (br.1 N).1.2) fun N M hNM x y => (coh N M hNM x y).2
  have level : ∀ {k : ℕ} (z : Fin k → V ⊕ W), ∃ N, ∃ z' : Fin k → X N, ∀ i, val N (z' i) = z i := by
    intro k z
    have h1 : ∀ i, ∃ N, ∀ M, N ≤ M → ∃ x : X M, val M x = z i := by
      intro i
      rcases z i with v | w
      · obtain ⟨N, hN⟩ := hsx v
        exact ⟨N, fun M hM => ⟨Sum.inl ⟨v, hsm hM hN⟩, rfl⟩⟩
      · obtain ⟨N, hN⟩ := htx w
        exact ⟨N, fun M hM => ⟨Sum.inr ⟨w, htm hM hN⟩, rfl⟩⟩
    choose N hN using h1
    have h2 := fun i => hN i (Finset.univ.sup N) (Finset.le_sup (Finset.mem_univ i))
    choose z' hz' using h2
    exact ⟨_, z', hz'⟩
  have real : ∀ {k : ℕ} (z : Fin k → V ⊕ W), ∃ (N : ℕ) (U : Type) (K : SimpleGraph U)
      (φ : X N → U) (z' : Fin k → X N), Avoids C K ∧ (∀ i, val N (z' i) = z i) ∧
      (∀ x y, R (val N x) (val N y) ↔ φ x = φ y) ∧
      (∀ x y, E (val N x) (val N y) ↔ K.Adj (φ x) (φ y)) ∧
      (∀ v v', φ (Sum.inl v) = φ (Sum.inl v') → v = v') ∧
      (∀ w w', φ (Sum.inr w) = φ (Sum.inr w') → w = w') ∧
      (∀ v v', K.Adj (φ (Sum.inl v)) (φ (Sum.inl v')) ↔ G.Adj v.1 v'.1) ∧
      (∀ w w', K.Adj (φ (Sum.inr w)) (φ (Sum.inr w')) ↔ H.Adj w.1 w'.1) ∧
      (∀ i, φ (Sum.inl ⟨a i, hsa N i⟩) = φ (Sum.inr ⟨b i, htb N i⟩)) := by
    intro k z
    obtain ⟨N, z', hz'⟩ := level z
    obtain ⟨U, K, φ, hK, h1, h2, h3, h4, h5, h6, h7⟩ := (br.1 N).2
    exact ⟨N, U, K, φ, z', hK, hz', fun x y => (hR N x y).trans (h6 x y),
      fun x y => (hE N x y).trans (h7 x y), h1, h2, h3, h4, h5⟩
  have Rrefl : ∀ x, R x x := by
    intro x
    obtain ⟨N, U, K, φ, z, _, hz, r, _⟩ := real ![x]
    have h0 : val N (z 0) = x := hz 0
    rw [← h0, r]
  have Rsymm : ∀ x y, R x y → R y x := by
    intro x y hxy
    obtain ⟨N, U, K, φ, z, _, hz, r, _⟩ := real ![x, y]
    have h0 : val N (z 0) = x := hz 0
    have h1 : val N (z 1) = y := hz 1
    rw [← h0, ← h1] at hxy ⊢
    rw [r] at hxy ⊢
    exact hxy.symm
  have Rtrans : ∀ x y w, R x y → R y w → R x w := by
    intro x y w hxy hyw
    obtain ⟨N, U, K, φ, z, _, hz, r, _⟩ := real ![x, y, w]
    have h0 : val N (z 0) = x := hz 0
    have h1 : val N (z 1) = y := hz 1
    have h2 : val N (z 2) = w := hz 2
    rw [← h0, ← h1, r] at hxy
    rw [← h1, ← h2, r] at hyw
    rw [← h0, ← h2, r]
    exact hxy.trans hyw
  have Econgr : ∀ x x' y y', R x x' → R y y' → E x y → E x' y' := by
    intro x x' y y' hx hy hxy
    obtain ⟨N, U, K, φ, z, _, hz, r, e, _⟩ := real ![x, x', y, y']
    have h0 : val N (z 0) = x := hz 0
    have h1 : val N (z 1) = x' := hz 1
    have h2 : val N (z 2) = y := hz 2
    have h3 : val N (z 3) = y' := hz 3
    rw [← h0, ← h1, r] at hx
    rw [← h2, ← h3, r] at hy
    rw [← h0, ← h2, e] at hxy
    rw [← h1, ← h3, e, ← hx, ← hy]
    exact hxy
  let st : Setoid (V ⊕ W) := ⟨R, ⟨Rrefl, fun h => Rsymm _ _ h, fun h h' => Rtrans _ _ _ h h'⟩⟩
  let K' : SimpleGraph (Quotient st) :=
    { Adj := Quotient.lift₂ E fun x y x' y' hx hy => propext
        ⟨Econgr _ _ _ _ hx hy, Econgr _ _ _ _ (Rsymm _ _ hx) (Rsymm _ _ hy)⟩
      symm := ⟨fun p q => Quotient.inductionOn₂ p q fun x y (hxy : E x y) => by
        change E y x
        obtain ⟨N, U, K, φ, z, _, hz, _, e, _⟩ := real ![x, y]
        have h0 : val N (z 0) = x := hz 0
        have h1 : val N (z 1) = y := hz 1
        rw [← h0, ← h1, e] at hxy
        rw [← h0, ← h1, e]
        exact hxy.symm⟩
      loopless := ⟨fun p => Quotient.inductionOn p fun x (hxx : E x x) => by
        obtain ⟨N, U, K, φ, z, _, hz, _, e, _⟩ := real ![x]
        have h0 : val N (z 0) = x := hz 0
        rw [← h0, e] at hxx
        exact K.loopless.irrefl _ hxx⟩ }
  have inl_inj : Function.Injective fun v : V => (Quotient.mk st (Sum.inl v) : Quotient st) := by
    intro v v' hv
    have hr : R (Sum.inl v) (Sum.inl v') := Quotient.exact hv
    obtain ⟨N, x', y', hx, hy, hxy⟩ := hr
    obtain ⟨U, K, φ, _, h1, _, _, _, _, h6, _⟩ := (br.1 N).2
    rcases x' with p | p
    · rcases y' with q | q
      · have e := h1 p q ((h6 _ _).mp hxy)
        have hp : p.1 = v := Sum.inl.inj hx
        have hq : q.1 = v' := Sum.inl.inj hy
        rw [← hp, ← hq, e]
      · exact absurd hy Sum.inr_ne_inl
    · exact absurd hx Sum.inr_ne_inl
  have inr_inj : Function.Injective fun w : W => (Quotient.mk st (Sum.inr w) : Quotient st) := by
    intro w w' hw
    have hr : R (Sum.inr w) (Sum.inr w') := Quotient.exact hw
    obtain ⟨N, x', y', hx, hy, hxy⟩ := hr
    obtain ⟨U, K, φ, _, _, h2, _, _, _, h6, _⟩ := (br.1 N).2
    rcases x' with p | p
    · exact absurd hx Sum.inl_ne_inr
    · rcases y' with q | q
      · exact absurd hy Sum.inl_ne_inr
      · have e := h2 p q ((h6 _ _).mp hxy)
        have hp : p.1 = w := Sum.inr.inj hx
        have hq : q.1 = w' := Sum.inr.inj hy
        rw [← hp, ← hq, e]
  have inl_adj : ∀ v v', E (Sum.inl v) (Sum.inl v') ↔ G.Adj v v' := by
    intro v v'
    obtain ⟨N, U, K, φ, z, _, hz, _, e, _, _, h3, _⟩ := real ![Sum.inl v, Sum.inl v']
    have h0 : val N (z 0) = Sum.inl v := hz 0
    have h1 : val N (z 1) = Sum.inl v' := hz 1
    rcases hp : z 0 with p | p
    · rcases hq : z 1 with q | q
      · rw [hp] at h0
        rw [hq] at h1
        have hpv : p.1 = v := Sum.inl.inj h0
        have hqv : q.1 = v' := Sum.inl.inj h1
        rw [← h0, ← h1, e, h3, hpv, hqv]
      · rw [hq] at h1
        exact absurd h1 Sum.inr_ne_inl
    · rw [hp] at h0
      exact absurd h0 Sum.inr_ne_inl
  have inr_adj : ∀ w w', E (Sum.inr w) (Sum.inr w') ↔ H.Adj w w' := by
    intro w w'
    obtain ⟨N, U, K, φ, z, _, hz, _, e, _, _, _, h4, _⟩ := real ![Sum.inr w, Sum.inr w']
    have h0 : val N (z 0) = Sum.inr w := hz 0
    have h1 : val N (z 1) = Sum.inr w' := hz 1
    rcases hp : z 0 with p | p
    · rw [hp] at h0
      exact absurd h0 Sum.inl_ne_inr
    · rcases hq : z 1 with q | q
      · rw [hq] at h1
        exact absurd h1 Sum.inl_ne_inr
      · rw [hp] at h0
        rw [hq] at h1
        have hpw : p.1 = w := Sum.inr.inj h0
        have hqw : q.1 = w' := Sum.inr.inj h1
        rw [← h0, ← h1, e, h4, hpw, hqw]
  have roots : ∀ i, R (Sum.inl (a i)) (Sum.inr (b i)) := by
    intro i
    obtain ⟨U, K, φ, _, _, _, _, _, h5, h6, _⟩ := (br.1 0).2
    exact ⟨0, Sum.inl ⟨a i, hsa 0 i⟩, Sum.inr ⟨b i, htb 0 i⟩, rfl, rfl, (h6 _ _).mpr (h5 i)⟩
  refine ⟨Quotient st, K', inferInstance, ?_,
    ⟨⟨fun v => Quotient.mk st (Sum.inl v), inl_inj⟩, inl_adj _ _⟩,
    ⟨⟨fun w => Quotient.mk st (Sum.inr w), inr_inj⟩, inr_adj _ _⟩,
    fun i => Quotient.sound (roots i)⟩
  rintro F hF ⟨c⟩
  have hrep : ∀ i, ∃ x : V ⊕ W, Quotient.mk st x = c i := fun i => Quotient.exists_rep (c i)
  choose rep hrep using hrep
  obtain ⟨N, U, K, φ, z, hK, hz, r, e, _⟩ := real rep
  refine hK F hF ⟨⟨⟨fun i => φ (z i), fun {i j} hij => ?_⟩, fun i j hij => ?_⟩⟩
  · have h1 : K'.Adj (c i) (c j) := c.toHom.map_adj hij
    rw [← hrep i, ← hrep j] at h1
    change E (rep i) (rep j) at h1
    rwa [← hz i, ← hz j, e] at h1
  · apply c.injective
    change c i = c j
    rw [← hrep i, ← hrep j]
    apply Quotient.sound
    change R (rep i) (rep j)
    rw [← hz i, ← hz j, r]
    exact hij

structure CountableFree (C : List FinGraph) where
  V : Type
  countable : Countable V
  G : SimpleGraph V
  avoids : Avoids C G

attribute [instance] CountableFree.countable

lemma avoids_limit (ch : GraphChain) (h : ∀ n, Avoids C (ch.G n)) : Avoids C ch.limitGraph := by
  classical
  intro F hF ⟨c⟩
  obtain ⟨N, hN⟩ := ch.exists_stage_of_finset (Finset.univ.image c)
  choose g hg using fun i => hN (c i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine h N F hF ⟨⟨⟨g, fun {i j} hij => ?_⟩, fun i j hij => ?_⟩⟩
  · rw [← (ch.toLimit N).map_adj_iff, hg i, hg j]
    exact c.toHom.map_adj hij
  · apply c.injective
    change c i = c j
    exact (hg i).symm.trans ((congrArg (ch.toLimit N) hij).trans (hg j))

private lemma exists_step (X Y : CountableFree C) (ι : X.G ↪g Y.G)
    (o : Option (Σ n : ℕ, (Fin n ↪ X.V) × RootedGraph n)) :
    ∃ (Z : CountableFree C) (κ : Y.G ↪g Z.G), ∀ (n : ℕ) (a : Fin n ↪ X.V) (A : RootedGraph n),
      o = some ⟨n, a, A⟩ →
        (∃ (Z' : CountableFree C) (j : Y.G ↪g Z'.G),
          A ∈ rootedAge Z'.G ((a.trans ι.toEmbedding).trans j.toEmbedding)) →
        A ∈ rootedAge Z.G ((a.trans ι.toEmbedding).trans κ.toEmbedding) := by
  rcases o with _ | ⟨n, a, A⟩
  · exact ⟨Y, SimpleGraph.Embedding.refl, fun _ _ _ h => by cases h⟩
  by_cases h : ∃ (Z' : CountableFree C) (j : Y.G ↪g Z'.G),
      A ∈ rootedAge Z'.G ((a.trans ι.toEmbedding).trans j.toEmbedding)
  · obtain ⟨Z, j, hj⟩ := h
    refine ⟨Z, j, fun m b B e _ => ?_⟩
    cases e
    exact hj
  · refine ⟨Y, SimpleGraph.Embedding.refl, fun m b B e h' => ?_⟩
    cases e
    exact absurd h' h

private lemma exists_round (X : CountableFree C) :
    ∃ (R : CountableFree C) (κ : X.G ↪g R.G), ∀ (n : ℕ) (a : Fin n ↪ X.V) (A : RootedGraph n),
      (∃ (Z : CountableFree C) (j : R.G ↪g Z.G),
        A ∈ rootedAge Z.G ((a.trans κ.toEmbedding).trans j.toEmbedding)) →
      A ∈ rootedAge R.G (a.trans κ.toEmbedding) := by
  obtain ⟨enum, henum⟩ :=
    exists_surjective_nat (Option (Σ n : ℕ, (Fin n ↪ X.V) × RootedGraph n))
  choose Z κ hstep using exists_step X
  let st : ℕ → Σ' Y : CountableFree C, X.G ↪g Y.G :=
    Nat.rec ⟨X, SimpleGraph.Embedding.refl⟩ fun t p =>
      ⟨Z p.1 p.2 (enum t), (κ p.1 p.2 (enum t)).comp p.2⟩
  let ch : GraphChain :=
    { V := fun t => (st t).1.V
      G := fun t => (st t).1.G
      emb := fun t => κ (st t).1 (st t).2 (enum t) }
  have base : ∀ t x, ch.toLimit t ((st t).2 x) = ch.toLimit 0 x := by
    intro t x
    induction t with
    | zero => rfl
    | succ t ih => exact (ch.toLimit_comp_emb t ((st t).2 x)).trans ih
  have hlim : Countable ch.LimitV :=
    @GraphChain.countable_limitV ch fun t => (st t).1.countable
  refine ⟨⟨ch.LimitV, hlim, ch.limitGraph, avoids_limit ch fun t => (st t).1.avoids⟩,
    ch.toLimit 0, ?_⟩
  rintro n a A ⟨W, j, hj⟩
  obtain ⟨t, ht⟩ := henum (some ⟨n, a, A⟩)
  have h1 := hstep (st t).1 (st t).2 (enum t) n a A ht ⟨W, j.comp (ch.toLimit t), by
    have e : (a.trans (st t).2.toEmbedding).trans (j.comp (ch.toLimit t)).toEmbedding =
        (a.trans (ch.toLimit 0).toEmbedding).trans j.toEmbedding := by
      ext i : 1
      exact congrArg j (base t (a i))
    exact e ▸ hj⟩
  refine rootedAge_subset _ _ (ch.toLimit (t + 1)) (fun i => ?_) h1
  exact base (t + 1) (a i)

theorem exists_existentiallyClosed_extension {V : Type} [Countable V] (G : SimpleGraph V)
    (hG : Avoids C G) :
    ∃ (W : Type) (_ : Countable W) (H : SimpleGraph W),
      Avoids C H ∧ IsExistentiallyClosed C H ∧ Nonempty (G ↪g H) := by
  choose R κ hround using fun X : CountableFree C => exists_round X
  let st : ℕ → CountableFree C := Nat.rec ⟨V, inferInstance, G, hG⟩ fun _ X => R X
  let ch : GraphChain :=
    { V := fun t => (st t).V
      G := fun t => (st t).G
      emb := fun t => κ (st t) }
  have hlim : Countable ch.LimitV :=
    @GraphChain.countable_limitV ch fun t => (st t).countable
  refine ⟨ch.LimitV, hlim, ch.limitGraph, avoids_limit ch fun t => (st t).avoids, ?_,
    ⟨ch.toLimit 0⟩⟩
  intro W _ K hK ι n a
  apply Set.Subset.antisymm
  · exact rootedAge_subset _ _ ι fun _ => rfl
  intro A hA
  classical
  obtain ⟨r, hr⟩ := ch.exists_stage_of_finset (Finset.univ.image a)
  choose a' ha' using fun i => hr (a i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have ha'inj : Function.Injective a' := fun i j h => a.injective (by rw [← ha' i, ← ha' j, h])
  have up : ∀ i, ch.toLimit (r + 1) (κ (st r) (a' i)) = a i := fun i =>
    (ch.toLimit_comp_emb r (a' i)).trans (ha' i)
  have h1 := hround (st r) n ⟨a', ha'inj⟩ A
    ⟨⟨W, inferInstance, K, hK⟩, ι.comp (ch.toLimit (r + 1)), by
      have e : a.trans ι.toEmbedding = ((⟨a', ha'inj⟩ : Fin n ↪ (st r).V).trans
          (κ (st r)).toEmbedding).trans (ι.comp (ch.toLimit (r + 1))).toEmbedding := by
        ext i : 1
        exact congrArg ι (up i).symm
      exact e ▸ hA⟩
  exact rootedAge_subset _ _ (ch.toLimit (r + 1)) up h1

theorem compatibleOver_iff_rootedAge_eq {V W : Type} [Countable V] [Countable W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : Avoids C G) (hGc : IsExistentiallyClosed C G)
    (hHc : IsExistentiallyClosed C H) {n : ℕ} (a : Fin n ↪ V) (b : Fin n ↪ W) :
    CompatibleOver C G a H b ↔ rootedAge G a = rootedAge H b := by
  constructor
  · rintro ⟨U, K, _, hK, f, g, hfg⟩
    have e : a.trans f.toEmbedding = b.trans g.toEmbedding := by
      ext i : 1
      exact hfg i
    rw [hGc U K hK f n a, hHc U K hK g n b, e]
  · intro h
    refine compatibleOver_of_forall G H a b fun A hA B hB => ?_
    rw [← h] at hB
    obtain ⟨α, hα⟩ := hA
    obtain ⟨β, hβ⟩ := hB
    exact ⟨V, G, hG, α, β, fun i => (hα i).trans (hβ i).symm⟩

theorem hasStrongUniversal_iff_ages (C : List FinGraph) :
    HasStrongUniversal C ↔ (existentiallyClosedAges C 0).ncard = 1 ∧
      ∀ n, 1 ≤ n → (existentiallyClosedAges C n).Countable := by
  classical
  constructor
  · rintro ⟨U, H, _, hH, huniv⟩
    have sub : ∀ n, existentiallyClosedAges C n ⊆
        Set.range fun b : Fin n ↪ U => rootedAge H b := by
      rintro n P ⟨V, G, a, _, hG, hGc, rfl⟩
      obtain ⟨φ⟩ := huniv V G hG
      exact ⟨a.trans φ.toEmbedding, (hGc U H hH φ n a).symm⟩
    refine ⟨?_, fun n _ => (Set.countable_range _).mono (sub n)⟩
    obtain ⟨W, _, K, hK, hKc, _⟩ := exists_existentiallyClosed_extension H hH
    let z : Fin 0 ↪ W := Function.Embedding.ofIsEmpty
    have hmem : rootedAge K z ∈ existentiallyClosedAges C 0 :=
      ⟨W, K, z, inferInstance, hK, hKc, rfl⟩
    refine Set.ncard_eq_one.mpr ⟨rootedAge K z, Set.eq_singleton_iff_unique_mem.mpr
      ⟨hmem, fun P hP => ?_⟩⟩
    obtain ⟨b, hb⟩ := sub 0 hP
    obtain ⟨b', hb'⟩ := sub 0 hmem
    rw [← hb, ← hb', Subsingleton.elim b b']
  · rintro ⟨h0, hc⟩
    obtain ⟨P₀, hP₀⟩ := Set.ncard_eq_one.mp h0
    have hcnt : ∀ n, (existentiallyClosedAges C n).Countable := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hP₀]
        exact Set.countable_singleton _
      · exact hc n hn
    let Λ : ℕ → Type := fun k => Set (RootedGraph k)
    let ages : ∀ X : CountableFree C, LStr Λ X.V := fun X _ z => rootedAge X.G z
    let 𝒜 : Set (Σ m : ℕ, LStr Λ (Fin m)) := {p | ∃ X : CountableFree C,
      IsExistentiallyClosed C X.G ∧ ∃ f : Fin p.1 ↪ X.V, p.2 = (ages X).comap f}
    have label : ∀ p ∈ 𝒜, ∀ k z, p.2 k z ∈ existentiallyClosedAges C k := by
      rintro p ⟨X, hX, f, hp⟩ k z
      rw [hp]
      exact ⟨X.V, X.G, z.trans f, X.countable, X.avoids, hX, rfl⟩
    have h𝒜 : 𝒜.Countable := by
      have hm : ∀ m : ℕ, {T : LStr Λ (Fin m) | (⟨m, T⟩ : Σ m, LStr Λ (Fin m)) ∈ 𝒜}.Countable := by
        intro m
        have : ∀ k, Countable (existentiallyClosedAges C k) := fun k => (hcnt k).to_subtype
        rw [← Set.countable_coe_iff]
        refine Function.Injective.countable
          (f := fun T (k : Fin (m + 1)) (z : Fin k.1 ↪ Fin m) =>
            (⟨T.1 k.1 z, label _ T.2 k.1 z⟩ : existentiallyClosedAges C k.1))
          fun T T' h => Subtype.ext ?_
        funext k z
        have hk : k < m + 1 := Nat.lt_succ_of_le (by simpa using Fintype.card_le_of_embedding z)
        exact congrArg Subtype.val (congrFun (congrFun h ⟨k, hk⟩) z)
      refine (Set.countable_iUnion fun m => (hm m).image (Sigma.mk (β := fun m => LStr Λ (Fin m)) m)).mono ?_
      rintro ⟨m, T⟩ hT
      exact Set.mem_iUnion.mpr ⟨m, T, hT, rfl⟩
    have hres : ∀ B ∈ 𝒜, ∀ (m : ℕ) (f : Fin m ↪ Fin B.1),
        (⟨m, B.2.comap f⟩ : Σ m : ℕ, LStr Λ (Fin m)) ∈ 𝒜 := by
      rintro B ⟨X, hX, g, hB⟩ m f
      refine ⟨X, hX, f.trans g, ?_⟩
      change B.2.comap f = _
      rw [hB]
      rfl
    have hne : ∃ A ∈ 𝒜, A.1 = 0 := by
      have : P₀ ∈ existentiallyClosedAges C 0 := by
        rw [hP₀]
        rfl
      obtain ⟨V, G, a, hV, hG, hGc, _⟩ := this
      exact ⟨⟨0, (ages ⟨V, hV, G, hG⟩).comap a⟩, ⟨⟨V, hV, G, hG⟩, hGc, a, rfl⟩, rfl⟩
    have huniq : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A.1 = 0 → B.1 = 0 → A = B := by
      rintro ⟨m, A⟩ hA ⟨m', B⟩ hB (rfl : m = 0) (rfl : m' = 0)
      refine congrArg (Sigma.mk 0) ?_
      funext k z
      obtain rfl : k = 0 := by simpa using Fintype.card_le_of_embedding z
      have h1 := label _ hA 0 z
      have h2 := label _ hB 0 z
      rw [hP₀] at h1 h2
      exact h1.trans h2.symm
    have hap : ∀ A ∈ 𝒜, ∀ B₁ ∈ 𝒜, ∀ B₂ ∈ 𝒜,
        ∀ (f₁ : Fin A.1 ↪ Fin B₁.1) (f₂ : Fin A.1 ↪ Fin B₂.1),
          B₁.2.comap f₁ = A.2 → B₂.2.comap f₂ = A.2 →
            ∃ D ∈ 𝒜, ∃ (g₁ : Fin B₁.1 ↪ Fin D.1) (g₂ : Fin B₂.1 ↪ Fin D.1),
              D.2.comap g₁ = B₁.2 ∧ D.2.comap g₂ = B₂.2 ∧ f₁.trans g₁ = f₂.trans g₂ := by
      rintro A _ B₁ ⟨X₁, hX₁, h₁, e₁⟩ B₂ ⟨X₂, hX₂, h₂, e₂⟩ f₁ f₂ c₁ c₂
      have hages : rootedAge X₁.G (f₁.trans h₁) = rootedAge X₂.G (f₂.trans h₂) := by
        have h := c₁.trans c₂.symm
        rw [e₁, e₂] at h
        exact congrFun (congrFun h A.1) (Function.Embedding.refl _)
      obtain ⟨U, K, _, hK, κ₁, κ₂, hκ⟩ :=
        (compatibleOver_iff_rootedAge_eq X₁.avoids hX₁ hX₂ _ _).mpr hages
      obtain ⟨Y, _, L, hL, hLc, ⟨ι⟩⟩ := exists_existentiallyClosed_extension K hK
      let Z : CountableFree C := ⟨Y, inferInstance, L, hL⟩
      let l₁ : X₁.G ↪g L := ι.comp κ₁
      let l₂ : X₂.G ↪g L := ι.comp κ₂
      have keep : ∀ (X : CountableFree C), IsExistentiallyClosed C X.G → ∀ l : X.G ↪g L,
          (ages Z).comap l.toEmbedding = ages X := by
        intro X hX l
        funext k z
        exact (hX Y L hL l k z).symm
      let S : Finset Y := Finset.univ.image (fun x => l₁ (h₁ x)) ∪
        Finset.univ.image (fun x => l₂ (h₂ x))
      let e : Fin S.card ↪ Y := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
      have hS₁ : ∀ x, l₁ (h₁ x) ∈ S := fun x =>
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
      have hS₂ : ∀ x, l₂ (h₂ x) ∈ S := fun x =>
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
      let g₁ : Fin B₁.1 ↪ Fin S.card := ⟨fun x => S.equivFin ⟨_, hS₁ x⟩, fun x y h =>
        h₁.injective (l₁.injective
          (by exact congrArg (fun w : S => w.1) (S.equivFin.injective h)))⟩
      let g₂ : Fin B₂.1 ↪ Fin S.card := ⟨fun x => S.equivFin ⟨_, hS₂ x⟩, fun x y h =>
        h₂.injective (l₂.injective
          (by exact congrArg (fun w : S => w.1) (S.equivFin.injective h)))⟩
      have he₁ : g₁.trans e = h₁.trans l₁.toEmbedding := by
        ext x : 1
        exact congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨_, hS₁ x⟩)
      have he₂ : g₂.trans e = h₂.trans l₂.toEmbedding := by
        ext x : 1
        exact congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨_, hS₂ x⟩)
      refine ⟨⟨S.card, (ages Z).comap e⟩, ⟨Z, hLc, e, rfl⟩, g₁, g₂, ?_, ?_, ?_⟩
      · change ((ages Z).comap e).comap g₁ = B₁.2
        rw [LStr.comap_comap, he₁, ← LStr.comap_comap, keep X₁ hX₁, e₁]
      · change ((ages Z).comap e).comap g₂ = B₂.2
        rw [LStr.comap_comap, he₂, ← LStr.comap_comap, keep X₂ hX₂, e₂]
      · ext x : 1
        change S.equivFin ⟨_, hS₁ (f₁ x)⟩ = S.equivFin ⟨_, hS₂ (f₂ x)⟩
        exact congrArg _ (Subtype.ext (congrArg ι (hκ x)))
    obtain ⟨W, _, U, hU, huniv⟩ := LStr.exists_universal 𝒜 h𝒜 hres hne huniq hap
    let pair : ∀ {X : Type} (x y : X), x ≠ y → (Fin 2 ↪ X) := fun x y h =>
      ⟨![x, y], by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          first
            | rfl
            | exact absurd hij h
            | exact absurd (Eq.symm hij) h⟩
    let H : SimpleGraph W := SimpleGraph.fromRel fun x y =>
      ∃ h : x ≠ y, ∀ A ∈ U 2 (pair x y h), A.graph.Adj (A.root 0) (A.root 1)
    have adj : ∀ {X : Type} (Γ : SimpleGraph X) (f : X → W), Function.Injective f →
        (∀ (x y : X) (h : x ≠ y) (h' : f x ≠ f y),
          (∀ A ∈ U 2 (pair (f x) (f y) h'), A.graph.Adj (A.root 0) (A.root 1)) ↔
            Γ.Adj x y) →
        ∀ x y, H.Adj (f x) (f y) ↔ Γ.Adj x y := by
      intro X Γ f hf hlab x y
      by_cases hxy : x = y
      · subst hxy
        simp
      have key : ∀ (x y : X), x ≠ y → ((∃ h : f x ≠ f y, ∀ A ∈ U 2 (pair (f x) (f y) h),
          A.graph.Adj (A.root 0) (A.root 1)) ↔ Γ.Adj x y) := by
        intro x y hxy
        have hfxy : f x ≠ f y := fun h => hxy (hf h)
        have h1 := hlab x y hxy hfxy
        exact ⟨fun ⟨_, h⟩ => h1.mp h, fun h => ⟨hfxy, h1.mpr h⟩⟩
      rw [SimpleGraph.fromRel_adj, key x y hxy, key y x (Ne.symm hxy), Γ.adj_comm y x, or_self]
      exact and_iff_right fun h => hxy (hf h)
    refine ⟨W, H, inferInstance, ?_, ?_⟩
    · rintro F hF ⟨c⟩
      let S : Finset W := Finset.univ.image c
      let f : Fin S.card ↪ W := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
      have hS : ∀ i, c i ∈ S := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
      let idx : Fin F.1 → Fin S.card := fun i => S.equivFin ⟨c i, hS i⟩
      have hidx : ∀ i, f (idx i) = c i := fun i =>
        congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨c i, hS i⟩)
      obtain ⟨X, _, g, hg⟩ := hU _ f
      have hadj := adj (X.G.comap g) f f.injective (fun x y h h' => by
        have h2 := congrFun (congrFun hg 2) (pair x y h)
        have e1 : (pair x y h).trans f = pair (f x) (f y) h' := by
          ext i : 1
          fin_cases i <;> rfl
        change U 2 ((pair x y h).trans f) = rootedAge X.G ((pair x y h).trans g) at h2
        rw [e1] at h2
        rw [h2]
        exact adj_iff_of_rootedAge X.G ((pair x y h).trans g))
      refine X.avoids F hF ⟨⟨⟨fun i => g (idx i), fun {i j} hij => ?_⟩, fun i j hij => ?_⟩⟩
      · have h1 : H.Adj (c i) (c j) := c.toHom.map_adj hij
        rw [← hidx i, ← hidx j, hadj] at h1
        exact h1
      · apply c.injective
        change c i = c j
        rw [← hidx i, ← hidx j, g.injective hij]
    · intro V _ G hG
      obtain ⟨Y, _, L, hL, hLc, ⟨ι⟩⟩ := exists_existentiallyClosed_extension G hG
      let Z : CountableFree C := ⟨Y, inferInstance, L, hL⟩
      obtain ⟨e, he⟩ := huniv Y (ages Z) fun m f => ⟨Z, hLc, f, rfl⟩
      have hadj := adj L e e.injective fun x y h h' => by
        have h2 := congrFun (congrFun he 2) (pair x y h)
        have e1 : (pair x y h).trans e = pair (e x) (e y) h' := by
          ext i : 1
          fin_cases i <;> rfl
        change U 2 ((pair x y h).trans e) = rootedAge L (pair x y h) at h2
        rw [e1] at h2
        rw [h2]
        exact adj_iff_of_rootedAge L (pair x y h)
      exact ⟨SimpleGraph.Embedding.comp (⟨e, hadj _ _⟩ : L ↪g H) ι⟩

end CherlinShelah
