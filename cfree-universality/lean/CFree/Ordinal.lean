module

public import CFree.Statement.Labelled
public import CFree.Theorem3

@[expose] public noncomputable section

universe u

namespace CherlinShelah

namespace OrdinalProof

open SimpleGraph

open scoped Classical in
abbrev ofGraph {m : ℕ} (G : SimpleGraph (Fin m)) : CFree.FinGraph where
  n := m
  adj i j := decide (G.Adj i j)
  symm i j := by simp only [G.adj_comm i j]
  loopless i := by simp

lemma ofGraph_graph {m : ℕ} (G : SimpleGraph (Fin m)) : (ofGraph G).toSimpleGraph = G := by
  classical
  exact CFree.FinGraph.toSimpleGraph_ofSimpleGraph G

lemma ofGraph_adj {m : ℕ} (G : SimpleGraph (Fin m)) (i j : Fin m) :
    (ofGraph G).toSimpleGraph.Adj i j ↔ G.Adj i j :=
  Iff.of_eq (congrArg (fun H : SimpleGraph (Fin m) => H.Adj i j) (ofGraph_graph G))

lemma ofGraph_self (H : CFree.FinGraph) : ofGraph H.toSimpleGraph = H :=
  CFree.FinGraph.ext_iff.mpr
    ⟨rfl, fun i j => Bool.eq_iff_iff.mpr (ofGraph_adj H.toSimpleGraph i j)⟩

def idEmb {m : ℕ} (G : SimpleGraph (Fin m)) : (ofGraph G).toSimpleGraph ↪g G where
  toFun x := x
  inj' _ _ h := h
  map_rel_iff' := fun {a b} => (ofGraph_adj G a b).symm

def finConv (F : FinGraph) : CFree.FinGraph := ofGraph F.graph

lemma finConv_graph (F : FinGraph) : (finConv F).toSimpleGraph = F.graph :=
  ofGraph_graph F.graph

lemma avoidsFin_iff (Cf : List FinGraph) {V : Type*} (G : SimpleGraph V) :
    CFree.AvoidsFin (Cf.map finConv) G ↔ Avoids Cf G := by
  constructor
  · intro h F hF hc
    exact h (finConv F) (List.mem_map_of_mem hF)
      (IsContained.trans ⟨(idEmb F.graph).toCopy⟩ hc)
  · intro h F' hF' hc
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hF'
    refine h F hF (IsContained.trans ?_ hc)
    rw [finConv_graph]
    exact IsContained.rfl

variable {Cf : List FinGraph} {Ci : List (SimpleGraph ℕ)} {α β : Ordinal.{0}}

lemma label_strictAnti (A : CFree.LabeledFinGraph (Cf.map finConv) Ci α) (i : Fin Ci.length)
    (j k : ℕ) (h : j < k)
    (u : (CFree.prefixGraph Ci[i] j).Copy A.graph.toSimpleGraph)
    (v : (CFree.prefixGraph Ci[i] k).Copy A.graph.toSimpleGraph)
    (huv : ∀ x : Fin j, v (Fin.castLE h.le x) = u x) : A.label i k v < A.label i j u := by
  induction h with
  | refl =>
    have hstep := A.dec i j v
    have hw : v.comp (CFree.prefixStepEmb Ci[i] j).toCopy = u := SimpleGraph.Copy.ext huv
    rwa [hw] at hstep
  | @step k h ih =>
    exact (A.dec i k v).trans
      (ih u (v.comp (CFree.prefixStepEmb Ci[i] k).toCopy) fun x => huv x)

def toCh (A : CFree.LabeledFinGraph (Cf.map finConv) Ci α) : FinLabelled Cf Ci α :=
  ⟨A.graph.n,
    { graph := A.graph.toSimpleGraph
      avoids := (avoidsFin_iff Cf _).mp A.avoids
      label := fun i j u => (A.label i j u).toOrd.1
      label_lt := fun i j u => (A.label i j u).toOrd.2
      label_anti := fun i j k h u v huv =>
        Ordinal.ToType.mk.symm.lt_iff_lt.mpr (label_strictAnti A i j k h u v huv) }⟩

def ofCh (B : FinLabelled Cf Ci α) : CFree.LabeledFinGraph (Cf.map finConv) Ci α where
  graph := ofGraph B.2.graph
  avoids := by
    rw [ofGraph_graph]
    exact (avoidsFin_iff Cf _).mpr B.2.avoids
  label i j u :=
    Ordinal.ToType.mk ⟨B.2.label i j ((idEmb B.2.graph).toCopy.comp u), B.2.label_lt _ _ _⟩
  dec i j _ :=
    Ordinal.ToType.mk.lt_iff_lt.mpr
      (B.2.label_anti i j (j + 1) (Nat.lt_succ_self j) _ _ fun _ => rfl)

lemma labelled_ext {V : Type} {A B : Labelled Cf Ci α V} (hg : A.graph = B.graph)
    (hl : ∀ (i : Fin Ci.length) (j : ℕ) (u : (initialSegment (Ci.get i) j).Copy A.graph)
      (v : (initialSegment (Ci.get i) j).Copy B.graph),
      (∀ x, u x = v x) → A.label i j u = B.label i j v) : A = B := by
  rcases A with ⟨gA, avA, lA, ltA, anA⟩
  rcases B with ⟨gB, avB, lB, ltB, anB⟩
  dsimp only at hg hl
  subst hg
  have hfun : lA = lB := by
    funext i j u
    exact hl i j u u fun _ => rfl
  subst hfun
  rfl

lemma ofCh_toCh (A : CFree.LabeledFinGraph (Cf.map finConv) Ci α) : ofCh (toCh A) = A := by
  have hg : (ofCh (toCh A)).graph = A.graph := ofGraph_self A.graph
  apply CFree.LabeledFinGraph.ext_val hg
  intro i j u v huv
  have hw : (idEmb A.graph.toSimpleGraph).toCopy.comp u = v :=
    SimpleGraph.Copy.ext fun x => Fin.ext (huv x)
  refine Eq.trans ?_ (congrArg (A.label i j) hw)
  exact Ordinal.ToType.mk.apply_symm_apply
    (A.label i j ((idEmb A.graph.toSimpleGraph).toCopy.comp u))

lemma toCh_ofCh (B : FinLabelled Cf Ci α) : toCh (ofCh B) = B := by
  obtain ⟨m, L⟩ := B
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply labelled_ext (ofGraph_graph L.graph)
  intro i j u v huv
  have hw : (idEmb L.graph).toCopy.comp u = v := SimpleGraph.Copy.ext huv
  refine Eq.trans ?_ (congrArg (L.label i j) hw)
  exact congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply
    ⟨L.label i j ((idEmb L.graph).toCopy.comp u), L.label_lt _ _ _⟩)

lemma toCh_injective : Function.Injective (toCh (Cf := Cf) (Ci := Ci) (α := α)) :=
  Function.LeftInverse.injective ofCh_toCh

lemma toCh_surjective : Function.Surjective (toCh (Cf := Cf) (Ci := Ci) (α := α)) :=
  Function.RightInverse.surjective toCh_ofCh

lemma isLabelled_iff (A B : CFree.LabeledFinGraph (Cf.map finConv) Ci α)
    (f : A.graph.toSimpleGraph ↪g B.graph.toSimpleGraph) :
    IsLabelled (toCh A).2 (toCh B).2 f ↔
      ∀ (i : Fin Ci.length) (j : ℕ)
        (u : (CFree.prefixGraph Ci[i] j).Copy A.graph.toSimpleGraph),
        B.label i j (f.toCopy.comp u) = A.label i j u := by
  constructor
  · intro h i j u
    exact Ordinal.ToType.mk.symm.injective (Subtype.ext (h i j u))
  · intro h i j u
    exact congrArg (fun z : α.ToType => z.toOrd.1) (h i j u)

def labEmb (A B : CFree.LabeledFinGraph (Cf.map finConv) Ci α)
    (f : A.graph.toSimpleGraph ↪g B.graph.toSimpleGraph)
    (hf : IsLabelled (toCh A).2 (toCh B).2 f) : CFree.LabeledEmb A B :=
  ⟨f, (isLabelled_iff A B f).mp hf⟩

lemma closed_iff (𝒜 : Set (FinLabelled Cf Ci α)) :
    ClosedUnderEmbeddings 𝒜 ↔ CFree.ClosedUnderRestrict (toCh ⁻¹' 𝒜) := by
  constructor
  · intro h A hA m f
    exact h (toCh (A.restrict f)) (toCh A) hA
      ⟨A.graph.restrictEmb f,
        (isLabelled_iff _ _ _).mpr (CFree.LabeledEmb.ofRestrict A f).map_label⟩
  · rintro h A B hB ⟨f, hf⟩
    obtain ⟨A, rfl⟩ := toCh_surjective A
    obtain ⟨B, rfl⟩ := toCh_surjective B
    exact CFree.ClosedUnderRestrict.of_labeledEmb h hB (labEmb A B f hf)

lemma uniqueEmpty_iff (𝒜 : Set (FinLabelled Cf Ci α)) :
    HasUniqueEmpty 𝒜 ↔
      ∃! A : CFree.LabeledFinGraph (Cf.map finConv) Ci α, A ∈ toCh ⁻¹' 𝒜 ∧ A.graph.n = 0 := by
  constructor
  · rintro ⟨B, hB, huniq⟩
    obtain ⟨A, rfl⟩ := toCh_surjective B
    exact ⟨A, hB, fun A' hA' => toCh_injective (huniq (toCh A') hA')⟩
  · rintro ⟨A, hA, huniq⟩
    refine ⟨toCh A, hA, fun B hB => ?_⟩
    obtain ⟨A', rfl⟩ := toCh_surjective B
    exact congrArg toCh (huniq A' hB)

lemma covers_iff (𝒜 : Set (FinLabelled Cf Ci α)) :
    CoversFiniteGraphs 𝒜 ↔
      ∀ H : CFree.FinGraph, CFree.AvoidsFin (Cf.map finConv) H.toSimpleGraph →
        ∃ A ∈ toCh ⁻¹' 𝒜, A.graph = H := by
  constructor
  · intro h H hH
    obtain ⟨L, hL, hmem⟩ := h H.n H.toSimpleGraph ((avoidsFin_iff Cf _).mp hH)
    refine ⟨ofCh ⟨H.n, L⟩, ?_, ?_⟩
    · change toCh (ofCh ⟨H.n, L⟩) ∈ 𝒜
      rwa [toCh_ofCh]
    · change ofGraph L.graph = H
      rw [hL]
      exact ofGraph_self H
  · intro h m G hG
    have hG' : CFree.AvoidsFin (Cf.map finConv) (ofGraph G).toSimpleGraph :=
      CFree.avoidsFin_of_embedding (idEmb G) ((avoidsFin_iff Cf G).mpr hG)
    obtain ⟨A, hA, hAG⟩ := h (ofGraph G) hG'
    have key : ∀ B : FinLabelled Cf Ci α, (ofCh B).graph = ofGraph G →
        ∃ L : Labelled Cf Ci α (Fin m), L.graph = G ∧ B = ⟨m, L⟩ := by
      rintro ⟨k, L⟩ hk
      obtain rfl : k = m := congrArg CFree.FinGraph.n hk
      refine ⟨L, ?_, rfl⟩
      change ofGraph L.graph = ofGraph G at hk
      ext a b
      exact (ofGraph_adj L.graph a b).symm.trans
        ((Bool.eq_iff_iff.mp ((CFree.FinGraph.ext_iff.mp hk).2 a b)).trans (ofGraph_adj G a b))
    obtain ⟨L, hL, hB⟩ := key (toCh A) (by rw [ofCh_toCh]; exact hAG)
    exact ⟨L, hL, hB ▸ hA⟩

lemma amalgamation_iff (𝒜 : Set (FinLabelled Cf Ci α)) :
    HasAmalgamation 𝒜 ↔ CFree.Cond2 (Cf.map finConv) Ci (toCh ⁻¹' 𝒜) := by
  constructor
  · intro h A B₁ B₂ hA hB₁ hB₂ f₁ f₂
    obtain ⟨B, hB, g₁, g₂, hg₁, hg₂, hx⟩ :=
      h (toCh A) (toCh B₁) (toCh B₂) hA hB₁ hB₂ f₁.emb f₂.emb
        ((isLabelled_iff _ _ _).mpr f₁.map_label) ((isLabelled_iff _ _ _).mpr f₂.map_label)
    obtain ⟨D, rfl⟩ := toCh_surjective B
    exact ⟨D, hB, labEmb _ _ g₁ hg₁, labEmb _ _ g₂ hg₂, hx⟩
  · intro h A B₁ B₂ hA hB₁ hB₂ f₁ f₂ hf₁ hf₂
    obtain ⟨A, rfl⟩ := toCh_surjective A
    obtain ⟨B₁, rfl⟩ := toCh_surjective B₁
    obtain ⟨B₂, rfl⟩ := toCh_surjective B₂
    obtain ⟨D, hD, g₁, g₂, hx⟩ :=
      h A B₁ B₂ hA hB₁ hB₂ (labEmb _ _ f₁ hf₁) (labEmb _ _ f₂ hf₂)
    exact ⟨toCh D, hD, g₁.emb, g₂.emb, (isLabelled_iff _ _ _).mpr g₁.map_label,
      (isLabelled_iff _ _ _).mpr g₂.map_label, hx⟩

lemma properRestriction_iff (A A' : CFree.LabeledFinGraph (Cf.map finConv) Ci α) :
    IsProperRestriction (toCh A) (toCh A') ↔
      ∃ h : A.graph.n < A'.graph.n, A'.prefixRestrict h.le = A := by
  constructor
  · rintro ⟨hlt, f, hval, hf⟩
    refine ⟨hlt, ?_⟩
    have h := CFree.LabeledEmb.restrict_eq_of_labeledEmb (labEmb A A' f hf)
    have hemb : (labEmb A A' f hf).emb.toEmbedding = Fin.castLEEmb (Nat.le_of_lt hlt) :=
      Function.Embedding.ext fun x => Fin.ext (hval x)
    rw [hemb] at h
    exact h
  · rintro ⟨hlt, h⟩
    exact ⟨hlt, (CFree.LabeledEmb.ofRestrictEq h).emb, fun _ => rfl,
      (isLabelled_iff _ _ _).mpr (CFree.LabeledEmb.ofRestrictEq h).map_label⟩

lemma prefixRestrict_eq_iff {n : ℕ} (G : SimpleGraph (Fin n)) (H : CFree.FinGraph)
    (h : H.n ≤ n) :
    (ofGraph G).prefixRestrict h = H ↔ H.toSimpleGraph = G.comap (Fin.castLE h) := by
  constructor
  · intro e
    ext i j
    obtain ⟨_, ha⟩ := CFree.FinGraph.ext_iff.mp e
    change H.adj i j = true ↔ G.Adj (Fin.castLE h i) (Fin.castLE h j)
    rw [show H.adj i j = ((ofGraph G).prefixRestrict h).adj i j from (ha i j).symm]
    exact ofGraph_adj G (Fin.castLE h i) (Fin.castLE h j)
  · intro e
    refine CFree.FinGraph.ext_iff.mpr ⟨rfl, fun i j => Bool.eq_iff_iff.mpr ?_⟩
    change (ofGraph G).toSimpleGraph.Adj (Fin.castLE h i) (Fin.castLE h j) ↔
      H.toSimpleGraph.Adj i j
    rw [ofGraph_adj, e]
    rfl

section Tree

variable {𝒜 : Set (FinLabelled Cf Ci α)} {E : ℕ → Option (FinLabelled Cf Ci α)}
  {enum : (toCh ⁻¹' 𝒜 : Set (CFree.LabeledFinGraph (Cf.map finConv) Ci α)) ↪ ℕ} {n : ℕ}

lemma mem_domain (L : Labelled Cf Ci β (Fin n)) (e : ℕ)
    (A : (toCh ⁻¹' 𝒜 : Set (CFree.LabeledFinGraph (Cf.map finConv) Ci α)))
    (hA : E e = some (toCh A.1)) :
    InDomain E L.graph e ↔ e < n ∧
      ∃ h : A.1.graph.n ≤ (ofCh ⟨n, L⟩).graph.n,
        (ofCh ⟨n, L⟩).graph.prefixRestrict h = A.1.graph := by
  constructor
  · rintro ⟨he, B, hB, h, hg⟩
    obtain rfl : B = toCh A.1 := Option.some.inj (hB.symm.trans hA)
    exact ⟨he, h, (prefixRestrict_eq_iff L.graph A.1.graph h).mpr hg⟩
  · rintro ⟨he, h, hg⟩
    exact ⟨he, toCh A.1, hA, h, (prefixRestrict_eq_iff L.graph A.1.graph h).mp hg⟩

lemma exists_of_domain (hE : IsEnumeration 𝒜 E) {G : SimpleGraph (Fin n)} {e : ℕ}
    (h : InDomain E G e) :
    ∃ A : (toCh ⁻¹' 𝒜 : Set (CFree.LabeledFinGraph (Cf.map finConv) Ci α)),
      E e = some (toCh A.1) := by
  obtain ⟨_, B, hB, _⟩ := h
  refine ⟨⟨ofCh B, ?_⟩, ?_⟩
  · change toCh (ofCh B) ∈ 𝒜
    rw [toCh_ofCh]
    exact (hE.1 B).mpr ⟨e, hB⟩
  · rw [toCh_ofCh]
    exact hB

lemma mu_congr_member
    (x : CFree.FailureNode (Cf.map finConv) Ci (toCh ⁻¹' 𝒜) enum β n)
    {A A' : (toCh ⁻¹' 𝒜 : Set (CFree.LabeledFinGraph (Cf.map finConv) Ci α))} (hAA : A = A')
    (he : enum A < n) (h : A.1.graph.n ≤ x.base.graph.n)
    (hg : x.base.graph.prefixRestrict h = A.1.graph)
    (he' : enum A' < n) (h' : A'.1.graph.n ≤ x.base.graph.n)
    (hg' : x.base.graph.prefixRestrict h' = A'.1.graph) :
    x.mu A he h hg = x.mu A' he' h' hg' := by
  subst hAA
  rfl

def Matches (x : CFree.FailureNode (Cf.map finConv) Ci (toCh ⁻¹' 𝒜) enum β n)
    (y : DNode E β n) : Prop :=
  x.base = ofCh ⟨n, y.H⟩ ∧
    ∀ (e : {e // InDomain E y.H.graph e})
      (A : (toCh ⁻¹' 𝒜 : Set (CFree.LabeledFinGraph (Cf.map finConv) Ci α))),
      E e.val = some (toCh A.1) → ∀ (he : enum A < n) (h : A.1.graph.n ≤ x.base.graph.n)
        (hg : x.base.graph.prefixRestrict h = A.1.graph),
        y.mu e = (x.mu A he h hg).toOrd.1

lemma exists_dnode (hE : IsEnumeration 𝒜 E)
    (henum : ∀ A, E (enum A) = some (toCh A.1))
    (x : CFree.FailureNode (Cf.map finConv) Ci (toCh ⁻¹' 𝒜) enum β n) :
    ∃ y : DNode E β n, Matches x y := by
  obtain ⟨L, hL⟩ : ∃ L : Labelled Cf Ci β (Fin n), x.base = ofCh ⟨n, L⟩ := by
    have key : ∀ B : FinLabelled Cf Ci β, B.1 = n →
        ∃ L : Labelled Cf Ci β (Fin n), B = ⟨n, L⟩ := by
      rintro ⟨m, L⟩ (rfl : m = n)
      exact ⟨L, rfl⟩
    obtain ⟨L, hL⟩ := key (toCh x.base) x.base_size
    exact ⟨L, by rw [← hL, ofCh_toCh]⟩
  have hex : ∀ e : {e // InDomain E L.graph e},
      ∃ A : (toCh ⁻¹' 𝒜 : Set (CFree.LabeledFinGraph (Cf.map finConv) Ci α)),
        E e.val = some (toCh A.1) := fun e => exists_of_domain hE e.2
  choose A hA using hex
  have hidx : ∀ e, enum (A e) < n := fun e => by
    rw [hE.2.1 _ _ _ (henum (A e)) (hA e)]
    exact e.2.1
  have hd : ∀ e, ∃ h : (A e).1.graph.n ≤ x.base.graph.n,
      x.base.graph.prefixRestrict h = (A e).1.graph := fun e => by
    rw [hL]
    exact ((mem_domain L e.val (A e) (hA e)).mp e.2).2
  choose hle hg using hd
  refine ⟨
    { H := L
      mu := fun e => (x.mu (A e) (hidx e) (hle e) (hg e)).toOrd.1
      mu_lt := fun e => (x.mu (A e) (hidx e) (hle e) (hg e)).toOrd.2
      mu_anti := ?_ }, hL, ?_⟩
  · intro e e' B B' hB hB' hpr
    obtain rfl : B = toCh (A e).1 := Option.some.inj (hB.symm.trans (hA e))
    obtain rfl : B' = toCh (A e').1 := Option.some.inj (hB'.symm.trans (hA e'))
    obtain ⟨hlt, hres⟩ := (properRestriction_iff _ _).mp hpr
    exact Ordinal.ToType.mk.symm.lt_iff_lt.mpr
      (x.mu_dec (A e) (A e') (hidx e) (hidx e') (hle e) (hle e') (hg e) (hg e') hlt hres)
  · intro e A' hA' he h hg'
    have hAA : A e = A' :=
      Subtype.ext (toCh_injective (Option.some.inj ((hA e).symm.trans hA')))
    exact congrArg (fun z : β.ToType => z.toOrd.1)
      (mu_congr_member x hAA (hidx e) (hle e) (hg e) he h hg')

lemma exists_fnode (hE : IsEnumeration 𝒜 E)
    (henum : ∀ A, E (enum A) = some (toCh A.1)) (y : DNode E β n) :
    ∃ x : CFree.FailureNode (Cf.map finConv) Ci (toCh ⁻¹' 𝒜) enum β n, Matches x y := by
  refine ⟨
    { base := ofCh ⟨n, y.H⟩
      base_size := rfl
      mu := fun A he h hg =>
        Ordinal.ToType.mk
          ⟨y.mu ⟨enum A, (mem_domain y.H _ A (henum A)).mpr ⟨he, h, hg⟩⟩, y.mu_lt _⟩
      mu_dec := fun A A' _ _ _ _ _ _ hlt hres =>
        Ordinal.ToType.mk.lt_iff_lt.mpr
          (y.mu_anti _ _ (toCh A.1) (toCh A'.1) (henum A) (henum A')
            ((properRestriction_iff _ _).mpr ⟨hlt, hres⟩)) }, rfl, ?_⟩
  intro e A hA he h hg
  have heq : e = ⟨enum A, (mem_domain y.H _ A (henum A)).mpr ⟨he, h, hg⟩⟩ :=
    Subtype.ext (hE.2.1 _ _ _ hA (henum A))
  refine (congrArg y.mu heq).trans ?_
  exact (congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨_, y.mu_lt _⟩)).symm

lemma parent_iff (hE : IsEnumeration 𝒜 E)
    (henum : ∀ A, E (enum A) = some (toCh A.1))
    {x : CFree.FailureNode (Cf.map finConv) Ci (toCh ⁻¹' 𝒜) enum β n}
    {x' : CFree.FailureNode (Cf.map finConv) Ci (toCh ⁻¹' 𝒜) enum β (n + 1)}
    {y : DNode E β n} {y' : DNode E β (n + 1)} (hx : Matches x y) (hx' : Matches x' y') :
    (CFree.FailureTree (Cf.map finConv) Ci (toCh ⁻¹' 𝒜) enum β).parent x' = x ↔
      y.IsParent y' := by
  have hn : n ≤ x'.base.graph.n := by
    have := x'.base_size
    omega
  have hbase : x'.base.prefixRestrict hn = x.base ↔
      ∃ f : y.H.graph ↪g y'.H.graph, (∀ z, (f z).val = z.val) ∧ IsLabelled y.H y'.H f := by
    have key := properRestriction_iff (ofCh ⟨n, y.H⟩) (ofCh ⟨n + 1, y'.H⟩)
    rw [toCh_ofCh, toCh_ofCh] at key
    have hcongr : x'.base.prefixRestrict hn =
        (ofCh ⟨n + 1, y'.H⟩).prefixRestrict (Nat.le_succ n) :=
      CFree.LabeledFinGraph.prefixRestrict_congr hx'.1 _ _
    rw [hcongr, hx.1]
    constructor
    · intro h
      exact (key.mpr ⟨Nat.lt_succ_self n, h⟩).2
    · intro h
      obtain ⟨_, h'⟩ := key.mp ⟨Nat.lt_succ_self n, h⟩
      exact h'
  constructor
  · intro h
    refine ⟨hbase.mp (congrArg CFree.FailureNode.base h), fun e e' hee => ?_⟩
    obtain ⟨A, hA⟩ := exists_of_domain hE e.2
    have hA' : E e'.val = some (toCh A.1) := hee ▸ hA
    have he : enum A < n := by
      rw [hE.2.1 _ _ _ (henum A) hA]
      exact e.2.1
    have d : ∃ h : A.1.graph.n ≤ x.base.graph.n,
        x.base.graph.prefixRestrict h = A.1.graph := by
      rw [hx.1]
      exact ((mem_domain y.H e.val A hA).mp e.2).2
    have d' : ∃ h : A.1.graph.n ≤ x'.base.graph.n,
        x'.base.graph.prefixRestrict h = A.1.graph := by
      rw [hx'.1]
      exact ((mem_domain y'.H e'.val A hA').mp e'.2).2
    obtain ⟨h1, g1⟩ := d
    obtain ⟨h2, g2⟩ := d'
    rw [hx.2 e A hA he h1 g1, hx'.2 e' A hA' (Nat.lt_succ_of_lt he) h2 g2]
    subst h
    rfl
  · rintro ⟨hf, hmu⟩
    apply CFree.FailureNode.ext (Cf.map finConv) Ci (hbase.mpr hf)
    intro A he hp hxx hgp hgx
    have h' : A.1.graph.n ≤ x'.base.graph.n := le_trans hp hn
    have hg' : x'.base.graph.prefixRestrict h' = A.1.graph := by
      rw [← x'.base.graph.prefixRestrict_trans hp hn]
      exact hgp
    have dom : InDomain E y.H.graph (enum A) :=
      (mem_domain y.H _ A (henum A)).mpr ⟨he, by rw [← hx.1]; exact ⟨hxx, hgx⟩⟩
    have dom' : InDomain E y'.H.graph (enum A) :=
      (mem_domain y'.H _ A (henum A)).mpr
        ⟨Nat.lt_succ_of_lt he, by rw [← hx'.1]; exact ⟨h', hg'⟩⟩
    change x'.mu A (Nat.lt_succ_of_lt he) h' hg' = x.mu A he hxx hgx
    apply Ordinal.ToType.mk.symm.injective
    apply Subtype.ext
    exact (hx'.2 ⟨enum A, dom'⟩ A (henum A) (Nat.lt_succ_of_lt he) h' hg').symm.trans
      ((hmu ⟨enum A, dom⟩ ⟨enum A, dom'⟩ rfl).symm.trans
        (hx.2 ⟨enum A, dom⟩ A (henum A) he hxx hgx))

lemma wellFounded_iff (hE : IsEnumeration 𝒜 E)
    (henum : ∀ A, E (enum A) = some (toCh A.1)) :
    DWellFounded E β ↔
      IsEmpty (CFree.FailureTree (Cf.map finConv) Ci (toCh ⁻¹' 𝒜) enum β).Branch := by
  constructor
  · intro h
    refine ⟨fun b => h ?_⟩
    have hy := fun n => exists_dnode hE henum (b.1 n)
    choose y hy using hy
    exact ⟨y, fun n => (parent_iff hE henum (hy n) (hy (n + 1))).mp (b.2 n)⟩
  · rintro h ⟨y, hy⟩
    have hx := fun n => exists_fnode (enum := enum) hE henum (y n)
    choose x hx using hx
    exact h.false ⟨x, fun n => (parent_iff hE henum (hx n) (hx (n + 1))).mpr (hy n)⟩

end Tree

lemma isCountableOrd_iff (β : Ordinal.{0}) : CFree.IsCountableOrd β ↔ β < Ordinal.omega 1 := by
  unfold CFree.IsCountableOrd
  rw [← Cardinal.lt_aleph_one_iff, ← Cardinal.ord_aleph, Cardinal.lt_ord]

theorem lift_iff_wellFounded (hα : α < Ordinal.omega 1) (𝒜 : Set (FinLabelled Cf Ci α))
    (hclosed : ClosedUnderEmbeddings 𝒜) (E : ℕ → Option (FinLabelled Cf Ci α))
    (hE : IsEnumeration 𝒜 E) :
    (∀ G : SimpleGraph ℕ, CFree.AvoidsGen (CFree.finInfToGen (Cf.map finConv) Ci) G →
        CFree.LiftableTo (Cf.map finConv) Ci (toCh ⁻¹' 𝒜) G) ↔
      ∀ β : Ordinal.{0}, 0 < β → β < Ordinal.omega 1 → DWellFounded E β := by
  have hex : ∀ A : (toCh ⁻¹' 𝒜 : Set (CFree.LabeledFinGraph (Cf.map finConv) Ci α)),
      ∃ e, E e = some (toCh A.1) := fun A => (hE.1 _).mp A.2
  choose en hen using hex
  have hinj : Function.Injective en := fun A B h =>
    Subtype.ext (toCh_injective (Option.some.inj ((hen A).symm.trans (h ▸ hen B))))
  rw [← CFree.failureTree_wellFounded_iff_all_liftable (Cf.map finConv) Ci
    ((isCountableOrd_iff α).mpr hα) _ ((closed_iff 𝒜).mp hclosed) ⟨en, hinj⟩]
  refine forall_congr' fun β => imp_congr_right fun _ => ?_
  exact imp_congr (isCountableOrd_iff β)
    (wellFounded_iff (enum := ⟨en, hinj⟩) hE hen).symm

lemma exists_enumeration (𝒜 : Set (FinLabelled Cf Ci α)) (h𝒜 : 𝒜.Countable) :
    ∃ E, IsEnumeration 𝒜 E := by
  classical
  have : Countable 𝒜 := h𝒜.to_subtype
  rcases finite_or_infinite 𝒜 with hfin | hinf
  · obtain ⟨k, ⟨eqv⟩⟩ := Finite.exists_equiv_fin 𝒜
    refine ⟨fun m => if h : m < k then some (eqv.symm ⟨m, h⟩).1 else none,
      fun A => ⟨fun hA => ?_, ?_⟩, ?_, ?_⟩
    · refine ⟨(eqv ⟨A, hA⟩).1, ?_⟩
      simp
    · rintro ⟨e, he⟩
      dsimp only at he
      split at he
      · obtain rfl := Option.some.inj he
        exact Subtype.prop _
      · cases he
    · intro e e' A he he'
      dsimp only at he he'
      split at he
      · split at he'
        · have h := Subtype.ext ((Option.some.inj he).trans (Option.some.inj he').symm)
          exact congrArg Fin.val (eqv.symm.injective h)
        · cases he'
      · cases he
    · intro e e' hee h
      dsimp only at h ⊢
      split at h
      · rw [dite_eq_left (by omega)]
        rfl
      · cases h
  · obtain ⟨d⟩ := nonempty_denumerable 𝒜
    let eqv : 𝒜 ≃ ℕ := Denumerable.eqv 𝒜
    refine ⟨fun m => some (eqv.symm m).1, fun A => ⟨fun hA => ?_, ?_⟩, ?_, fun _ _ _ _ => rfl⟩
    · exact ⟨eqv ⟨A, hA⟩, by simp⟩
    · rintro ⟨e, he⟩
      obtain rfl := Option.some.inj he
      exact Subtype.prop _
    · intro e e' A he he'
      exact eqv.symm.injective
        (Subtype.ext ((Option.some.inj he).trans (Option.some.inj he').symm))

lemma criterion_iff (Cf : List FinGraph) (Ci : List (SimpleGraph ℕ)) :
    CFree.Theorem3Criterion (Cf.map finConv) Ci ↔ OrdinalCriterion Cf Ci := by
  constructor
  · rintro ⟨α, hpos, hcnt, S, ⟨h1, h2, h3⟩, hamal, hwf⟩
    let 𝒜 : Set (FinLabelled Cf Ci α) := ofCh ⁻¹' S
    have hS : toCh ⁻¹' 𝒜 = S := by
      ext A
      change ofCh (toCh A) ∈ S ↔ A ∈ S
      rw [ofCh_toCh]
    rw [← hS] at h1 h2 h3 hamal hwf
    have hclosed := (closed_iff 𝒜).mpr h1
    have hα := (isCountableOrd_iff α).mp hcnt
    refine ⟨α, hpos, hα, 𝒜, ⟨hclosed, (uniqueEmpty_iff 𝒜).mpr h2, (covers_iff 𝒜).mpr h3⟩,
      (amalgamation_iff 𝒜).mpr hamal, fun E hE => ?_⟩
    exact (lift_iff_wellFounded hα 𝒜 hclosed E hE).mp
      ((CFree.cond3_iff_all_liftable (Cf.map finConv) Ci hcnt _ h1).mp hwf)
  · rintro ⟨α, hpos, hα, 𝒜, ⟨hclosed, hempty, hcov⟩, hamal, hwf⟩
    have hcnt := (isCountableOrd_iff α).mpr hα
    have : Countable (CFree.LabeledFinGraph (Cf.map finConv) Ci α) :=
      CFree.countable_labeledFinGraph (Cf.map finConv) Ci hcnt
    have h𝒜 : 𝒜.Countable := by
      rw [← Set.image_preimage_eq 𝒜 toCh_surjective]
      exact (Set.to_countable _).image _
    obtain ⟨E, hE⟩ := exists_enumeration 𝒜 h𝒜
    have h1 := (closed_iff 𝒜).mp hclosed
    refine ⟨α, hpos, hcnt, toCh ⁻¹' 𝒜,
      ⟨h1, (uniqueEmpty_iff 𝒜).mp hempty, (covers_iff 𝒜).mp hcov⟩,
      (amalgamation_iff 𝒜).mp hamal, ?_⟩
    exact (CFree.cond3_iff_all_liftable (Cf.map finConv) Ci hcnt _ h1).mpr
      ((lift_iff_wellFounded hα 𝒜 hclosed E hE).mpr (hwf E hE))

lemma avoidsGen_iff (C : List (Σ W : Type u, SimpleGraph W)) (Cf : List FinGraph)
    (Ci : List (SimpleGraph ℕ)) (hC : Represents C Cf Ci) (V : Type) [Countable V]
    (G : SimpleGraph V) :
    CFree.AvoidsGen C G ↔ CFree.AvoidsGen (CFree.finInfToGen (Cf.map finConv) Ci) G := by
  rw [CFree.avoidsGen_finInfToGen_iff, avoidsFin_iff]
  constructor
  · intro h
    refine ⟨fun F hF hc => ?_, fun F hF hc => ?_⟩
    · obtain ⟨X, hX, ⟨φ⟩⟩ := hC.1 F hF
      exact h X hX (IsContained.trans ⟨φ.symm.toCopy⟩ hc)
    · obtain ⟨X, hX, ⟨φ⟩⟩ := hC.2.1 F hF
      exact h X hX (IsContained.trans ⟨φ.symm.toCopy⟩ hc)
  · rintro ⟨hf, hi⟩ X hX ⟨c⟩
    have : Countable X.1 := Function.Injective.countable c.injective
    rcases finite_or_infinite X.1 with hfin | hinf
    · obtain ⟨F, hF, ⟨φ⟩⟩ := hC.2.2.1 X hX hfin
      exact hf F hF (IsContained.trans ⟨φ.toCopy⟩ ⟨c⟩)
    · obtain ⟨F, hF, ⟨φ⟩⟩ := hC.2.2.2 X hX this hinf
      exact hi F hF (IsContained.trans ⟨φ.toCopy⟩ ⟨c⟩)

end OrdinalProof

theorem ordinal (C : List (Σ W : Type u, SimpleGraph W)) (Cf : List FinGraph)
    (Ci : List (SimpleGraph ℕ)) (hC : Represents C Cf Ci) (hCi : Ci ≠ []) :
    HasStrongUniversalGen C ↔ OrdinalCriterion Cf Ci := by
  rw [← OrdinalProof.criterion_iff,
    ← CFree.theorem3_infinite_forbidden (Cf.map OrdinalProof.finConv) Ci hCi]
  exact CFree.hasStrongUniversalGen_congr (OrdinalProof.avoidsGen_iff C Cf Ci hC)

end CherlinShelah
