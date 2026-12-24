module

public import CFree.RootedAge

@[expose] public section

namespace CherlinShelah

open SimpleGraph CFree

variable {C : List FinGraph}

lemma le_maxOrder {F : FinGraph} (hF : F ∈ C) : F.1 ≤ maxOrder C := by
  induction C with
  | nil => cases hF
  | cons F' C ih =>
    rcases List.mem_cons.mp hF with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

instance : Finite (Separation C) :=
  Finite.of_injective (β := Σ i : Fin C.length, Fin (C.get i).1 → Fin 3)
    (fun σ => ⟨σ.idx, σ.part⟩) fun σ τ h => by
      cases σ
      cases τ
      cases h
      rfl

lemma exists_copy_factor {α V W : Type*} {Γ : SimpleGraph α} {G : SimpleGraph V}
    {H : SimpleGraph W} (ι : G ↪g H) (t : Γ.Copy H) (h : ∀ v, t v ∈ Set.range ι) :
    ∃ s : Γ.Copy G, ι.toCopy.comp s = t := by
  choose s hs using h
  refine ⟨⟨⟨s, fun {u v} huv => ι.map_adj_iff.mp ?_⟩, fun u v huv => t.injective ?_⟩,
    Copy.ext hs⟩
  · rw [hs, hs]
    exact t.toHom.map_adj huv
  · change t u = t v
    rw [← hs u, ← hs v]
    exact congrArg ι huv

lemma exists_minimal_transversal {V : Type*} (E : Set (Set V)) (root : Set V) (B : Finset V)
    (hB : IsTransversal E root B) :
    ∃ A ⊆ B, IsTransversal E root A ∧ ∀ A' ⊂ A, ¬ IsTransversal E root A' := by
  induction B using Finset.strongInductionOn
  rename_i B ih
  by_cases h : ∀ A' ⊂ B, ¬ IsTransversal E root A'
  · exact ⟨B, subset_rfl, hB, h⟩
  · push Not at h
    obtain ⟨A', hA', ht⟩ := h
    obtain ⟨A, hA, h1⟩ := ih A' hA' ht
    exact ⟨A, hA.trans hA'.subset, h1⟩

lemma exists_transversal_tree {V : Type*} (E : Set (Set V)) (k r : ℕ)
    (hE : ∀ e ∈ E, ∃ s : Finset V, s.card ≤ k ∧ (s : Set V) = e) (m : ℕ) (B : Finset V)
    (hB : B.card + m = r) :
    ∃ (E' : Finset (Set V)) (T : Finset (Finset V)), (E' : Set (Set V)) ⊆ E ∧
      E'.card ≤ ∑ i ∈ Finset.range (m + 1), k ^ i ∧
      T.card ≤ ∑ i ∈ Finset.range (m + 1), k ^ i ∧
      (∀ B' ∈ T, ∀ e ∈ E, (e ∩ (B' : Set V)).Nonempty) ∧
      ∀ A : Finset V, B ⊆ A → A.card ≤ r → (∀ e ∈ E', (e ∩ (A : Set V)).Nonempty) →
        ∃ B' ∈ T, B' ⊆ A := by
  classical
  induction m generalizing B with
  | zero =>
    by_cases h : ∀ e ∈ E, (e ∩ (B : Set V)).Nonempty
    · refine ⟨∅, {B}, by simp, by simp, by simp, ?_, fun A hA _ _ =>
        ⟨B, Finset.mem_singleton_self B, hA⟩⟩
      intro B' hB'
      rw [Finset.mem_singleton.mp hB']
      exact h
    · push Not at h
      obtain ⟨e, he, hne⟩ := h
      refine ⟨{e}, ∅, by simpa using he, by simp, by simp, by simp, fun A hA hcard hmeet => ?_⟩
      have hAB : B = A := Finset.eq_of_subset_of_card_le hA (by omega)
      have h1 := hmeet e (Finset.mem_singleton_self e)
      rw [← hAB, hne] at h1
      exact absurd h1 Set.not_nonempty_empty
  | succ m ih =>
    by_cases h : ∀ e ∈ E, (e ∩ (B : Set V)).Nonempty
    · have h1 : 1 ≤ ∑ i ∈ Finset.range (m + 1 + 1), k ^ i := by
        rw [geom_sum_succ]
        exact Nat.le_add_left _ _
      refine ⟨∅, {B}, by simp, by simp, by simpa using h1, ?_, fun A hA _ _ =>
        ⟨B, Finset.mem_singleton_self B, hA⟩⟩
      intro B' hB'
      rw [Finset.mem_singleton.mp hB']
      exact h
    · push Not at h
      obtain ⟨e, he, hne⟩ := h
      obtain ⟨s, hsk, hse⟩ := hE e he
      have hcard : ∀ v : s, (insert v.1 B).card + m = r := by
        intro v
        have hv : v.1 ∉ B := fun hv => by
          have h1 : v.1 ∈ e ∩ (B : Set V) := ⟨hse ▸ v.2, hv⟩
          rw [hne] at h1
          exact h1
        rw [Finset.card_insert_of_notMem hv]
        omega
      choose E' T hE' hE'c hTc hT hA using fun v : s => ih (insert v.1 B) (hcard v)
      have hsum : ∀ (β : Type _) [DecidableEq β] (f : s → Finset β),
          (∀ v, (f v).card ≤ ∑ i ∈ Finset.range (m + 1), k ^ i) →
          (s.attach.biUnion f).card ≤ k * ∑ i ∈ Finset.range (m + 1), k ^ i := by
        intro β _ f hf
        refine (Finset.card_biUnion_le_card_mul _ _ _ fun v _ => hf v).trans ?_
        rw [Finset.card_attach]
        exact Nat.mul_le_mul_right _ hsk
      refine ⟨insert e (s.attach.biUnion E'), s.attach.biUnion T, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact he
        · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hx
          exact hE' v hv
      · rw [geom_sum_succ]
        exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hsum _ E' hE'c) 1)
      · rw [geom_sum_succ]
        exact (hsum _ T hTc).trans (Nat.le_add_right _ 1)
      · intro B' hB'
        obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hB'
        exact hT v B' hv
      · intro A hBA hAr hmeet
        obtain ⟨x, hxe, hxA⟩ := hmeet e (Finset.mem_insert_self _ _)
        rw [← hse] at hxe
        obtain ⟨B', hB', hsub⟩ := hA ⟨x, hxe⟩ A (Finset.insert_subset hxA hBA) hAr fun e' he' =>
          hmeet e' (Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨⟨x, hxe⟩, Finset.mem_attach _ _, he'⟩))
        exact ⟨B', Finset.mem_biUnion.mpr ⟨⟨x, hxe⟩, Finset.mem_attach _ _, hB'⟩, hsub⟩

namespace Separation

variable (σ : Separation C)

lemma graph_mem : C.get σ.idx ∈ C := List.get_mem _ _

lemma order_le : (C.get σ.idx).1 ≤ maxOrder C := le_maxOrder σ.graph_mem

lemma ncard_le (T : Set (Fin (C.get σ.idx).1)) : T.ncard ≤ maxOrder C :=
  (Set.ncard_le_ncard (Set.subset_univ T)).trans (by
    rw [Set.ncard_univ, Nat.card_fin]
    exact σ.order_le)

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

lemma exists_finset_of_mem_edges (a : σ.graphS.Copy G) {e : Set V} (he : e ∈ σ.edges G a) :
    ∃ s : Finset V, s.card ≤ maxOrder C ∧ (s : Set V) = e := by
  classical
  obtain ⟨f, _, rfl⟩ := he
  have hfin : (f '' {v : σ.P | v.val ∈ σ.L}).Finite := Set.toFinite _
  refine ⟨hfin.toFinset, ?_, hfin.coe_toFinset⟩
  rw [← Set.ncard_eq_toFinset_card _ hfin]
  refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
  refine (Set.ncard_le_ncard (Set.subset_univ _)).trans ?_
  rw [Set.ncard_univ, Nat.card_coe_set_eq]
  exact σ.ncard_le _

lemma exists_selected_edges (a : σ.graphS.Copy G) :
    ∃ E' : Finset (Set V), (E' : Set (Set V)) ⊆ σ.edges G a ∧ E'.card ≤ hBound C ∧
      (σ.tau G a).Finite ∧ (σ.tau G a).ncard ≤ hBound C ∧
      (∀ A : Finset V, A.card ≤ σ.R.ncard → Disjoint (A : Set V) (Set.range a) →
        (∀ e ∈ E', (e ∩ (A : Set V)).Nonempty) →
          IsTransversal (σ.edges G a) (Set.range a) A) ∧
      ∀ A ∈ σ.tau G a, ∀ x ∈ A, ∃ e ∈ E', x ∈ e := by
  classical
  obtain ⟨E', T, hE', hE'c, hTc, hT, hA⟩ :=
    exists_transversal_tree (σ.edges G a) (maxOrder C) σ.R.ncard
      (fun e he => σ.exists_finset_of_mem_edges a he) σ.R.ncard ∅ (by simp)
  have hle : ∑ i ∈ Finset.range (σ.R.ncard + 1), maxOrder C ^ i ≤ hBound C :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right (σ.ncard_le _) 1))
  have hlast : ∀ A : Finset V, A.card ≤ σ.R.ncard → Disjoint (A : Set V) (Set.range a) →
      (∀ e ∈ E', (e ∩ (A : Set V)).Nonempty) →
        IsTransversal (σ.edges G a) (Set.range a) A := by
    intro A hAc hAd hmeet
    obtain ⟨B, hB, hBA⟩ := hA A (Finset.empty_subset A) hAc hmeet
    refine ⟨hAd, fun e he => (hT B hB e he).mono ?_⟩
    exact Set.inter_subset_inter_right _ (Finset.coe_subset.mpr hBA)
  have hsub : σ.tau G a ⊆ (T : Set (Finset V)) := by
    rintro A ⟨hAc, ⟨hAd, hAm⟩, hmin⟩
    obtain ⟨B, hB, hBA⟩ := hA A (Finset.empty_subset A) hAc fun e he => hAm e (hE' he)
    have hBt : IsTransversal (σ.edges G a) (Set.range a) B :=
      ⟨hAd.mono_left (Finset.coe_subset.mpr hBA), hT B hB⟩
    rcases hBA.eq_or_ssubset with rfl | h
    · exact hB
    · exact absurd hBt (hmin B h)
  refine ⟨E', hE', hE'c.trans hle, T.finite_toSet.subset hsub, ?_, hlast, ?_⟩
  · refine (Set.ncard_le_ncard hsub T.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset]
    exact hTc.trans hle
  · rintro A ⟨hAc, ⟨hAd, hAm⟩, hmin⟩ x hx
    let A' : Finset V := A.filter fun x => ∃ e ∈ E', x ∈ e
    have hA' : A' ⊆ A := Finset.filter_subset _ _
    have ht : IsTransversal (σ.edges G a) (Set.range a) A' := by
      refine hlast A' ((Finset.card_le_card hA').trans hAc)
        (hAd.mono_left (Finset.coe_subset.mpr hA')) fun e he => ?_
      obtain ⟨y, hye, hyA⟩ := hAm e (hE' he)
      exact ⟨y, hye, Finset.mem_filter.mpr ⟨hyA, e, he, hye⟩⟩
    rcases hA'.eq_or_ssubset with h | h
    · rw [← h] at hx
      exact (Finset.mem_filter.mp hx).2
    · exact absurd ht (hmin A' h)

lemma image_mem_edges (ι : G ↪g H) (a : σ.graphS.Copy G) {e : Set V} (he : e ∈ σ.edges G a) :
    ι '' e ∈ σ.edges H (ι.toCopy.comp a) := by
  obtain ⟨f, hf, rfl⟩ := he
  refine ⟨ι.toCopy.comp f, fun v w h => congrArg ι (hf v w h), ?_⟩
  rw [Set.image_image]
  rfl

lemma exists_edge_of_subset_range (ι : G ↪g H) (a : σ.graphS.Copy G) {e : Set W}
    (he : e ∈ σ.edges H (ι.toCopy.comp a)) (h : e ⊆ Set.range ι) :
    ∃ e₀ ∈ σ.edges G a, ι '' e₀ = e := by
  obtain ⟨f, hf, rfl⟩ := he
  have hr : ∀ w : σ.P, f w ∈ Set.range ι := by
    intro w
    by_cases hw : w.val ∈ σ.L
    · exact h ⟨w, hw, rfl⟩
    · have hS : w.val ∈ σ.S := by
        have h2 : σ.part w.val ≠ 2 := w.2
        have h0 : σ.part w.val ≠ 0 := hw
        change σ.part w.val = 1
        omega
      exact ⟨a ⟨w.val, hS⟩, (hf ⟨w.val, hS⟩ w rfl).symm⟩
  obtain ⟨g, hg⟩ := exists_copy_factor ι f hr
  have hg' : ∀ w, ι (g w) = f w := fun w => DFunLike.congr_fun hg w
  refine ⟨g '' {v | v.val ∈ σ.L}, ⟨g, fun v w hvw => ι.injective ?_, rfl⟩, ?_⟩
  · rw [hg']
    exact hf v w hvw
  · rw [Set.image_image]
    exact Set.image_congr fun w _ => hg' w

lemma isTransversal_of_map (ι : G ↪g H) (a : σ.graphS.Copy G) {A : Finset V}
    (h : IsTransversal (σ.edges H (ι.toCopy.comp a)) (Set.range (ι.toCopy.comp a))
      (A.map ι.toEmbedding)) :
    IsTransversal (σ.edges G a) (Set.range a) A := by
  refine ⟨Set.disjoint_left.mpr ?_, fun e he => ?_⟩
  · rintro x hx ⟨v, rfl⟩
    exact Set.disjoint_left.mp h.1 (Finset.mem_map_of_mem ι.toEmbedding hx) ⟨v, rfl⟩
  · obtain ⟨y, ⟨x, hxe, rfl⟩, hy⟩ := h.2 _ (σ.image_mem_edges ι a he)
    exact ⟨x, hxe, (Finset.mem_map' ι.toEmbedding).mp hy⟩

lemma disjoint_map_range (ι : G ↪g H) (a : σ.graphS.Copy G) {A : Finset V}
    (h : Disjoint (A : Set V) (Set.range a)) :
    Disjoint (A.map ι.toEmbedding : Set W) (Set.range (ι.toCopy.comp a)) := by
  refine Set.disjoint_left.mpr ?_
  rintro y hy ⟨v, rfl⟩
  exact Set.disjoint_left.mp h ((Finset.mem_map' ι.toEmbedding).mp hy) ⟨v, rfl⟩

lemma tau_map_of_preserved (ι : G ↪g H) (a : σ.graphS.Copy G)
    (h : ∀ A ∈ σ.tau G a, ∀ e ∈ σ.edges H (ι.toCopy.comp a),
      (e ∩ (A.map ι.toEmbedding : Set W)).Nonempty) :
    σ.tau H (ι.toCopy.comp a) = (fun A => A.map ι.toEmbedding) '' σ.tau G a := by
  classical
  have ht : ∀ A ∈ σ.tau G a, IsTransversal (σ.edges H (ι.toCopy.comp a))
      (Set.range (ι.toCopy.comp a)) (A.map ι.toEmbedding) := fun A hA =>
    ⟨σ.disjoint_map_range ι a hA.2.1.1, h A hA⟩
  ext B
  constructor
  · rintro ⟨hBc, ⟨hBd, hBm⟩, hmin⟩
    let B₀ : Finset V := B.preimage ι ι.injective.injOn
    have hB₀ : B₀.map ι.toEmbedding ⊆ B := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_preimage.mp hx
    have hB₀t : IsTransversal (σ.edges G a) (Set.range a) B₀ := by
      refine ⟨Set.disjoint_left.mpr ?_, fun e he => ?_⟩
      · rintro x hx ⟨v, rfl⟩
        exact Set.disjoint_left.mp hBd (Finset.mem_preimage.mp hx) ⟨v, rfl⟩
      · obtain ⟨y, ⟨x, hxe, rfl⟩, hy⟩ := hBm _ (σ.image_mem_edges ι a he)
        exact ⟨x, hxe, Finset.mem_preimage.mpr hy⟩
    obtain ⟨A, hAB, hAt, hAmin⟩ := exists_minimal_transversal _ _ _ hB₀t
    have hA : A ∈ σ.tau G a := by
      refine ⟨(Finset.card_le_card hAB).trans ?_, hAt, hAmin⟩
      rw [← Finset.card_map ι.toEmbedding]
      exact (Finset.card_le_card hB₀).trans hBc
    have hsub : A.map ι.toEmbedding ⊆ B := (Finset.map_subset_map.mpr hAB).trans hB₀
    rcases hsub.eq_or_ssubset with h' | h'
    · exact ⟨A, hA, h'⟩
    · exact absurd (ht A hA) (hmin _ h')
  · rintro ⟨A, hA, rfl⟩
    refine ⟨by simpa using hA.1, ht A hA, fun B hB hBt => ?_⟩
    obtain ⟨B₀, hB₀, rfl⟩ := Finset.subset_map_iff.mp hB.subset
    exact hA.2.2 B₀ (Finset.map_ssubset_map.mp hB) (σ.isTransversal_of_map ι a hBt)

lemma empty_mem_tau_iff (a : σ.graphS.Copy G) : ∅ ∈ σ.tau G a ↔ σ.edges G a = ∅ := by
  constructor
  · intro h
    refine Set.eq_empty_of_forall_notMem fun e he => ?_
    obtain ⟨x, _, hx⟩ := h.2.1.2 e he
    exact absurd hx (by simp)
  · intro h
    refine ⟨by simp, ⟨by simp, fun e he => ?_⟩,
      fun B hB => absurd hB (Finset.not_ssubset_empty B)⟩
    rw [h] at he
    exact absurd he (Set.notMem_empty e)

def swap : Separation C where
  idx := σ.idx
  part v := Equiv.swap 0 2 (σ.part v)
  left_nonempty := by
    obtain ⟨v, hv⟩ := σ.right_nonempty
    exact ⟨v, by rw [hv]; decide⟩
  right_nonempty := by
    obtain ⟨v, hv⟩ := σ.left_nonempty
    exact ⟨v, by rw [hv]; decide⟩
  no_edge u v hu hv h := by
    have h2 : ∀ x : Fin 3, Equiv.swap 0 2 x = 0 → x = 2 := by decide
    have h0 : ∀ x : Fin 3, Equiv.swap 0 2 x = 2 → x = 0 := by decide
    exact σ.no_edge v u (h0 _ hv) (h2 _ hu) h.symm

lemma mem_swap_P {v : Fin (C.get σ.idx).1} : v ∈ σ.swap.P ↔ σ.part v ≠ 0 := by
  have h : ∀ x : Fin 3, Equiv.swap 0 2 x ≠ 2 ↔ x ≠ 0 := by decide
  exact h (σ.part v)

lemma mem_swap_S {v : Fin (C.get σ.idx).1} : v ∈ σ.swap.S ↔ v ∈ σ.S := by
  have h : ∀ x : Fin 3, Equiv.swap 0 2 x = 1 ↔ x = 1 := by decide
  exact h (σ.part v)

def swapCopy (a : σ.graphS.Copy G) : σ.swap.graphS.Copy G where
  toHom :=
    { toFun := fun v => a ⟨v.1, σ.mem_swap_S.mp v.2⟩
      map_rel' := fun h => a.toHom.map_adj h }
  injective' _ _ h := Subtype.ext (by exact congrArg (fun w : σ.S => w.1) (a.injective h))

lemma range_swapCopy (a : σ.graphS.Copy G) : Set.range (σ.swapCopy a) = Set.range a := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨⟨v.1, σ.mem_swap_S.mpr v.2⟩, rfl⟩

lemma exists_mem_tau_subset (hG : Avoids C G) (a : σ.graphS.Copy G) (q : σ.swap.graphP.Copy G)
    (hq : ∀ (v : σ.S) (w : σ.swap.P), w.val = v.val → q w = a v) :
    ∃ A ∈ σ.tau G a, ∀ x ∈ A, ∃ w : σ.swap.P, w.val ∈ σ.R ∧ q w = x := by
  classical
  have hfin : (q '' {w : σ.swap.P | w.val ∈ σ.R}).Finite := Set.toFinite _
  have hmem : ∀ x, x ∈ hfin.toFinset ↔ ∃ w : σ.swap.P, w.val ∈ σ.R ∧ q w = x := fun x =>
    hfin.mem_toFinset
  have hRP : ∀ v, σ.part v = 2 → v ∈ σ.swap.P := fun v hv =>
    σ.mem_swap_P.mpr (by rw [hv]; decide)
  have hSP : ∀ v, σ.part v = 1 → v ∈ σ.swap.P := fun v hv =>
    σ.mem_swap_P.mpr (by rw [hv]; decide)
  have hcard : hfin.toFinset.card ≤ σ.R.ncard := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact Set.ncard_le_ncard_of_injOn Subtype.val
      (fun w (hw : w.val ∈ σ.R) => hw) Subtype.val_injective.injOn (Set.toFinite _) |>
      (Set.ncard_image_le (Set.toFinite _)).trans
  have hdis : Disjoint (hfin.toFinset : Set V) (Set.range a) := by
    refine Set.disjoint_left.mpr ?_
    rintro x hx ⟨v, rfl⟩
    obtain ⟨w, hw, he⟩ := (hmem _).mp hx
    have h1 := hq v ⟨v.1, hSP v.1 v.2⟩ rfl
    have h2 : w.val = v.val := congrArg Subtype.val (q.injective (he.trans h1.symm))
    have h3 : σ.part v.val = 2 := h2 ▸ hw
    have h4 : σ.part v.val = 1 := v.2
    rw [h4] at h3
    exact absurd h3 (by decide)
  have htrans : IsTransversal (σ.edges G a) (Set.range a) hfin.toFinset := by
    refine ⟨hdis, fun e he => ?_⟩
    obtain ⟨f, hf, rfl⟩ := he
    by_contra hne
    let c : Fin (C.get σ.idx).1 → V := fun u =>
      if h : σ.part u = 2 then q ⟨u, hRP u h⟩ else f ⟨u, h⟩
    have c2 : ∀ u (h : σ.part u = 2), c u = q ⟨u, hRP u h⟩ := fun u h => dite_eq_left h
    have cn : ∀ u (h : σ.part u ≠ 2), c u = f ⟨u, h⟩ := fun u h => dite_eq_right h
    have h3 : ∀ x : Fin 3, x ≠ 2 → x ≠ 0 → x = 1 := by decide
    have cS : ∀ u (h : σ.part u = 1), c u = q ⟨u, hSP u h⟩ := by
      intro u h
      have h' : σ.part u ≠ 2 := by rw [h]; decide
      rw [cn u h']
      exact (hf ⟨u, h⟩ ⟨u, h'⟩ rfl).trans (hq ⟨u, h⟩ ⟨u, hSP u h⟩ rfl).symm
    have cross : ∀ u v, σ.part u = 2 → σ.part v ≠ 2 → (C.get σ.idx).graph.Adj u v →
        G.Adj (c u) (c v) := by
      intro u v hu hv huv
      have h1 : σ.part v = 1 := h3 _ hv fun h0 => σ.no_edge v u h0 hu huv.symm
      rw [c2 u hu, cS v h1]
      exact q.toHom.map_adj huv
    have mix : ∀ u v, σ.part u = 2 → σ.part v ≠ 2 → c u ≠ c v := by
      intro u v hu hv huv
      by_cases h0 : σ.part v = 0
      · refine hne ⟨c u, ?_, (hmem _).mpr ⟨⟨u, hRP u hu⟩, hu, (c2 u hu).symm⟩⟩
        exact ⟨⟨v, hv⟩, h0, ((cn v hv).symm.trans huv.symm)⟩
      · have h1 : σ.part v = 1 := h3 _ hv h0
        rw [c2 u hu, cS v h1] at huv
        have h2 : u = v := congrArg Subtype.val (q.injective huv)
        exact hv (h2 ▸ hu)
    refine hG _ σ.graph_mem ⟨⟨⟨c, fun {u v} huv => ?_⟩, fun u v huv => ?_⟩⟩
    · by_cases hu : σ.part u = 2
      · by_cases hv : σ.part v = 2
        · rw [c2 u hu, c2 v hv]
          exact q.toHom.map_adj huv
        · exact cross u v hu hv huv
      · by_cases hv : σ.part v = 2
        · exact (cross v u hv hu huv.symm).symm
        · rw [cn u hu, cn v hv]
          exact f.toHom.map_adj huv
    · change c u = c v at huv
      by_cases hu : σ.part u = 2
      · by_cases hv : σ.part v = 2
        · rw [c2 u hu, c2 v hv] at huv
          exact congrArg Subtype.val (q.injective huv)
        · exact absurd huv (mix u v hu hv)
      · by_cases hv : σ.part v = 2
        · exact absurd huv.symm (mix v u hv hu)
        · rw [cn u hu, cn v hv] at huv
          exact congrArg Subtype.val (f.injective huv)
  obtain ⟨A, hA, hAt, hAmin⟩ := exists_minimal_transversal _ _ _ htrans
  exact ⟨A, ⟨(Finset.card_le_card hA).trans hcard, hAt, hAmin⟩, fun x hx => (hmem x).mp (hA hx)⟩

lemma fixed_of_existentiallyClosed (hG : IsExistentiallyClosed C G) (a : σ.graphS.Copy G) :
    σ.Fixed G a := by
  classical
  intro W _ H hH ι
  refine σ.tau_map_of_preserved ι a fun A hA e he => ?_
  obtain ⟨f, hf, rfl⟩ := he
  by_contra hne
  let T : Finset V := Finset.univ.image a ∪ A
  let z : Fin T.card ↪ V := T.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hz : ∀ x (hx : x ∈ T), z (T.equivFin ⟨x, hx⟩) = x := fun x hx =>
    congrArg Subtype.val (T.equivFin.symm_apply_apply ⟨x, hx⟩)
  let S : Finset W := Finset.univ.image f ∪ T.map ι.toEmbedding
  have hfS : ∀ w, f w ∈ S := fun w =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))
  have hzS : ∀ i, z.trans ι.toEmbedding i ∈ S := fun i =>
    Finset.mem_union_right _ (Finset.mem_map_of_mem _ (T.equivFin.symm i).2)
  have hR := inducedRooted_mem H (z.trans ι.toEmbedding) S hzS
  rw [← hG W H hH ι T.card z] at hR
  obtain ⟨g, hg⟩ := hR
  let β := inducedRootedEmbedding H (z.trans ι.toEmbedding) S hzS
  let τ := toInducedRooted H (z.trans ι.toEmbedding) S hzS
  have hβτ : ∀ y, β (τ y) = y.1 := fun y =>
    congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨y.1, y.2⟩)
  let k : σ.graphP.Copy (H.induce (S : Set W)) :=
    { toHom :=
        { toFun := fun w => ⟨f w, hfS w⟩
          map_rel' := fun h => f.toHom.map_adj h }
      injective' := fun _ _ h => f.injective (congrArg Subtype.val h) }
  let f' : σ.graphP.Copy G := (g.toCopy.comp τ.toCopy).comp k
  have hroot : ∀ x (hx : x ∈ T) w, f w = ι x ↔ f' w = x := by
    intro x hx w
    have h1 : β ((inducedRooted H (z.trans ι.toEmbedding) S hzS).root (T.equivFin ⟨x, hx⟩)) =
        ι x :=
      (inducedRootedEmbedding_root _ _ _ _ _).trans (congrArg ι (hz x hx))
    have h2 : β (τ (k w)) = f w := hβτ _
    have h3 : g ((inducedRooted H (z.trans ι.toEmbedding) S hzS).root (T.equivFin ⟨x, hx⟩)) = x :=
      (hg _).trans (hz x hx)
    constructor
    · intro h
      have h4 : τ (k w) = (inducedRooted H (z.trans ι.toEmbedding) S hzS).root
          (T.equivFin ⟨x, hx⟩) := β.injective (h2.trans (h.trans h1.symm))
      change g (τ (k w)) = x
      rw [h4, h3]
    · intro h
      have h4 : τ (k w) = (inducedRooted H (z.trans ι.toEmbedding) S hzS).root
          (T.equivFin ⟨x, hx⟩) := g.injective (h.trans h3.symm)
      rw [← h2, h4, h1]
  have haT : ∀ v, a v ∈ T := fun v =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have he : f' '' {v | v.val ∈ σ.L} ∈ σ.edges G a :=
    ⟨f', fun v w h => (hroot _ (haT v) w).mp (hf v w h), rfl⟩
  obtain ⟨x, ⟨w, hw, hwx⟩, hxA⟩ := hA.2.1.2 _ he
  refine hne ⟨ι x, ⟨w, hw, ?_⟩, Finset.mem_map_of_mem ι.toEmbedding hxA⟩
  exact (hroot x (Finset.mem_union_right _ hxA) w).mpr hwx

lemma exists_identification {V : Type} [Countable V] {G : SimpleGraph V}
    (a : σ.graphS.Copy G) (hfix : σ.Fixed G a) {A : Finset V} (hA : A ∈ σ.tau G a) (m : ℕ)
    (g : σ.P → Option V) (ginj : ∀ w w' x, g w = some x → g w' = some x → w = w')
    (gS : ∀ (v : σ.S) (w : σ.P), w.val = v.val → g w = some (a v))
    (gA : ∀ w x, w.val ∈ σ.L → g w = some x → x ∉ A) (gm : {w | g w = none}.ncard ≤ m) :
    ∃ K : Finset V,
      K.card ≤ maxOrder C * ∑ i ∈ Finset.range (m + 1), maxOrder C ^ (2 * i) ∧
      ∀ {V' W : Type} (G' : SimpleGraph V') (ι : G' ↪g G) (H : SimpleGraph W) (κ : G' ↪g H),
        Avoids C H → ↑K ⊆ Set.range ι → (∀ w x, g w = some x → x ∈ Set.range ι) →
        ∀ f : σ.graphP.Copy H, (∀ w x, g w = some (ι x) → f w = κ x) →
          (∀ w x, w.val ∈ σ.L → ι x ∈ A → f w ≠ κ x) → False := by
  classical
  induction m using Nat.strong_induction_on generalizing g with
  | _ m ih =>
    by_cases hedge : ∃ w w' x y, σ.graphP.Adj w w' ∧ g w = some x ∧ g w' = some y ∧ ¬ G.Adj x y
    · obtain ⟨w, w', x, y, hww, hx, hy, hxy⟩ := hedge
      refine ⟨∅, by simp, fun G' ι H κ _ _ hr f hf _ => hxy ?_⟩
      obtain ⟨x', rfl⟩ := hr w x hx
      obtain ⟨y', rfl⟩ := hr w' y hy
      have h1 := f.toHom.map_adj hww
      change H.Adj (f w) (f w') at h1
      rw [hf w x' hx, hf w' y' hy, κ.map_adj_iff] at h1
      exact ι.map_adj_iff.mpr h1
    push Not at hedge
    let U : Type := {w : σ.P // g w = none}
    let Gp : SimpleGraph (V ⊕ U) :=
      { Adj := fun p q => match p, q with
          | .inl x, .inl y => G.Adj x y
          | .inr u, .inr u' => σ.graphP.Adj u.1 u'.1
          | .inl x, .inr u => ∃ w, g w = some x ∧ σ.graphP.Adj w u.1
          | .inr u, .inl x => ∃ w, g w = some x ∧ σ.graphP.Adj w u.1
        symm := ⟨fun p q h => by
          rcases p with x | u <;> rcases q with y | u'
          · exact G.adj_symm h
          · exact h
          · exact h
          · exact σ.graphP.adj_symm h⟩
        loopless := ⟨fun p h => by
          rcases p with x | u
          · exact G.irrefl h
          · exact σ.graphP.irrefl h⟩ }
    let e : σ.P → V ⊕ U := fun w =>
      if h : g w = none then .inr ⟨w, h⟩ else .inl ((g w).get (Option.isSome_iff_ne_none.mpr h))
    have en : ∀ w (h : g w = none), e w = .inr ⟨w, h⟩ := fun w h => dite_eq_left h
    have es : ∀ w x, g w = some x → e w = .inl x := by
      intro w x h
      have h' : g w ≠ none := by simp [h]
      simp only [e, dite_eq_right h']
      exact congrArg Sum.inl (Option.get_of_mem _ h)
    let ecopy : σ.graphP.Copy Gp :=
      { toHom :=
          { toFun := e
            map_rel' := by
              intro w w' h
              rcases hw : g w with _ | x <;> rcases hw' : g w' with _ | y
              · rw [en w hw, en w' hw']
                exact h
              · rw [en w hw, es w' y hw']
                exact ⟨w', hw', h.symm⟩
              · rw [es w x hw, en w' hw']
                exact ⟨w, hw, h⟩
              · rw [es w x hw, es w' y hw']
                exact hedge w w' x y h hw hw' }
        injective' := by
          intro w w' h
          change e w = e w' at h
          rcases hw : g w with _ | x <;> rcases hw' : g w' with _ | y
          · rw [en w hw, en w' hw'] at h
            exact congrArg Subtype.val (Sum.inr.inj h)
          · rw [en w hw, es w' y hw'] at h
            exact (Sum.inr_ne_inl h).elim
          · rw [es w x hw, en w' hw'] at h
            exact (Sum.inl_ne_inr h).elim
          · rw [es w x hw, es w' y hw'] at h
            exact ginj w w' x hw (Sum.inl.inj h ▸ hw') }
    let inlE : G ↪g Gp := ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩
    have hnot : ¬ Avoids C Gp := by
      intro hGp
      have h1 : A.map inlE.toEmbedding ∈ σ.tau Gp (inlE.toCopy.comp a) := by
        rw [hfix (V ⊕ U) Gp hGp inlE]
        exact ⟨A, hA, rfl⟩
      have h2 : ecopy '' {v | v.val ∈ σ.L} ∈ σ.edges Gp (inlE.toCopy.comp a) :=
        ⟨ecopy, fun v w h => es w _ (gS v w h), rfl⟩
      obtain ⟨y, ⟨w, hw, rfl⟩, hy⟩ := h1.2.1.2 _ h2
      obtain ⟨x, hx, hxe⟩ := Finset.mem_map.mp hy
      change Sum.inl x = e w at hxe
      rcases hgw : g w with _ | x'
      · rw [en w hgw] at hxe
        exact Sum.inl_ne_inr hxe
      · rw [es w x' hgw] at hxe
        exact gA w x' hw hgw (Sum.inl.inj hxe ▸ hx)
    simp only [Avoids, not_forall] at hnot
    obtain ⟨F, hF, hc⟩ := hnot
    obtain ⟨c⟩ := not_not.mp hc
    let O : Finset V := (Finset.univ.image c).preimage Sum.inl Sum.inl_injective.injOn
    have hO : ∀ x, x ∈ O ↔ ∃ i, c i = .inl x := fun x => by simp [O]
    have hOc : O.card ≤ maxOrder C := by
      have h1 : O.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ Finset.univ.image c := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
        exact Finset.mem_preimage.mp hx
      have h2 := Finset.card_le_card h1
      rw [Finset.card_map] at h2
      refine h2.trans (Finset.card_image_le.trans ?_)
      rw [Finset.card_univ, Fintype.card_fin]
      exact le_maxOrder hF
    have hsub : ∀ p : Fin F.1 × V, ∃ Kp : Finset V,
        Kp.card ≤ maxOrder C * ∑ i ∈ Finset.range m, maxOrder C ^ (2 * i) ∧
        ∀ u : U, c p.1 = .inr u → p.2 ∉ A → (∀ w, g w ≠ some p.2) →
          ∀ {V' W : Type} (G' : SimpleGraph V') (ι : G' ↪g G) (H : SimpleGraph W)
            (κ : G' ↪g H), Avoids C H → ↑Kp ⊆ Set.range ι →
            (∀ w x, Function.update g u.1 (some p.2) w = some x → x ∈ Set.range ι) →
            ∀ f : σ.graphP.Copy H,
              (∀ w x, Function.update g u.1 (some p.2) w = some (ι x) → f w = κ x) →
              (∀ w x, w.val ∈ σ.L → ι x ∈ A → f w ≠ κ x) → False := by
      rintro ⟨i, o⟩
      by_cases h : ∃ u : U, c i = .inr u ∧ o ∉ A ∧ ∀ w, g w ≠ some o
      swap
      · exact ⟨∅, by simp, fun u h1 h2 h3 => absurd ⟨u, h1, h2, h3⟩ h⟩
      obtain ⟨u, hu, hoA, hog⟩ := h
      have hlt : {w | Function.update g u.1 (some o) w = none}.ncard <
          {w | g w = none}.ncard := by
        refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
        refine (Set.ssubset_iff_of_subset fun w hw => ?_).mpr ⟨u.1, u.2, by simp⟩
        rcases eq_or_ne w u.1 with rfl | hne
        · exact u.2
        · simpa [Function.update_of_ne hne] using hw
      have hm : {w | g w = none}.ncard ≤ m := gm
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hup : ∀ w x, Function.update g u.1 (some o) w = some x →
          (w = u.1 ∧ x = o) ∨ (w ≠ u.1 ∧ g w = some x) := by
        intro w x h
        rcases eq_or_ne w u.1 with rfl | hne
        · rw [Function.update_self] at h
          exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
        · rw [Function.update_of_ne hne] at h
          exact Or.inr ⟨hne, h⟩
      obtain ⟨Kp, hKc, hK⟩ := ih m' (Nat.lt_succ_self _) (Function.update g u.1 (some o))
        (fun w w' x h h' => by
          rcases hup w x h with ⟨rfl, rfl⟩ | ⟨_, h1⟩ <;>
            rcases hup w' x h' with ⟨rfl, h3⟩ | ⟨_, h2⟩
          · rfl
          · exact absurd h2 (hog _)
          · exact absurd (h3 ▸ h1) (hog _)
          · exact ginj w w' x h1 h2)
        (fun v w hvw => by
          have hne : w ≠ u.1 := by
            rintro rfl
            have h1 := gS v _ hvw
            rw [u.2] at h1
            exact Option.some_ne_none _ h1.symm
          rw [Function.update_of_ne hne]
          exact gS v w hvw)
        (fun w x hw h => by
          rcases hup w x h with ⟨_, rfl⟩ | ⟨_, h1⟩
          · exact hoA
          · exact gA w x hw h1)
        (by omega)
      refine ⟨Kp, hKc, fun u' hu' _ _ => ?_⟩
      obtain rfl : u = u' := Sum.inr.inj (hu.symm.trans hu')
      exact hK
    choose Kp hKc hK using hsub
    refine ⟨O ∪ (Finset.univ ×ˢ O).biUnion Kp, ?_, ?_⟩
    · have h1 : (Finset.univ ×ˢ O : Finset (Fin F.1 × V)).card ≤ maxOrder C * maxOrder C := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul (le_maxOrder hF) hOc
      refine (Finset.card_union_le _ _).trans ?_
      refine (Nat.add_le_add hOc ((Finset.card_biUnion_le_card_mul _ _ _ fun p _ => hKc p).trans
        (Nat.mul_le_mul_right _ h1))).trans (le_of_eq ?_)
      have h2 : ∑ i ∈ Finset.range (m + 1), maxOrder C ^ (2 * i) =
          maxOrder C * maxOrder C * (∑ i ∈ Finset.range m, maxOrder C ^ (2 * i)) + 1 := by
        rw [Finset.sum_range_succ', Finset.mul_sum, Nat.mul_zero, pow_zero]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h2]
      ring
    · intro V' W G' ι H κ hH hKr hr f hf hfA
      have hOr : ∀ x ∈ O, x ∈ Set.range ι := fun x hx => hKr (Finset.mem_union_left _ hx)
      have hφ : ∀ i, ∃ y : W, (∃ x, c i = .inl (ι x) ∧ y = κ x) ∨
          (∃ u : U, c i = .inr u ∧ y = f u.1) := by
        intro i
        rcases h : c i with x | u
        · obtain ⟨x', rfl⟩ := hOr x ((hO x).mpr ⟨i, h⟩)
          exact ⟨κ x', Or.inl ⟨x', rfl, rfl⟩⟩
        · exact ⟨f u.1, Or.inr ⟨u, rfl, rfl⟩⟩
      choose φ hφ using hφ
      by_cases hid : ∃ (j : Fin F.1) (u : U) (x : V') (i : Fin F.1),
          c i = .inl (ι x) ∧ c j = .inr u ∧ f u.1 = κ x
      · obtain ⟨j, u, x, i, hi, hj, hfu⟩ := hid
        have huL : u.1.val ∈ σ.L := by
          have h3 : ∀ y : Fin 3, y ≠ 2 → y ≠ 1 → y = 0 := by decide
          refine h3 _ u.1.2 fun h1 => ?_
          have h2 := gS ⟨u.1.val, h1⟩ u.1 rfl
          rw [u.2] at h2
          exact Option.some_ne_none _ h2.symm
        have hoA : ι x ∉ A := fun h => hfA u.1 x huL h hfu
        have hog : ∀ w, g w ≠ some (ι x) := by
          intro w hw
          have h1 : w = u.1 := f.injective ((hf w x hw).trans hfu.symm)
          rw [h1, u.2] at hw
          exact Option.some_ne_none _ hw.symm
        have hxO : ι x ∈ O := (hO _).mpr ⟨i, hi⟩
        refine hK (j, ι x) u hj hoA hog G' ι H κ hH (fun y hy => hKr ?_) ?_ f ?_ hfA
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨(j, ι x), Finset.mem_product.mpr ⟨Finset.mem_univ _, hxO⟩, hy⟩)
        · intro w y h
          rcases eq_or_ne w u.1 with rfl | hne
          · rw [Function.update_self] at h
            exact ⟨x, Option.some.inj h⟩
          · rw [Function.update_of_ne hne] at h
            exact hr w y h
        · intro w y h
          rcases eq_or_ne w u.1 with rfl | hne
          · rw [Function.update_self] at h
            rw [← ι.injective (Option.some.inj h)]
            exact hfu
          · rw [Function.update_of_ne hne] at h
            exact hf w y h
      · refine hH F hF ⟨⟨⟨φ, fun {i j} hij => ?_⟩, fun i j hij => ?_⟩⟩
        · have h1 : Gp.Adj (c i) (c j) := c.toHom.map_adj hij
          rcases hφ i with ⟨x, hi, ei⟩ | ⟨u, hi, ei⟩ <;>
            rcases hφ j with ⟨y, hj, ej⟩ | ⟨u', hj, ej⟩ <;> rw [ei, ej] <;> rw [hi, hj] at h1
          · exact κ.map_adj_iff.mpr (ι.map_adj_iff.mp h1)
          · obtain ⟨w, hw, hwu⟩ := h1
            rw [← hf w x hw]
            exact f.toHom.map_adj hwu
          · obtain ⟨w, hw, hwu⟩ := h1
            rw [← hf w y hw]
            exact (f.toHom.map_adj hwu).symm
          · exact f.toHom.map_adj h1
        · change φ i = φ j at hij
          apply c.injective
          change c i = c j
          rcases hφ i with ⟨x, hi, ei⟩ | ⟨u, hi, ei⟩ <;>
            rcases hφ j with ⟨y, hj, ej⟩ | ⟨u', hj, ej⟩ <;> rw [ei, ej] at hij
          · rw [hi, hj, κ.injective hij]
          · exact absurd ⟨j, u', x, i, hi, hj, hij.symm⟩ hid
          · exact absurd ⟨i, u, y, j, hj, hi, hij⟩ hid
          · rw [hi, hj, Subtype.ext (f.injective hij)]

lemma exists_fixing_set {V : Type} [Countable V] {G : SimpleGraph V}
    (a : σ.graphS.Copy G) (hfix : σ.Fixed G a) :
    ∃ K : Finset V, K.card ≤ bBound C ∧
      ∀ {V' : Type} (G' : SimpleGraph V') (ι : G' ↪g G) (a' : σ.graphS.Copy G'),
        ι.toCopy.comp a' = a → ↑K ⊆ Set.range ι →
          σ.tau G a = (fun A => A.map ι.toEmbedding) '' σ.tau G' a' ∧ σ.Fixed G' a' := by
  classical
  obtain ⟨E', hE', hE'c, hfin, hcard, hlast, _⟩ := σ.exists_selected_edges a
  have hfs : ∀ e : Set V, ∃ s : Finset V, s.card ≤ maxOrder C ∧ (e ∈ E' → (s : Set V) = e) := by
    intro e
    by_cases he : e ∈ E'
    · obtain ⟨s, hs, hse⟩ := σ.exists_finset_of_mem_edges a (hE' he)
      exact ⟨s, hs, fun _ => hse⟩
    · exact ⟨∅, by simp, fun h => absurd h he⟩
  choose es hesc hes using hfs
  let g : σ.P → Option V := fun w => if h : w.val ∈ σ.S then some (a ⟨w.val, h⟩) else none
  have gsome : ∀ w x, g w = some x → ∃ h : w.val ∈ σ.S, a ⟨w.val, h⟩ = x := by
    intro w x hw
    by_cases h : w.val ∈ σ.S
    · simp only [g, dite_eq_left h] at hw
      exact ⟨h, Option.some.inj hw⟩
    · simp only [g, dite_eq_right h] at hw
      exact (Option.some_ne_none x hw.symm).elim
  have gS : ∀ (v : σ.S) (w : σ.P), w.val = v.val → g w = some (a v) := by
    intro v w h
    have hw : w.val ∈ σ.S := h ▸ v.2
    simp only [g, dite_eq_left hw]
    exact congrArg (fun y => some (a y)) (Subtype.ext h)
  have hid : ∀ A : Finset V, ∃ K : Finset V,
      K.card ≤ maxOrder C * ∑ i ∈ Finset.range (maxOrder C + 1), maxOrder C ^ (2 * i) ∧
      (A ∈ σ.tau G a → ∀ {V' W : Type} (G' : SimpleGraph V') (ι : G' ↪g G) (H : SimpleGraph W)
        (κ : G' ↪g H), Avoids C H → ↑K ⊆ Set.range ι → (∀ w x, g w = some x → x ∈ Set.range ι) →
        ∀ f : σ.graphP.Copy H, (∀ w x, g w = some (ι x) → f w = κ x) →
          (∀ w x, w.val ∈ σ.L → ι x ∈ A → f w ≠ κ x) → False) := by
    intro A
    by_cases hA : A ∈ σ.tau G a
    swap
    · exact ⟨∅, by simp, fun h => absurd h hA⟩
    obtain ⟨K, hKc, hK⟩ := σ.exists_identification a hfix hA (maxOrder C) g
      (fun w w' x h h' => by
        obtain ⟨_, e⟩ := gsome w x h
        obtain ⟨_, e'⟩ := gsome w' x h'
        exact Subtype.ext (by
          exact congrArg (fun y : σ.S => y.1) (a.injective (e.trans e'.symm))))
      gS
      (fun w x hw h => by
        obtain ⟨h1, _⟩ := gsome w x h
        have h0 : σ.part w.val = 0 := hw
        have h2 : σ.part w.val = 1 := h1
        rw [h0] at h2
        exact absurd h2 (by decide))
      (by
        refine (Set.ncard_le_ncard (Set.subset_univ _)).trans ?_
        rw [Set.ncard_univ, Nat.card_coe_set_eq]
        exact σ.ncard_le _)
    exact ⟨K, hKc, fun _ => hK⟩
  choose KA hKAc hKA using hid
  refine ⟨E'.biUnion es ∪ hfin.toFinset.biUnion KA, ?_, ?_⟩
  · have h1 : (E'.biUnion es).card ≤ hBound C * maxOrder C :=
      (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => hesc e).trans (Nat.mul_le_mul_right _ hE'c)
    have h2 : (hfin.toFinset.biUnion KA).card ≤ hBound C *
        (maxOrder C * ∑ i ∈ Finset.range (maxOrder C + 1), maxOrder C ^ (2 * i)) := by
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun A _ => hKAc A).trans
        (Nat.mul_le_mul_right _ ?_)
      rwa [← Set.ncard_eq_toFinset_card _ hfin]
    refine (Finset.card_union_le _ _).trans ((Nat.add_le_add h1 h2).trans (le_of_eq ?_))
    unfold bBound
    ring
  · intro V' G' ι a' ha hK
    have hav : ∀ v, ι (a' v) = a v := fun v => DFunLike.congr_fun ha v
    have htau : σ.tau G a = (fun A => A.map ι.toEmbedding) '' σ.tau G' a' := by
      rw [← ha]
      refine σ.tau_map_of_preserved ι a' fun A' hA' => ?_
      have ht : IsTransversal (σ.edges G a) (Set.range a) (A'.map ι.toEmbedding) := by
        refine hlast _ (by simpa using hA'.1) (ha ▸ σ.disjoint_map_range ι a' hA'.2.1.1)
          fun e he => ?_
        have hsub : e ⊆ Set.range ι := by
          intro x hx
          rw [← hes e he] at hx
          exact hK (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, he, hx⟩))
        have he' : e ∈ σ.edges G (ι.toCopy.comp a') := ha.symm ▸ hE' he
        obtain ⟨e₀, he₀, rfl⟩ := σ.exists_edge_of_subset_range ι a' he' hsub
        obtain ⟨x, hxe, hxA⟩ := hA'.2.1.2 e₀ he₀
        exact ⟨ι x, ⟨x, hxe, rfl⟩, Finset.mem_map_of_mem ι.toEmbedding hxA⟩
      rw [ha]
      exact ht.2
    refine ⟨htau, fun W _ H hH κ => σ.tau_map_of_preserved κ a' fun A' hA' e he => ?_⟩
    obtain ⟨f, hf, rfl⟩ := he
    by_contra hne
    have hA : A'.map ι.toEmbedding ∈ σ.tau G a := by
      rw [htau]
      exact ⟨A', hA', rfl⟩
    refine hKA _ hA G' ι H κ hH (fun x hx => hK ?_) (fun w x h => ?_) f (fun w x h => ?_)
      fun w x hw hx hfw => ?_
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨_, hfin.mem_toFinset.mpr hA, hx⟩)
    · obtain ⟨h1, rfl⟩ := gsome w x h
      exact ⟨a' ⟨w.val, h1⟩, hav _⟩
    · obtain ⟨h1, e⟩ := gsome w _ h
      have h2 : a' ⟨w.val, h1⟩ = x := ι.injective ((hav _).trans e)
      rw [← h2]
      exact hf _ w rfl
    · have hx' : x ∈ A' := (Finset.mem_map' ι.toEmbedding).mp hx
      exact hne ⟨κ x, ⟨w, hw, hfw⟩, Finset.mem_map_of_mem κ.toEmbedding hx'⟩

end Separation

section Closure

variable {V W X : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph X} {n d d' : ℕ}
  {a : Fin n ↪ V} {b : Fin n ↪ W} {c : Fin n ↪ X}

lemma closureSet_mono (a : Fin n ↪ V) : Monotone (closureSet C G a) :=
  monotone_nat_of_le_succ fun _ => Set.subset_union_left

lemma range_subset_closureSet (a : Fin n ↪ V) (d : ℕ) : Set.range a ⊆ closureSet C G a d :=
  closureSet_mono a (Nat.zero_le d)

lemma Recorded.mono (h : d ≤ d') {σ : Separation C} {s : σ.graphS.Copy G}
    (hs : Recorded C G a d σ s) : Recorded C G a d' σ s :=
  let ⟨j, hj, h'⟩ := hs
  ⟨j, lt_of_lt_of_le hj h, h'⟩

lemma Recorded.range_subset {σ : Separation C} {s : σ.graphS.Copy G}
    (hs : Recorded C G a d σ s) : Set.range s ⊆ closureSet C G a d :=
  let ⟨_, hj, h⟩ := hs
  h.trans (closureSet_mono a hj.le)

lemma Recorded.tau_subset {σ : Separation C} {s : σ.graphS.Copy G}
    (hs : Recorded C G a d σ s) {A : Finset V} (hA : A ∈ σ.tau G s) :
    ↑A ⊆ closureSet C G a d := by
  obtain ⟨j, hj, h⟩ := hs
  exact fun v hv => closureSet_mono a (Nat.succ_le_of_lt hj) (Or.inr ⟨σ, s, h, A, hA, hv⟩)

lemma finite_card_pairs (Y : Set V) [Finite Y] :
    Finite {p : Σ σ : Separation C, σ.graphS.Copy G // Set.range p.2 ⊆ Y} ∧
      Nat.card {p : Σ σ : Separation C, σ.graphS.Copy G // Set.range p.2 ⊆ Y} ≤
        Nat.card (Separation C) * (Nat.card Y + 1) ^ maxOrder C := by
  classical
  have : Fintype (Separation C) := Fintype.ofFinite _
  let f : {p : Σ σ : Separation C, σ.graphS.Copy G // Set.range p.2 ⊆ Y} →
      Σ σ : Separation C, σ.S → Y := fun p => ⟨p.1.1, fun v => ⟨p.1.2 v, p.2 ⟨v, rfl⟩⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨σ, s⟩, hs⟩ ⟨⟨τ, t⟩, ht⟩ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
    subst h1
    have h3 := eq_of_heq h2
    obtain rfl : s = t := Copy.ext fun v => congrArg Subtype.val (congrFun h3 v)
    rfl
  refine ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans ?_⟩
  rw [Nat.card_sigma, Nat.card_eq_fintype_card (α := Separation C), ← smul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [Nat.card_fun]
  refine (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) ?_)
  rw [Nat.card_coe_set_eq]
  exact σ.ncard_le _

lemma finite_ncard_closureStep (Y : Set V) (hY : Y.Finite) (m : ℕ) (hm : Y.ncard ≤ m) :
    (closureStep C G Y).Finite ∧ (closureStep C G Y).ncard ≤
      m + Nat.card (Separation C) * (m + 1) ^ maxOrder C * hBound C * maxOrder C := by
  classical
  have : Finite Y := hY.to_subtype
  obtain ⟨hfin, hcard⟩ := finite_card_pairs (C := C) (G := G) Y
  have : Fintype {p : Σ σ : Separation C, σ.graphS.Copy G // Set.range p.2 ⊆ Y} :=
    Fintype.ofFinite _
  have hU : ∀ p : Σ σ : Separation C, σ.graphS.Copy G, ∃ U : Finset V,
      U.card ≤ hBound C * maxOrder C ∧ ∀ A ∈ p.1.tau G p.2, A ⊆ U := by
    intro p
    obtain ⟨_, _, _, hf, hc, _, _⟩ := p.1.exists_selected_edges p.2
    refine ⟨hf.toFinset.biUnion id, ?_, fun A hA x hx =>
      Finset.mem_biUnion.mpr ⟨A, hf.mem_toFinset.mpr hA, hx⟩⟩
    refine (Finset.card_biUnion_le_card_mul _ _ (maxOrder C) fun A hA => ?_).trans
      (Nat.mul_le_mul_right _ ?_)
    · exact (hf.mem_toFinset.mp hA).1.trans (p.1.ncard_le _)
    · rwa [← Set.ncard_eq_toFinset_card _ hf]
  choose U hUc hU using hU
  let Z : Finset V := hY.toFinset ∪ Finset.univ.biUnion
    fun p : {p : Σ σ : Separation C, σ.graphS.Copy G // Set.range p.2 ⊆ Y} => U p.1
  have hsub : closureStep C G Y ⊆ Z := by
    rintro v (hv | ⟨σ, s, hs, A, hA, hv⟩)
    · exact Finset.mem_union_left _ (hY.mem_toFinset.mpr hv)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨⟨⟨σ, s⟩, hs⟩, Finset.mem_univ _, hU ⟨σ, s⟩ A hA hv⟩)
  refine ⟨Z.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub Z.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · rwa [← Set.ncard_eq_toFinset_card Y hY]
  · refine (Finset.card_biUnion_le_card_mul _ _ (hBound C * maxOrder C) fun p _ =>
      hUc p.1).trans ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.mul_assoc (_ * _)]
    refine Nat.mul_le_mul_right _ (hcard.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.succ_le_succ ?_) _)))
    rwa [Nat.card_coe_set_eq]

lemma finite_ncard_closureSet (a : Fin n ↪ V) (d : ℕ) :
    (closureSet C G a d).Finite ∧ (closureSet C G a d).ncard ≤ xBound C n d := by
  induction d with
  | zero =>
    refine ⟨Set.finite_range a, le_of_eq ?_⟩
    change (Set.range a).ncard = n
    rw [Set.ncard_range_of_injective a.injective, Nat.card_fin]
  | succ d ih => exact finite_ncard_closureStep _ ih.1 _ ih.2

instance (a : Fin n ↪ V) (d : ℕ) : Finite (closureSet C G a d) :=
  (finite_ncard_closureSet a d).1.to_subtype

lemma closureSet_map (ι : G ↪g H) (a : Fin n ↪ V) (d : ℕ)
    (hpres : ∀ j < d, ∀ (σ : Separation C) (s : σ.graphS.Copy G),
      Set.range s ⊆ closureSet C G a j →
      closureSet C H (a.trans ι.toEmbedding) j = ι '' closureSet C G a j →
      σ.tau H (ι.toCopy.comp s) = (fun A => A.map ι.toEmbedding) '' σ.tau G s)
    (j : ℕ) (hj : j ≤ d) :
    closureSet C H (a.trans ι.toEmbedding) j = ι '' closureSet C G a j := by
  induction j with
  | zero => exact Set.range_comp ι a
  | succ j ih =>
    have ih := ih (Nat.le_of_succ_le hj)
    change closureStep C H (closureSet C H (a.trans ι.toEmbedding) j) =
      ι '' closureStep C G (closureSet C G a j)
    have htau : ∀ (σ : Separation C) (s : σ.graphS.Copy G),
        Set.range s ⊆ closureSet C G a j →
          σ.tau H (ι.toCopy.comp s) = (fun A => A.map ι.toEmbedding) '' σ.tau G s :=
      fun σ s hs => hpres j (Nat.lt_of_succ_le hj) σ s hs ih
    rw [ih]
    apply Set.Subset.antisymm
    · rintro y (⟨x, hx, rfl⟩ | ⟨σ, t, ht, A, hA, hy⟩)
      · exact ⟨x, Or.inl hx, rfl⟩
      obtain ⟨s, rfl⟩ := exists_copy_factor ι t fun v => by
        obtain ⟨x, _, hx⟩ := ht ⟨v, rfl⟩
        exact ⟨x, hx⟩
      have hs : Set.range s ⊆ closureSet C G a j := by
        rintro _ ⟨v, rfl⟩
        obtain ⟨x, hx, e⟩ := ht ⟨v, rfl⟩
        exact ι.injective e ▸ hx
      rw [htau σ s hs] at hA
      obtain ⟨B, hB, rfl⟩ := hA
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      exact ⟨x, Or.inr ⟨σ, s, hs, B, hB, hx⟩, rfl⟩
    · rintro _ ⟨x, hx | ⟨σ, s, hs, A, hA, hx⟩, rfl⟩
      · exact Or.inl ⟨x, hx, rfl⟩
      refine Or.inr ⟨σ, ι.toCopy.comp s, ?_, A.map ι.toEmbedding, ?_,
        Finset.mem_map_of_mem ι.toEmbedding hx⟩
      · rintro _ ⟨v, rfl⟩
        exact ⟨s v, hs ⟨v, rfl⟩, rfl⟩
      · rw [htau σ s hs]
        exact ⟨A, hA, rfl⟩

def IsClosureMap (C : List FinGraph) (d : ℕ) {V W : Type*} {n : ℕ} (G : SimpleGraph V)
    (a : Fin n ↪ V) (H : SimpleGraph W) (b : Fin n ↪ W)
    (φ : G.induce (closureSet C G a d) ≃g H.induce (closureSet C H b d)) : Prop :=
  (∀ i x, x.val = a i → (φ x).val = b i) ∧
  (∀ j ≤ d, ∀ x, x.val ∈ closureSet C G a j ↔ (φ x).val ∈ closureSet C H b j) ∧
  ∀ (σ : Separation C) (s : σ.graphS.Copy G) (t : σ.graphS.Copy H),
    Recorded C G a d σ s → (∀ v, ∃ x, x.val = s v ∧ (φ x).val = t v) →
      ∀ (A : Finset V) (B : Finset W), ↑A ⊆ closureSet C G a d → ↑B ⊆ closureSet C H b d →
        (∀ x, x.val ∈ A ↔ (φ x).val ∈ B) → (A ∈ σ.tau G s ↔ B ∈ σ.tau H t)

lemma exists_matching_finset {Y : Set V} {Z : Set W} (e : Y ≃ Z) (A : Finset V) :
    ∃ B : Finset W, ↑B ⊆ Z ∧ ∀ x : Y, x.val ∈ A ↔ (e x).val ∈ B := by
  classical
  refine ⟨(A.subtype (· ∈ Y)).map (e.toEmbedding.trans (Function.Embedding.subtype _)), ?_,
    fun x => ?_⟩
  · intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hy
    exact (e x).2
  · constructor
    · intro hx
      exact Finset.mem_map.mpr ⟨x, Finset.mem_subtype.mpr hx, rfl⟩
    · intro hx
      obtain ⟨y, hy, h⟩ := Finset.mem_map.mp hx
      obtain rfl : y = x := e.injective (Subtype.ext h)
      exact Finset.mem_subtype.mp hy

lemma image_eq_of_matching {Y : Set V} {Z : Set W} (e : Y ≃ Z) (A : Finset V) (B : Finset W)
    (hB : ↑B ⊆ Z) (h : ∀ x : Y, x.val ∈ A ↔ (e x).val ∈ B) :
    (fun x => (e x).val) '' (Subtype.val ⁻¹' (A : Set V)) = (B : Set W) := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h x).mp hx
  · intro hw
    have he : (e (e.symm ⟨w, hB hw⟩)).val = w := by rw [e.apply_symm_apply]
    exact ⟨e.symm ⟨w, hB hw⟩, (h _).mpr (by rw [he]; exact hw), he⟩

lemma IsClosureMap.image_tau {φ : G.induce (closureSet C G a d) ≃g H.induce (closureSet C H b d)}
    (hφ : IsClosureMap C d G a H b φ) (σ : Separation C) (s : σ.graphS.Copy G)
    (t : σ.graphS.Copy H) (hs : Recorded C G a d σ s)
    (hst : ∀ v, ∃ x, x.val = s v ∧ (φ x).val = t v) :
    (fun A : Finset V => (fun x => (φ x).val) '' (Subtype.val ⁻¹' (A : Set V))) '' σ.tau G s =
      (fun B : Finset W => (B : Set W)) '' σ.tau H t := by
  obtain ⟨_, h2, h3⟩ := hφ
  have ht : Recorded C H b d σ t := by
    obtain ⟨j, hj, hsj⟩ := hs
    refine ⟨j, hj, ?_⟩
    rintro _ ⟨v, rfl⟩
    obtain ⟨x, hxs, hxt⟩ := hst v
    rw [← hxt]
    exact (h2 j hj.le x).mp (hxs ▸ hsj ⟨v, rfl⟩)
  ext Z
  constructor
  · rintro ⟨A, hA, rfl⟩
    have hAc := hs.tau_subset hA
    obtain ⟨B, hB, hAB⟩ := exists_matching_finset φ.toEquiv A
    exact ⟨B, (h3 σ s t hs hst A B hAc hB hAB).mp hA,
      (image_eq_of_matching φ.toEquiv A B hB hAB).symm⟩
  · rintro ⟨B, hB, rfl⟩
    have hBc := ht.tau_subset hB
    obtain ⟨A, hA, hBA⟩ := exists_matching_finset φ.toEquiv.symm B
    have hAB : ∀ x, x.val ∈ A ↔ (φ x).val ∈ B := by
      intro x
      have h := hBA (φ x)
      have e : φ.toEquiv.symm (φ x) = x := φ.toEquiv.symm_apply_apply x
      rw [e] at h
      exact h.symm
    exact ⟨A, (h3 σ s t hs hst A B hA hBc hAB).mpr hB,
      image_eq_of_matching φ.toEquiv A B hBc hAB⟩

lemma closureIso_iff : ClosureIso C d G a H b ↔ ∃ φ, IsClosureMap C d G a H b φ := by
  constructor
  · rintro ⟨φ, h1, h2, h3⟩
    refine ⟨φ, h1, h2, fun σ s t hs hst A B hA hB hAB => ?_⟩
    have himg := h3 σ s t hs hst
    have hAB' := image_eq_of_matching φ.toEquiv A B hB hAB
    constructor
    · intro h
      have : (B : Set W) ∈ (fun B : Finset W => (B : Set W)) '' σ.tau H t := by
        rw [← himg, ← hAB']
        exact ⟨A, h, rfl⟩
      obtain ⟨B', hB', e⟩ := this
      exact Finset.coe_injective e ▸ hB'
    · intro h
      have : (B : Set W) ∈ (fun A : Finset V =>
          (fun x => (φ x).val) '' (Subtype.val ⁻¹' (A : Set V))) '' σ.tau G s := by
        rw [himg]
        exact ⟨B, h, rfl⟩
      obtain ⟨A', hA', e⟩ := this
      have hA'c := hs.tau_subset hA'
      suffices A' = A from this ▸ hA'
      have key : ∀ x : closureSet C G a d, x.val ∈ A' ↔ x.val ∈ A := by
        intro x
        rw [hAB x]
        constructor
        · intro hx
          have : (φ x).val ∈ (B : Set W) := by
            rw [← e]
            exact ⟨x, hx, rfl⟩
          exact this
        · intro hx
          have : (φ x).val ∈ (B : Set W) := hx
          rw [← e] at this
          obtain ⟨y, hy, hxy⟩ := this
          obtain rfl : y = x := φ.injective (Subtype.ext hxy)
          exact hy
      ext v
      exact ⟨fun hv => (key ⟨v, hA'c hv⟩).mp hv, fun hv => (key ⟨v, hA hv⟩).mpr hv⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨φ, hφ.1, hφ.2.1, hφ.image_tau⟩

lemma ClosureIso.refl (a : Fin n ↪ V) : ClosureIso C d G a G a := by
  refine closureIso_iff.mpr ⟨RelIso.refl _, fun _ _ h => h, fun _ _ _ => Iff.rfl,
    fun σ s t _ hst A B hA hB hAB => ?_⟩
  obtain rfl : s = t := Copy.ext fun v => by
    obtain ⟨x, h1, h2⟩ := hst v
    exact h1.symm.trans h2
  obtain rfl : A = B := by
    ext v
    exact ⟨fun hv => (hAB ⟨v, hA hv⟩).mp hv, fun hv => (hAB ⟨v, hB hv⟩).mpr hv⟩
  rfl

lemma ClosureIso.symm (h : ClosureIso C d G a H b) : ClosureIso C d H b G a := by
  obtain ⟨φ, h1, h2, h3⟩ := closureIso_iff.mp h
  have happ : ∀ y, φ (φ.symm y) = y := fun y => φ.apply_symm_apply y
  refine closureIso_iff.mpr ⟨φ.symm, fun i y hy => ?_, fun j hj y => ?_,
    fun σ s t hs hst A B hA hB hAB => ?_⟩
  · let x : closureSet C G a d := ⟨a i, range_subset_closureSet a d ⟨i, rfl⟩⟩
    have hx : φ x = y := Subtype.ext ((h1 i x rfl).trans hy.symm)
    rw [← hx, φ.symm_apply_apply]
  · have h := h2 j hj (φ.symm y)
    rw [happ] at h
    exact h.symm
  · have hts : ∀ v, ∃ x, x.val = t v ∧ (φ x).val = s v := by
      intro v
      obtain ⟨y, hys, hyt⟩ := hst v
      exact ⟨φ.symm y, hyt, by rw [happ, hys]⟩
    have ht : Recorded C G a d σ t := by
      obtain ⟨j, hj, hsj⟩ := hs
      refine ⟨j, hj, ?_⟩
      rintro _ ⟨v, rfl⟩
      obtain ⟨x, hxt, hxs⟩ := hts v
      rw [← hxt]
      exact (h2 j hj.le x).mpr (hxs ▸ hsj ⟨v, rfl⟩)
    refine (h3 σ t s ht hts B A hB hA fun x => ?_).symm
    have h := hAB (φ x)
    rw [φ.symm_apply_apply] at h
    exact h.symm

lemma ClosureIso.trans (h : ClosureIso C d G a H b) (h' : ClosureIso C d H b K c) :
    ClosureIso C d G a K c := by
  obtain ⟨φ, h1, h2, h3⟩ := closureIso_iff.mp h
  obtain ⟨ψ, k1, k2, k3⟩ := closureIso_iff.mp h'
  refine closureIso_iff.mpr ⟨RelIso.trans φ ψ, fun i x hx => k1 i _ (h1 i x hx),
    fun j hj x => (h2 j hj x).trans (k2 j hj _), fun σ s u hs hsu A B hA hB hAB => ?_⟩
  have hsm : ∀ v, s v ∈ closureSet C G a d := fun v => hs.range_subset ⟨v, rfl⟩
  let t : σ.graphS.Copy H :=
    { toHom :=
        { toFun := fun v => (φ ⟨s v, hsm v⟩).val
          map_rel' := fun {v w} hvw =>
            φ.map_adj_iff.mpr (show (G.induce _).Adj ⟨s v, hsm v⟩ ⟨s w, hsm w⟩ from
              s.toHom.map_adj hvw) }
      injective' := fun v w hvw => s.injective
        (congrArg Subtype.val (φ.injective (Subtype.ext hvw))) }
  have hst : ∀ v, ∃ x, x.val = s v ∧ (φ x).val = t v := fun v => ⟨⟨s v, hsm v⟩, rfl, rfl⟩
  have ht : Recorded C H b d σ t := by
    obtain ⟨j, hj, hsj⟩ := hs
    refine ⟨j, hj, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact (h2 j hj.le _).mp (hsj ⟨v, rfl⟩)
  have htu : ∀ v, ∃ y, y.val = t v ∧ (ψ y).val = u v := by
    intro v
    obtain ⟨x, hxs, hxu⟩ := hsu v
    obtain rfl : x = ⟨s v, hsm v⟩ := Subtype.ext hxs
    exact ⟨φ ⟨s v, hsm v⟩, rfl, hxu⟩
  obtain ⟨M, hM, hAM⟩ := exists_matching_finset φ.toEquiv A
  refine (h3 σ s t hs hst A M hA hM hAM).trans (k3 σ t u ht htu M B hM hB fun y => ?_)
  obtain ⟨x, rfl⟩ := φ.surjective y
  exact (hAM x).symm.trans (hAB x)

lemma exists_restrict (hd : d ≤ d')
    (φ : G.induce (closureSet C G a d') ≃g H.induce (closureSet C H b d'))
    (hφ : IsClosureMap C d' G a H b φ) :
    ∃ ψ : G.induce (closureSet C G a d) ≃g H.induce (closureSet C H b d),
      IsClosureMap C d G a H b ψ ∧
        ∀ x, (ψ x).val = (φ ⟨x.val, closureSet_mono a hd x.2⟩).val := by
  obtain ⟨h1, h2, h3⟩ := hφ
  have happ : ∀ y, φ (φ.symm y) = y := fun y => φ.apply_symm_apply y
  have back : ∀ y : closureSet C H b d,
      (φ.symm ⟨y.val, closureSet_mono b hd y.2⟩).val ∈ closureSet C G a d := by
    intro y
    refine (h2 d hd _).mpr ?_
    rw [happ]
    exact y.2
  let ψ : G.induce (closureSet C G a d) ≃g H.induce (closureSet C H b d) :=
    { toFun := fun x => ⟨(φ ⟨x.val, closureSet_mono a hd x.2⟩).val, (h2 d hd _).mp x.2⟩
      invFun := fun y => ⟨(φ.symm ⟨y.val, closureSet_mono b hd y.2⟩).val, back y⟩
      left_inv := fun x => Subtype.ext (by
        change (φ.symm (φ ⟨x.val, _⟩)).val = x.val
        rw [φ.symm_apply_apply])
      right_inv := fun y => Subtype.ext (by
        change (φ (φ.symm ⟨y.val, _⟩)).val = y.val
        rw [happ])
      map_rel_iff' := by
        intro x y
        exact φ.map_adj_iff }
  refine ⟨ψ, ⟨fun i x hx => h1 i _ hx,
    fun j hj x => h2 j (hj.trans hd) ⟨x.val, closureSet_mono a hd x.2⟩,
    fun σ s t hs hst A B hA hB hAB => ?_⟩, fun _ => rfl⟩
  refine h3 σ s t (hs.mono hd) (fun v => ?_) A B (hA.trans (closureSet_mono a hd))
    (hB.trans (closureSet_mono b hd)) fun x => ?_
  · obtain ⟨x, hxs, hxt⟩ := hst v
    exact ⟨⟨x.val, closureSet_mono a hd x.2⟩, hxs, hxt⟩
  · constructor
    · intro hx
      exact (hAB ⟨x.val, hA hx⟩).mp hx
    · intro hx
      have hx' : x.val ∈ closureSet C G a d := (h2 d hd x).mpr (hB hx)
      exact (hAB ⟨x.val, hx'⟩).mpr hx

lemma ClosureIso.mono (hd : d ≤ d') (h : ClosureIso C d' G a H b) : ClosureIso C d G a H b := by
  obtain ⟨φ, hφ⟩ := closureIso_iff.mp h
  obtain ⟨ψ, hψ, _⟩ := exists_restrict hd φ hφ
  exact closureIso_iff.mpr ⟨ψ, hψ⟩

lemma closureIso_of_embedding (ι : G ↪g H) (a : Fin n ↪ V) (d : ℕ)
    (hpres : ∀ j < d, ∀ (σ : Separation C) (s : σ.graphS.Copy G),
      Set.range s ⊆ closureSet C G a j →
      closureSet C H (a.trans ι.toEmbedding) j = ι '' closureSet C G a j →
      σ.tau H (ι.toCopy.comp s) = (fun A => A.map ι.toEmbedding) '' σ.tau G s) :
    ClosureIso C d G a H (a.trans ι.toEmbedding) := by
  classical
  have hmap := closureSet_map ι a d hpres
  let e : closureSet C G a d ≃ closureSet C H (a.trans ι.toEmbedding) d :=
    (Equiv.Set.image ι _ ι.injective).trans
      (Equiv.subtypeEquivRight fun x => by rw [hmap d le_rfl])
  have he : ∀ x, (e x).val = ι x.val := fun _ => rfl
  let φ : G.induce (closureSet C G a d) ≃g H.induce (closureSet C H (a.trans ι.toEmbedding) d) :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        exact ι.map_adj_iff }
  refine closureIso_iff.mpr ⟨φ, fun i x hx => congrArg ι hx, fun j hj x => ?_,
    fun σ s t hs hst A B hA hB hAB => ?_⟩
  · change x.val ∈ closureSet C G a j ↔ ι x.val ∈ _
    rw [hmap j hj]
    exact ι.injective.mem_set_image.symm
  · obtain rfl : t = ι.toCopy.comp s := Copy.ext fun v => by
      obtain ⟨x, hxs, hxt⟩ := hst v
      exact hxt.symm.trans (congrArg ι hxs)
    obtain rfl : B = A.map ι.toEmbedding := by
      ext y
      constructor
      · intro hy
        have hy' := hB hy
        rw [hmap d le_rfl] at hy'
        obtain ⟨x, hx, rfl⟩ := hy'
        exact Finset.mem_map_of_mem ι.toEmbedding ((hAB ⟨x, hx⟩).mpr hy)
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
        exact (hAB ⟨x, hA hx⟩).mp hx
    obtain ⟨j, hj, hsj⟩ := hs
    rw [hpres j hj σ s hsj (hmap j hj.le)]
    exact ((Finset.map_injective ι.toEmbedding).mem_set_image).symm

lemma closureIso_of_fixed {V : Type*} {G : SimpleGraph V} {a : Fin n ↪ V}
    (hfix : ∀ (σ : Separation C) (s : σ.graphS.Copy G), Recorded C G a d σ s → σ.Fixed G s)
    {W' : Type} [Countable W'] {H : SimpleGraph W'} (hH : Avoids C H) (ι : G ↪g H) :
    ClosureIso C d G a H (a.trans ι.toEmbedding) :=
  closureIso_of_embedding ι a d fun j hj σ s hs _ => hfix σ s ⟨j, hj, hs⟩ W' H hH ι

end Closure

end CherlinShelah
