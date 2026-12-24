module

public import CFree.RootedAge

@[expose] public section

namespace CherlinShelah

open SimpleGraph CFree

variable {C : List FinGraph}

lemma RootedGraph.Compatible.symm {n : ℕ} {A B : RootedGraph n} (h : A.Compatible C B) :
    B.Compatible C A := by
  obtain ⟨U, K, hK, f, g, hfg⟩ := h
  exact ⟨U, K, hK, g, f, fun i => (hfg i).symm⟩

lemma RootedGraph.Compatible.of_le {n : ℕ} {A A' B B' : RootedGraph n} (hA : A.LE A')
    (hB : B.LE B') (h : A'.Compatible C B') : A.Compatible C B := by
  obtain ⟨U, K, hK, f, g, hfg⟩ := h
  obtain ⟨α, hα⟩ := hA
  obtain ⟨β, hβ⟩ := hB
  refine ⟨U, K, hK, f.comp α, g.comp β, fun i => ?_⟩
  change f (α (A.root i)) = g (β (B.root i))
  rw [hα i, hβ i, hfg i]

def agesContaining (C : List FinGraph) {n : ℕ} (H : RootedGraph n) :
    Set (Set (RootedGraph n)) :=
  {P | P ∈ existentiallyClosedAges C n ∧ H ∈ P}

lemma exists_incompatible_split {n : ℕ} (H : RootedGraph n)
    (hH : ¬ (agesContaining C H).Countable) :
    ∃ H₀ H₁ : RootedGraph n, H.LE H₀ ∧ H.LE H₁ ∧ ¬ H₀.Compatible C H₁ ∧
      ¬ (agesContaining C H₀).Countable ∧ ¬ (agesContaining C H₁).Countable := by
  classical
  let Bad : Set (Set (RootedGraph n)) :=
    ⋃ B ∈ {B : RootedGraph n | H.LE B ∧ (agesContaining C B).Countable}, agesContaining C B
  have hBad : Bad.Countable :=
    Set.Countable.biUnion (Set.to_countable _) fun B hB => hB.2
  have hbig : ¬ (agesContaining C H \ Bad).Countable := fun h =>
    hH ((h.union hBad).mono fun P hP => by
      by_cases hP' : P ∈ Bad
      · exact Or.inr hP'
      · exact Or.inl ⟨hP, hP'⟩)
  have hnt : (agesContaining C H \ Bad).Nontrivial := by
    rw [← Set.not_subsingleton_iff]
    exact fun h => hbig h.finite.countable
  obtain ⟨P₀, hP₀, P₁, hP₁, hne⟩ := hnt
  have enlarge : ∀ P ∈ agesContaining C H \ Bad, ∀ (V : Type) (G : SimpleGraph V)
      (a : Fin n ↪ V), Countable V → Avoids C G → IsExistentiallyClosed C G →
        P = rootedAge G a → ∀ A ∈ rootedAge G a,
          ∃ H' : RootedGraph n, H.LE H' ∧ A.LE H' ∧ ¬ (agesContaining C H').Countable := by
    rintro P ⟨⟨hPT, hHP⟩, hPBad⟩ V G a _ _ _ rfl A ⟨α, hα⟩
    obtain ⟨β, hβ⟩ := hHP
    let s : Finset V := Finset.univ.image α ∪ Finset.univ.image β
    have hαs : ∀ x, α x ∈ s := fun x =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    have hβs : ∀ x, β x ∈ s := fun x =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    have has : ∀ i, a i ∈ s := fun i => hα i ▸ hαs _
    have hHH' := le_inducedRooted G a s has H β hβ hβs
    refine ⟨inducedRooted G a s has, hHH', le_inducedRooted G a s has A α hα hαs, fun h => ?_⟩
    exact hPBad (Set.mem_biUnion (x := inducedRooted G a s has) ⟨hHH', h⟩
      ⟨hPT, inducedRooted_mem G a s has⟩)
  obtain ⟨V₀, G₀, a₀, hV₀, hG₀, hc₀, e₀⟩ := hP₀.1.1
  obtain ⟨V₁, G₁, a₁, hV₁, hG₁, hc₁, e₁⟩ := hP₁.1.1
  have hinc : ¬ ∀ A ∈ rootedAge G₀ a₀, ∀ B ∈ rootedAge G₁ a₁, A.Compatible C B := fun h =>
    hne (by
      rw [e₀, e₁]
      exact (compatibleOver_iff_rootedAge_eq hG₀ hc₀ hc₁ a₀ a₁).mp
        (compatibleOver_of_forall G₀ G₁ a₀ a₁ h))
  push Not at hinc
  obtain ⟨A₀, hA₀, A₁, hA₁, hA⟩ := hinc
  obtain ⟨H₀, hHH₀, hAH₀, hbig₀⟩ := enlarge P₀ hP₀ V₀ G₀ a₀ hV₀ hG₀ hc₀ e₀ A₀ hA₀
  obtain ⟨H₁, hHH₁, hAH₁, hbig₁⟩ := enlarge P₁ hP₁ V₁ G₁ a₁ hV₁ hG₁ hc₁ e₁ A₁ hA₁
  exact ⟨H₀, H₁, hHH₀, hHH₁, fun h => hA (h.of_le hAH₀ hAH₁), hbig₀, hbig₁⟩

private lemma false_of_hasStrongUniversal (hU : HasStrongUniversal C) {n : ℕ}
    (H : List Bool → RootedGraph n) (hav : ∀ s, Avoids C (H s).graph)
    (hH : ∀ s, (H s).LE (H (s ++ [false])) ∧ (H s).LE (H (s ++ [true])) ∧
      ¬ (H (s ++ [false])).Compatible C (H (s ++ [true]))) : False := by
  classical
  obtain ⟨U, K, _, hK, huniv⟩ := hU
  have hstep : ∀ s b, (H s).LE (H (s ++ [b])) := by
    intro s b
    cases b
    exacts [(hH s).1, (hH s).2.1]
  have branch : ∀ x : ℕ → Bool, ∃ r : Fin n → U, ∀ m,
      ∃ α : (H ((List.range m).map x)).graph ↪g K,
        ∀ i, α ((H ((List.range m).map x)).root i) = r i := by
    intro x
    have hsucc : ∀ m, (List.range (m + 1)).map x = (List.range m).map x ++ [x m] := by
      intro m
      simp [List.range_succ]
    have hle : ∀ m, (H ((List.range m).map x)).LE (H ((List.range (m + 1)).map x)) := by
      intro m
      rw [hsucc m]
      exact hstep _ _
    choose f hf using hle
    let ch : GraphChain :=
      { V := fun m => Fin (H ((List.range m).map x)).size
        G := fun m => (H ((List.range m).map x)).graph
        emb := f }
    have hlim : Countable ch.LimitV :=
      @GraphChain.countable_limitV ch fun m =>
        inferInstanceAs (Countable (Fin (H ((List.range m).map x)).size))
    obtain ⟨φ⟩ := huniv ch.LimitV ch.limitGraph (avoids_limit ch fun m => hav _)
    have roots : ∀ m i, ch.toLimit m ((H ((List.range m).map x)).root i) =
        ch.toLimit 0 ((H ((List.range 0).map x)).root i) := by
      intro m i
      induction m with
      | zero => rfl
      | succ m ih =>
        refine Eq.trans ?_ ih
        rw [← hf m i]
        exact ch.toLimit_comp_emb m _
    exact ⟨fun i => φ (ch.toLimit 0 ((H ((List.range 0).map x)).root i)), fun m =>
      ⟨φ.comp (ch.toLimit m), fun i => congrArg φ (roots m i)⟩⟩
  choose r hr using branch
  have hinj : Function.Injective r := by
    intro x y hxy
    by_contra hne
    have hex : ∃ m, x m ≠ y m := Function.ne_iff.mp hne
    let m := Nat.find hex
    have hm : x m ≠ y m := Nat.find_spec hex
    have hpre : (List.range m).map x = (List.range m).map y :=
      List.map_congr_left fun k hk =>
        not_not.mp (Nat.find_min hex (List.mem_range.mp hk))
    have hcomp : (H ((List.range (m + 1)).map x)).Compatible C
        (H ((List.range (m + 1)).map y)) := by
      obtain ⟨α, hα⟩ := hr x (m + 1)
      obtain ⟨β, hβ⟩ := hr y (m + 1)
      exact ⟨U, K, hK, α, β, fun i => by rw [hα, hβ, hxy]⟩
    have ex : (List.range (m + 1)).map x = (List.range m).map x ++ [x m] := by
      simp [List.range_succ]
    have ey : (List.range (m + 1)).map y = (List.range m).map x ++ [y m] := by
      simp [List.range_succ, hpre]
    rw [ex, ey] at hcomp
    have h := (hH ((List.range m).map x)).2.2
    cases hxm : x m <;> cases hym : y m <;> rw [hxm, hym] at hcomp
    · exact hm (hxm.trans hym.symm)
    · exact h hcomp
    · exact h hcomp.symm
    · exact hm (hxm.trans hym.symm)
  have : Countable (ℕ → Bool) := hinj.countable
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨k, hk⟩ := he fun j => !(e j j)
  have h := congrFun hk k
  cases hb : e k k <;> simp [hb] at h

theorem obstructions (C : List FinGraph)
    (hC : ∃ (V : Type) (G : SimpleGraph V), Countable V ∧ Avoids C G) :
    HasStrongUniversal C ↔
      (∀ A B : RootedGraph 0, Avoids C A.graph → Avoids C B.graph → A.Compatible C B) ∧
      ∀ n, 1 ≤ n → ¬ ∃ H : List Bool → RootedGraph n,
        (∀ s, Avoids C (H s).graph) ∧
        ∀ s, (H s).LE (H (s ++ [false])) ∧ (H s).LE (H (s ++ [true])) ∧
          ¬ (H (s ++ [false])).Compatible C (H (s ++ [true])) := by
  classical
  constructor
  · intro hU
    refine ⟨fun A B hA hB => ?_, fun n _ ⟨H, hav, hH⟩ => false_of_hasStrongUniversal hU H hav hH⟩
    obtain ⟨U, K, _, hK, huniv⟩ := hU
    obtain ⟨f⟩ := huniv (Fin A.size) A.graph hA
    obtain ⟨g⟩ := huniv (Fin B.size) B.graph hB
    exact ⟨U, K, hK, f, g, fun i => i.elim0⟩
  · rintro ⟨h1, h2⟩
    rw [hasStrongUniversal_iff_ages]
    refine ⟨?_, fun n hn => ?_⟩
    · obtain ⟨V, G, _, hG⟩ := hC
      obtain ⟨W, _, K, hK, hKc, _⟩ := exists_existentiallyClosed_extension G hG
      let z : Fin 0 ↪ W := Function.Embedding.ofIsEmpty
      have hmem : rootedAge K z ∈ existentiallyClosedAges C 0 :=
        ⟨W, K, z, inferInstance, hK, hKc, rfl⟩
      refine Set.ncard_eq_one.mpr ⟨rootedAge K z, Set.eq_singleton_iff_unique_mem.mpr
        ⟨hmem, fun P hP => ?_⟩⟩
      obtain ⟨V', G', a, _, hG', hG'c, rfl⟩ := hP
      refine (compatibleOver_iff_rootedAge_eq hG' hG'c hKc a z).mp
        (compatibleOver_of_forall G' K a z fun A hA B hB => ?_)
      exact h1 A B (avoids_of_mem_rootedAge hG' hA) (avoids_of_mem_rootedAge hK hB)
    · by_contra hunc
      let R : SimpleGraph (Fin n) → RootedGraph n := fun Γ => ⟨n, Γ, Function.Embedding.refl _⟩
      have hcover : existentiallyClosedAges C n ⊆ ⋃ Γ, agesContaining C (R Γ) := by
        intro P hP
        have hP' := hP
        obtain ⟨V, G, a, _, _, _, e⟩ := hP'
        refine Set.mem_iUnion.mpr ⟨G.comap a, hP, ?_⟩
        rw [e]
        exact ⟨⟨a, Iff.rfl⟩, fun _ => rfl⟩
      have hsome : ∃ Γ, ¬ (agesContaining C (R Γ)).Countable := by
        by_contra h
        push Not at h
        exact hunc ((Set.countable_iUnion h).mono hcover)
      obtain ⟨Γ, hΓ⟩ := hsome
      let Big := {B : RootedGraph n // ¬ (agesContaining C B).Countable}
      have split : ∀ B : Big, ∃ next : Bool → Big,
          B.1.LE (next false).1 ∧ B.1.LE (next true).1 ∧
            ¬ (next false).1.Compatible C (next true).1 := by
        intro B
        obtain ⟨H₀, H₁, l₀, l₁, hinc, b₀, b₁⟩ := exists_incompatible_split B.1 B.2
        exact ⟨fun b => cond b ⟨H₁, b₁⟩ ⟨H₀, b₀⟩, l₀, l₁, hinc⟩
      choose next hnext using split
      let T : List Bool → Big := fun s => s.foldl next ⟨R Γ, hΓ⟩
      have hT : ∀ s b, T (s ++ [b]) = next (T s) b := by
        intro s b
        simp [T]
      refine h2 n hn ⟨fun s => (T s).1, fun s => ?_, fun s => ?_⟩
      · have hne : (agesContaining C (T s).1).Nonempty :=
          Set.nonempty_iff_ne_empty.mpr fun h => (T s).2 (h ▸ Set.countable_empty)
        obtain ⟨P, ⟨V, G, a, _, hG, _, e⟩, hmem⟩ := hne
        rw [e] at hmem
        exact avoids_of_mem_rootedAge hG hmem
      · dsimp only
        rw [hT, hT]
        exact hnext (T s)

end CherlinShelah
