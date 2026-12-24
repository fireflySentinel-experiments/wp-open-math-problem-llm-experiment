module

public import CFree.Amalgam
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace CFree.Transfer

variable {X V W : Type*}

def Tame (m : ℕ) (G : SimpleGraph V) (col : V → Option X) : Prop :=
  G.CliqueFree m ∧ ∀ x Q, G.IsNClique (m - 1) Q → ∃ v ∈ Q, col v ≠ some x

lemma isNClique_map {m : ℕ} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    {Q : Finset V} (hQ : G.IsNClique m Q) : H.IsNClique m (Q.map f.toEmbedding) := by
  refine ⟨?_, by rw [Finset.card_map, hQ.card_eq]⟩
  intro a ha b hb hab
  obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
  exact f.map_adj_iff.mpr (hQ.isClique ha' hb' fun h => hab (h ▸ rfl))

lemma Tame.of_embedding {m : ℕ} {G : SimpleGraph V} {H : SimpleGraph W} {col : V → Option X}
    {col' : W → Option X} (f : G ↪g H) (hcol : ∀ v, col' (f v) = col v)
    (h : Tame m H col') : Tame m G col := by
  refine ⟨fun Q hQ => h.1 _ (isNClique_map f hQ), fun x Q hQ => ?_⟩
  obtain ⟨w, hw, hwx⟩ := h.2 x _ (isNClique_map f hQ)
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
  exact ⟨v, hv, fun hc => hwx ((hcol v).trans hc)⟩

abbrev Label (X : Type) : ℕ → Type
  | 1 => Option X
  | 2 => Prop
  | _ => PUnit

section Encoding

variable {X : Type}

def encode (G : SimpleGraph V) (col : V → Option X) : LStr (Label X) V
  | 0, _ => PUnit.unit
  | 1, z => col (z 0)
  | 2, z => G.Adj (z 0) (z 1)
  | _ + 3, _ => PUnit.unit

def single (v : V) : Fin 1 ↪ V := ⟨fun _ => v, fun _ _ _ => Subsingleton.elim _ _⟩

def pair {u v : V} (h : u ≠ v) : Fin 2 ↪ V :=
  ⟨![u, v], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

def graphOf (S : LStr (Label X) V) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => ∃ h : u ≠ v, S 2 (pair h)

def colourOf (S : LStr (Label X) V) (v : V) : Option X := S 1 (single v)

lemma comap_encode (G : SimpleGraph V) (col : V → Option X) (f : W ↪ V) :
    (encode G col).comap f = encode (G.comap f) (fun w => col (f w)) := by
  funext k z
  match k, z with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | _ + 3, _ => rfl

lemma graphOf_encode_comap {S : LStr (Label X) W} {G : SimpleGraph V} {col : V → Option X}
    (f : V ↪ W) (h : S.comap f = encode G col) :
    (∀ u v, (graphOf S).Adj (f u) (f v) ↔ G.Adj u v) ∧ ∀ v, colourOf S (f v) = col v := by
  have h2 : ∀ u v (huv : f u ≠ f v), S 2 (pair huv) = G.Adj u v := by
    intro u v huv
    have huv' : u ≠ v := fun e => huv (e ▸ rfl)
    have h' := congrFun (congrFun h 2) (pair huv')
    have e : (pair huv').trans f = pair huv := by
      ext i
      fin_cases i <;> rfl
    change S 2 ((pair huv').trans f) = G.Adj u v at h'
    rwa [e] at h'
  refine ⟨fun u v => ?_, fun v => ?_⟩
  · simp only [graphOf, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, ⟨huv, hs⟩ | ⟨hvu, hs⟩⟩
      · rwa [h2 u v huv] at hs
      · rw [h2 v u hvu] at hs
        exact hs.symm
    · intro hadj
      have hne : f u ≠ f v := fun e => hadj.ne (f.injective e)
      exact ⟨hne, Or.inl ⟨hne, by rwa [h2 u v hne]⟩⟩
  · exact congrFun (congrFun h 1) (single v)

lemma amalgam {m n₁ n₂ k : ℕ} {G₀ : SimpleGraph (Fin k)}
    {c₀ : Fin k → Option X} {G₁ : SimpleGraph (Fin n₁)} {c₁ : Fin n₁ → Option X}
    {G₂ : SimpleGraph (Fin n₂)} {c₂ : Fin n₂ → Option X} (f₁ : Fin k ↪ Fin n₁)
    (f₂ : Fin k ↪ Fin n₂) (a₁ : G₁.comap f₁ = G₀) (a₂ : G₂.comap f₂ = G₀)
    (b₁ : ∀ a, c₁ (f₁ a) = c₀ a) (b₂ : ∀ a, c₂ (f₂ a) = c₀ a) (t₁ : Tame m G₁ c₁)
    (t₂ : Tame m G₂ c₂) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (c : Fin n → Option X) (g₁ : Fin n₁ ↪ Fin n)
      (g₂ : Fin n₂ ↪ Fin n), Tame m G c ∧ G.comap g₁ = G₁ ∧ (∀ x, c (g₁ x) = c₁ x) ∧
        G.comap g₂ = G₂ ∧ (∀ y, c (g₂ y) = c₂ y) ∧ f₁.trans g₁ = f₂.trans g₂ := by
  classical
  let R := {y : Fin n₂ // y ∉ Set.range f₂}
  let T := Fin n₁ ⊕ R
  let h₂ : Fin n₂ → T := fun y =>
    if h : y ∈ Set.range f₂ then Sum.inl (f₁ h.choose) else Sum.inr ⟨y, h⟩
  have h₂f : ∀ a, h₂ (f₂ a) = Sum.inl (f₁ a) := by
    intro a
    have h : f₂ a ∈ Set.range f₂ := ⟨a, rfl⟩
    have e : h.choose = a := f₂.injective h.choose_spec
    simp only [h₂, dite_eq_left h, e]
  have h₂r : ∀ y (h : y ∉ Set.range f₂), h₂ y = Sum.inr ⟨y, h⟩ := fun y h => dite_eq_right h
  have h₂inj : Function.Injective h₂ := by
    intro y y' h
    by_cases hy : y ∈ Set.range f₂
    · obtain ⟨a, rfl⟩ := hy
      by_cases hy' : y' ∈ Set.range f₂
      · obtain ⟨a', rfl⟩ := hy'
        rw [h₂f, h₂f] at h
        rw [f₁.injective (Sum.inl_injective h)]
      · rw [h₂f, h₂r _ hy'] at h
        exact absurd h Sum.inl_ne_inr
    · by_cases hy' : y' ∈ Set.range f₂
      · obtain ⟨a', rfl⟩ := hy'
        rw [h₂f, h₂r _ hy] at h
        exact absurd h Sum.inr_ne_inl
      · rw [h₂r _ hy, h₂r _ hy'] at h
        exact congrArg Subtype.val (Sum.inr_injective h)
  let i₁ : Fin n₁ ↪ T := ⟨Sum.inl, Sum.inl_injective⟩
  let i₂ : Fin n₂ ↪ T := ⟨h₂, h₂inj⟩
  let H : SimpleGraph T := G₁.map i₁ ⊔ G₂.map i₂
  let c : T → Option X := Sum.elim c₁ fun y => c₂ y.val
  have hc₁ : ∀ x, c (i₁ x) = c₁ x := fun _ => rfl
  have hc₂ : ∀ y, c (i₂ y) = c₂ y := by
    intro y
    change c (h₂ y) = c₂ y
    by_cases hy : y ∈ Set.range f₂
    · obtain ⟨a, rfl⟩ := hy
      rw [h₂f, b₂]
      exact b₁ a
    · rw [h₂r _ hy]
      rfl
  have hcommon : ∀ x y, i₁ x = i₂ y → ∃ a, x = f₁ a ∧ y = f₂ a := by
    intro x y h
    by_cases hy : y ∈ Set.range f₂
    · obtain ⟨a, rfl⟩ := hy
      exact ⟨a, Sum.inl_injective (h.trans (h₂f a)), rfl⟩
    · exact absurd (h.trans (h₂r _ hy)) Sum.inl_ne_inr
  have hagree : ∀ a a', G₁.Adj (f₁ a) (f₁ a') ↔ G₂.Adj (f₂ a) (f₂ a') := by
    intro a a'
    have e₁ : G₁.Adj (f₁ a) (f₁ a') ↔ G₀.Adj a a' := by rw [← a₁]; rfl
    have e₂ : G₂.Adj (f₂ a) (f₂ a') ↔ G₀.Adj a a' := by rw [← a₂]; rfl
    rw [e₁, e₂]
  have m₁ : ∀ x x', (G₁.map i₁).Adj (i₁ x) (i₁ x') ↔ G₁.Adj x x' := fun _ _ =>
    SimpleGraph.map_adj_apply
  have m₂ : ∀ y y', (G₂.map i₂).Adj (i₂ y) (i₂ y') ↔ G₂.Adj y y' := fun _ _ =>
    SimpleGraph.map_adj_apply
  have r₁ : ∀ x x', H.Adj (i₁ x) (i₁ x') ↔ G₁.Adj x x' := by
    intro x x'
    refine ⟨fun h => ?_, fun h => Or.inl ((m₁ _ _).mpr h)⟩
    rcases h with h | h
    · exact (m₁ _ _).mp h
    · obtain ⟨_, y, y', hy, e, e'⟩ := h
      obtain ⟨a, rfl, rfl⟩ := hcommon _ _ e.symm
      obtain ⟨a', rfl, rfl⟩ := hcommon _ _ e'.symm
      exact (hagree a a').mpr hy
  have r₂ : ∀ y y', H.Adj (i₂ y) (i₂ y') ↔ G₂.Adj y y' := by
    intro y y'
    refine ⟨fun h => ?_, fun h => Or.inr ((m₂ _ _).mpr h)⟩
    rcases h with h | h
    · obtain ⟨_, x, x', hx, e, e'⟩ := h
      obtain ⟨a, rfl, rfl⟩ := hcommon _ _ e
      obtain ⟨a', rfl, rfl⟩ := hcommon _ _ e'
      exact (hagree a a').mp hx
    · exact (m₂ _ _).mp h
  have hcover : ∀ t : T, t ∈ Set.range i₁ ∨ t ∈ Set.range i₂ := by
    rintro (x | y)
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨y.val, h₂r _ y.2⟩
  have hside : ∀ Q : Finset T, H.IsClique Q →
      (∀ t ∈ Q, t ∈ Set.range i₁) ∨ ∀ t ∈ Q, t ∈ Set.range i₂ := by
    intro Q hQ
    by_contra h
    rw [not_or] at h
    obtain ⟨h1, h2⟩ := h
    push Not at h1 h2
    obtain ⟨u, hu, hu1⟩ := h1
    obtain ⟨v, hv, hv2⟩ := h2
    have huv : u ≠ v := by
      intro e
      subst e
      exact (hcover u).elim hu1 hv2
    rcases hQ hu hv huv with h | h
    · obtain ⟨_, x, x', _, e, _⟩ := h
      exact hu1 ⟨x, e⟩
    · obtain ⟨_, y, y', _, _, e'⟩ := h
      exact hv2 ⟨y', e'⟩
  have hpull : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n ↪ T),
      (∀ x x', H.Adj (i x) (i x') ↔ G.Adj x x') → ∀ (s : ℕ) (Q : Finset T), H.IsNClique s Q →
        (∀ t ∈ Q, t ∈ Set.range i) → G.IsNClique s (Q.preimage i i.injective.injOn) := by
    intro n G i hi s Q hQ hrange
    refine ⟨fun a ha b hb hab => ?_, ?_⟩
    · rw [Finset.coe_preimage] at ha hb
      exact (hi a b).mp (hQ.isClique ha hb fun e => hab (i.injective e))
    · rw [Finset.card_preimage, Finset.filter_true_of_mem hrange, hQ.card_eq]
  have htame : Tame m H c := by
    refine ⟨fun Q hQ => ?_, fun x Q hQ => ?_⟩
    · rcases hside Q hQ.isClique with h | h
      · exact t₁.1 _ (hpull G₁ i₁ r₁ _ Q hQ h)
      · exact t₂.1 _ (hpull G₂ i₂ r₂ _ Q hQ h)
    · rcases hside Q hQ.isClique with h | h
      · obtain ⟨v, hv, hvx⟩ := t₁.2 x _ (hpull G₁ i₁ r₁ _ Q hQ h)
        rw [Finset.mem_preimage] at hv
        exact ⟨i₁ v, hv, by rwa [hc₁]⟩
      · obtain ⟨v, hv, hvx⟩ := t₂.2 x _ (hpull G₂ i₂ r₂ _ Q hQ h)
        rw [Finset.mem_preimage] at hv
        exact ⟨i₂ v, hv, by rwa [hc₂]⟩
  let e : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let E : H ≃g H.map e.toEmbedding := SimpleGraph.Iso.map e H
  have hE : ∀ s t, (H.map e.toEmbedding).Adj (e s) (e t) ↔ H.Adj s t := fun s t =>
    E.map_adj_iff
  refine ⟨Fintype.card T, H.map e.toEmbedding, fun t => c (e.symm t), i₁.trans e.toEmbedding,
    i₂.trans e.toEmbedding, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Tame.of_embedding E.symm.toEmbedding (fun v => ?_) htame
    rfl
  · ext x x'
    exact (hE _ _).trans (r₁ x x')
  · intro x
    change c (e.symm (e (i₁ x))) = c₁ x
    rw [e.symm_apply_apply, hc₁]
  · ext y y'
    exact (hE _ _).trans (r₂ y y')
  · intro y
    change c (e.symm (e (i₂ y))) = c₂ y
    rw [e.symm_apply_apply, hc₂]
  · ext a : 1
    change e (i₁ (f₁ a)) = e (i₂ (f₂ a))
    exact congrArg e (h₂f a).symm

lemma exists_coloured [Countable X] {m : ℕ} (hm : 2 ≤ m) :
    ∃ (W : Type) (_ : Countable W) (H : SimpleGraph W) (c : W → Option X), Tame m H c ∧
      ∀ (V : Type) [Countable V] (G : SimpleGraph V) (col : V → Option X), Tame m G col →
        ∃ e : G ↪g H, ∀ v, c (e v) = col v := by
  classical
  let 𝒜 : Set (Σ n : ℕ, LStr (Label X) (Fin n)) :=
    {A | ∃ (G : SimpleGraph (Fin A.1)) (col : Fin A.1 → Option X),
      Tame m G col ∧ A.2 = encode G col}
  have hmem : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (col : Fin n → Option X), Tame m G col →
      (⟨n, encode G col⟩ : Σ n : ℕ, LStr (Label X) (Fin n)) ∈ 𝒜 :=
    fun n G col h => ⟨G, col, h, rfl⟩
  have hcnt : 𝒜.Countable := by
    refine Set.Countable.mono ?_ (Set.countable_range
      fun p : Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Option X) =>
        (⟨p.1, encode p.2.1 p.2.2⟩ : Σ n : ℕ, LStr (Label X) (Fin n)))
    rintro ⟨n, S⟩ ⟨G, col, _, hS⟩
    exact ⟨⟨n, G, col⟩, congrArg (Sigma.mk n) hS.symm⟩
  have hres : ∀ B ∈ 𝒜, ∀ (n : ℕ) (f : Fin n ↪ Fin B.1),
      (⟨n, B.2.comap f⟩ : Σ n : ℕ, LStr (Label X) (Fin n)) ∈ 𝒜 := by
    rintro ⟨k, S⟩ ⟨G, col, ht, hS⟩ n f
    change S = encode G col at hS
    rw [hS, comap_encode]
    exact hmem _ _ _ (ht.of_embedding (SimpleGraph.Embedding.comap f G) fun _ => rfl)
  have hempty : Tame m (⊥ : SimpleGraph (Fin 0)) (fun _ => (none : Option X)) := by
    have h : ∀ s, 0 < s → ∀ Q : Finset (Fin 0), ¬ (⊥ : SimpleGraph (Fin 0)).IsNClique s Q := by
      intro s hs Q hQ
      have := hQ.card_eq
      rw [Finset.eq_empty_of_isEmpty Q, Finset.card_empty] at this
      omega
    exact ⟨fun Q hQ => h m (by omega) Q hQ, fun _ Q hQ => absurd hQ (h _ (by omega) Q)⟩
  have huniq : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A.1 = 0 → B.1 = 0 → A = B := by
    rintro ⟨a, S⟩ _ ⟨b, S'⟩ _ (rfl : a = 0) (rfl : b = 0)
    refine congrArg (Sigma.mk 0) ?_
    funext k z
    match k, z with
    | 0, _ => exact Subsingleton.elim (α := PUnit) _ _
    | 1, z => exact Fin.elim0 (z 0)
    | 2, z => exact Fin.elim0 (z 0)
    | _ + 3, _ => exact Subsingleton.elim (α := PUnit) _ _
  have hap : ∀ A ∈ 𝒜, ∀ B₁ ∈ 𝒜, ∀ B₂ ∈ 𝒜,
      ∀ (f₁ : Fin A.1 ↪ Fin B₁.1) (f₂ : Fin A.1 ↪ Fin B₂.1),
        B₁.2.comap f₁ = A.2 → B₂.2.comap f₂ = A.2 →
          ∃ D ∈ 𝒜, ∃ (g₁ : Fin B₁.1 ↪ Fin D.1) (g₂ : Fin B₂.1 ↪ Fin D.1),
            D.2.comap g₁ = B₁.2 ∧ D.2.comap g₂ = B₂.2 ∧ f₁.trans g₁ = f₂.trans g₂ := by
    rintro ⟨k, S₀⟩ ⟨G₀, c₀, _, h₀⟩ ⟨n₁, S₁⟩ ⟨G₁, c₁, t₁, h₁⟩ ⟨n₂, S₂⟩ ⟨G₂, c₂, t₂, h₂⟩ f₁ f₂
      e₁ e₂
    change S₀ = encode G₀ c₀ at h₀
    change S₁ = encode G₁ c₁ at h₁
    change S₂ = encode G₂ c₂ at h₂
    change S₁.comap f₁ = S₀ at e₁
    change S₂.comap f₂ = S₀ at e₂
    have key : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Option X)
        (f : Fin k ↪ Fin n), (encode G col).comap f = encode G₀ c₀ →
          G.comap f = G₀ ∧ ∀ a, col (f a) = c₀ a := by
      intro n G col f h
      have h1 := graphOf_encode_comap (S := encode G col) f h
      have h2 := graphOf_encode_comap (S := encode G col) (G := G) (col := col)
        (Function.Embedding.refl _) rfl
      refine ⟨?_, fun a => (h2.2 (f a)).symm.trans (h1.2 a)⟩
      ext a b
      exact (h2.1 (f a) (f b)).symm.trans (h1.1 a b)
    rw [h₁, h₀] at e₁
    rw [h₂, h₀] at e₂
    obtain ⟨a₁, b₁⟩ := key G₁ c₁ f₁ e₁
    obtain ⟨a₂, b₂⟩ := key G₂ c₂ f₂ e₂
    obtain ⟨n, G, c, g₁, g₂, ht, p₁, q₁, p₂, q₂, hg⟩ :=
      amalgam f₁ f₂ a₁ a₂ b₁ b₂ t₁ t₂
    refine ⟨⟨n, encode G c⟩, hmem _ _ _ ht, g₁, g₂, ?_, ?_, hg⟩
    · change (encode G c).comap g₁ = S₁
      rw [h₁, comap_encode, p₁, funext q₁]
    · change (encode G c).comap g₂ = S₂
      rw [h₂, comap_encode, p₂, funext q₂]
  obtain ⟨W, hW, U, hage, huniv⟩ :=
    LStr.exists_universal 𝒜 hcnt hres ⟨_, hmem _ _ _ hempty, rfl⟩ huniq hap
  refine ⟨W, hW, graphOf U, colourOf U, ?_, fun V _ G col ht => ?_⟩
  · have hfin : ∀ Q : Finset W, ∃ (n : ℕ) (f : Fin n ↪ W) (G : SimpleGraph (Fin n))
        (col : Fin n → Option X), Tame m G col ∧ (∀ u v, (graphOf U).Adj (f u) (f v) ↔
          G.Adj u v) ∧ (∀ v, colourOf U (f v) = col v) ∧ ∀ w ∈ Q, w ∈ Set.range f := by
      intro Q
      let f : Fin Q.card ↪ W := Q.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
      obtain ⟨G, col, ht, h⟩ := hage _ f
      have h' := graphOf_encode_comap f h
      refine ⟨_, f, G, col, ht, h'.1, h'.2, fun w hw => ⟨Q.equivFin ⟨w, hw⟩, ?_⟩⟩
      change (Q.equivFin.symm (Q.equivFin ⟨w, hw⟩)).val = w
      rw [Equiv.symm_apply_apply]
    have hpull : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n ↪ W),
        (∀ u v, (graphOf U).Adj (f u) (f v) ↔ G.Adj u v) → ∀ (s : ℕ) (Q : Finset W),
          (graphOf U).IsNClique s Q → (∀ t ∈ Q, t ∈ Set.range f) →
            G.IsNClique s (Q.preimage f f.injective.injOn) := by
      intro n G f hf s Q hQ hrange
      refine ⟨fun a ha b hb hab => ?_, ?_⟩
      · rw [Finset.coe_preimage] at ha hb
        exact (hf a b).mp (hQ.isClique ha hb fun e => hab (f.injective e))
      · rw [Finset.card_preimage, Finset.filter_true_of_mem hrange, hQ.card_eq]
    refine ⟨fun Q hQ => ?_, fun x Q hQ => ?_⟩
    · obtain ⟨n, f, G, col, ht, hadj, _, hr⟩ := hfin Q
      exact ht.1 _ (hpull G f hadj _ Q hQ hr)
    · obtain ⟨n, f, G, col, ht, hadj, hcol, hr⟩ := hfin Q
      obtain ⟨v, hv, hvx⟩ := ht.2 x _ (hpull G f hadj _ Q hQ hr)
      rw [Finset.mem_preimage] at hv
      exact ⟨f v, hv, by rwa [hcol]⟩
  · obtain ⟨e, he⟩ := huniv V (encode G col) fun n f => by
      rw [comap_encode]
      exact hmem _ _ _ (ht.of_embedding (SimpleGraph.Embedding.comap f G) fun _ => rfl)
    have h := graphOf_encode_comap e he
    exact ⟨⟨e, fun {u v} => h.1 u v⟩, h.2⟩

end Encoding

end CFree.Transfer
