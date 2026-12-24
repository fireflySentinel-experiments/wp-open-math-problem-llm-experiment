module

public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Nat.Pairing
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Tactic

@[expose] public section

namespace CFree

universe u v

def LStr (Λ : ℕ → Type u) (V : Type v) : Type (max u v) :=
  ∀ k : ℕ, (Fin k ↪ V) → Λ k

namespace LStr

variable {Λ : ℕ → Type u} {V W X : Type*}

def comap (S : LStr Λ V) (f : W ↪ V) : LStr Λ W := fun k z => S k (z.trans f)

lemma comap_comap (S : LStr Λ V) (f : W ↪ V) (g : X ↪ W) :
    (S.comap f).comap g = S.comap (g.trans f) := rfl

private lemma exists_perm_comp {p n : ℕ} (g c : Fin p ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, σ (g i) = c i := by
  classical
  let e : {x // x ∈ Set.range g} ≃ {x // x ∈ Set.range c} :=
    (Equiv.ofInjective g g.injective).symm.trans (Equiv.ofInjective c c.injective)
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [e.extendSubtype_apply_of_mem (g i) ⟨i, rfl⟩]
  simp [e, Equiv.ofInjective_symm_apply]

theorem exists_universal (𝒜 : Set (Σ m : ℕ, LStr Λ (Fin m))) (hcnt : 𝒜.Countable)
    (hres : ∀ B ∈ 𝒜, ∀ (m : ℕ) (f : Fin m ↪ Fin B.1),
      (⟨m, B.2.comap f⟩ : Σ m : ℕ, LStr Λ (Fin m)) ∈ 𝒜)
    (hne : ∃ A ∈ 𝒜, A.1 = 0)
    (huniq : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A.1 = 0 → B.1 = 0 → A = B)
    (hap : ∀ A ∈ 𝒜, ∀ B₁ ∈ 𝒜, ∀ B₂ ∈ 𝒜,
      ∀ (f₁ : Fin A.1 ↪ Fin B₁.1) (f₂ : Fin A.1 ↪ Fin B₂.1),
        B₁.2.comap f₁ = A.2 → B₂.2.comap f₂ = A.2 →
          ∃ D ∈ 𝒜, ∃ (g₁ : Fin B₁.1 ↪ Fin D.1) (g₂ : Fin B₂.1 ↪ Fin D.1),
            D.2.comap g₁ = B₁.2 ∧ D.2.comap g₂ = B₂.2 ∧ f₁.trans g₁ = f₂.trans g₂) :
    ∃ (W : Type) (_ : Countable W) (U : LStr Λ W),
      (∀ (m : ℕ) (f : Fin m ↪ W), (⟨m, U.comap f⟩ : Σ m : ℕ, LStr Λ (Fin m)) ∈ 𝒜) ∧
      ∀ (V : Type*) [Countable V] (S : LStr Λ V),
        (∀ (m : ℕ) (f : Fin m ↪ V), (⟨m, S.comap f⟩ : Σ m : ℕ, LStr Λ (Fin m)) ∈ 𝒜) →
          ∃ e : V ↪ W, U.comap e = S := by
  classical
  have : Countable 𝒜 := hcnt.to_subtype
  have : ∀ k : ℕ, Countable {B : LStr Λ (Fin (k + 1)) //
      (⟨k + 1, B⟩ : Σ m : ℕ, LStr Λ (Fin m)) ∈ 𝒜} := fun k =>
    Function.Injective.countable
      (f := fun B => (⟨⟨k + 1, B.1⟩, B.2⟩ : 𝒜)) fun B B' h => by
        have h' := congrArg Subtype.val h
        exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
  let Q : Type _ := Σ k m : ℕ, (Fin k ↪ Fin m) × (Fin k ↪ Fin (k + 1)) ×
    {B : LStr Λ (Fin (k + 1)) // (⟨k + 1, B⟩ : Σ m : ℕ, LStr Λ (Fin m)) ∈ 𝒜}
  obtain ⟨req, hreq⟩ := exists_surjective_nat (Option Q)
  have step : ∀ (S S₀ : 𝒜) (o : Option Q), ∃ (T : 𝒜) (h : S.1.1 ≤ T.1.1),
      T.1.2.comap (Fin.castLEEmb h) = S.1.2 ∧
      ∀ (h₀ : S₀.1.1 ≤ S.1.1), S.1.2.comap (Fin.castLEEmb h₀) = S₀.1.2 →
        ∀ (k : ℕ) (a : Fin k ↪ Fin S₀.1.1) (f : Fin k ↪ Fin (k + 1))
          (B : {B : LStr Λ (Fin (k + 1)) //
            (⟨k + 1, B⟩ : Σ m : ℕ, LStr Λ (Fin m)) ∈ 𝒜}),
          o = some ⟨k, S₀.1.1, a, f, B⟩ → B.1.comap f = S₀.1.2.comap a →
            ∃ b : Fin (k + 1) ↪ Fin T.1.1, T.1.2.comap b = B.1 ∧
              f.trans b = (a.trans (Fin.castLEEmb h₀)).trans (Fin.castLEEmb h) := by
    intro S S₀ o
    by_cases hv : ∃ (h₀ : S₀.1.1 ≤ S.1.1), S.1.2.comap (Fin.castLEEmb h₀) = S₀.1.2 ∧
        ∃ (k : ℕ) (a : Fin k ↪ Fin S₀.1.1) (f : Fin k ↪ Fin (k + 1))
          (B : {B : LStr Λ (Fin (k + 1)) //
            (⟨k + 1, B⟩ : Σ m : ℕ, LStr Λ (Fin m)) ∈ 𝒜}),
          o = some ⟨k, S₀.1.1, a, f, B⟩ ∧ B.1.comap f = S₀.1.2.comap a
    · obtain ⟨h₀, hS₀, k, a, f, B, ho, hB⟩ := hv
      have hA : (⟨k, B.1.comap f⟩ : Σ m : ℕ, LStr Λ (Fin m)) ∈ 𝒜 := hres _ B.2 k f
      have h₁ : S.1.2.comap (a.trans (Fin.castLEEmb h₀)) = B.1.comap f := by
        rw [hB, ← hS₀]
        rfl
      obtain ⟨D, hD, g₁, g₂, hg₁, hg₂, hg⟩ :=
        hap _ hA S.1 S.2 _ B.2 (a.trans (Fin.castLEEmb h₀)) f h₁ rfl
      have hle : S.1.1 ≤ D.1 := by simpa using Fintype.card_le_of_embedding g₁
      obtain ⟨σ, hσ⟩ := exists_perm_comp g₁ (Fin.castLEEmb hle)
      have hc₁ : (Fin.castLEEmb hle).trans σ.symm.toEmbedding = g₁ := by
        ext i : 1
        change σ.symm (Fin.castLEEmb hle i) = g₁ i
        rw [← hσ i, Equiv.symm_apply_apply]
      have hc₂ : (g₂.trans σ.toEmbedding).trans σ.symm.toEmbedding = g₂ := by
        ext i : 1
        exact σ.symm_apply_apply (g₂ i)
      refine ⟨⟨⟨D.1, D.2.comap σ.symm.toEmbedding⟩, hres D hD D.1 σ.symm.toEmbedding⟩, hle,
        ?_, ?_⟩
      · change (D.2.comap σ.symm.toEmbedding).comap (Fin.castLEEmb hle) = S.1.2
        rw [comap_comap, hc₁, hg₁]
      · intro h₀' _ k' a' f' B' ho' _
        rw [ho] at ho'
        obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp (Option.some.inj ho')
        have h3 := eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq h2)).2
        obtain ⟨rfl, h4⟩ := Prod.mk.inj h3
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
        refine ⟨g₂.trans σ.toEmbedding, ?_, ?_⟩
        · change (D.2.comap σ.symm.toEmbedding).comap (g₂.trans σ.toEmbedding) = B.1
          rw [comap_comap, hc₂, hg₂]
        · ext i : 1
          have hi : g₁ (Fin.castLEEmb h₀ (a i)) = g₂ (f i) := DFunLike.congr_fun hg i
          change σ (g₂ (f i)) = _
          rw [← hi, hσ]
          rfl
    · refine ⟨S, le_rfl, rfl, fun h₀ hS₀ k a f B ho hB => ?_⟩
      exact absurd ⟨h₀, hS₀, k, a, f, B, ho, hB⟩ hv
  choose next hle hcomp hreal using step
  obtain ⟨E, hE, hE0⟩ := hne
  let hist : ℕ → ℕ → 𝒜 := Nat.rec (fun _ => ⟨E, hE⟩) fun t h =>
    Function.update h (t + 1) (next (h t) (h (Nat.unpair t).1) (req (Nat.unpair t).2))
  let seq : ℕ → 𝒜 := fun t => hist t t
  have hhist : ∀ t s, s ≤ t → hist t s = seq s := by
    intro t s h
    induction t, h using Nat.le_induction with
    | base => rfl
    | succ t h ih =>
      refine Eq.trans ?_ ih
      exact Function.update_of_ne (by omega) _ _
  have hseq : ∀ t, seq (t + 1) = next (seq t) (seq (Nat.unpair t).1) (req (Nat.unpair t).2) := by
    intro t
    refine (Function.update_self _ _ _).trans ?_
    exact congrArg (fun S => next (seq t) S (req (Nat.unpair t).2))
      (hhist t (Nat.unpair t).1 (Nat.unpair_left_le t))
  have hstep : ∀ t, ∃ h : (seq t).1.1 ≤ (seq (t + 1)).1.1,
      (seq (t + 1)).1.2.comap (Fin.castLEEmb h) = (seq t).1.2 := by
    intro t
    rw [hseq t]
    exact ⟨hle _ _ _, hcomp _ _ _⟩
  have hmono : Monotone fun t => (seq t).1.1 :=
    monotone_nat_of_le_succ fun t => (hstep t).1
  have hchain : ∀ s t (h : s ≤ t),
      (seq t).1.2.comap (Fin.castLEEmb (hmono h)) = (seq s).1.2 := by
    intro s t h
    induction t, h using Nat.le_induction with
    | base => rfl
    | succ t h ih =>
      obtain ⟨h', hc⟩ := hstep t
      rw [← ih, ← hc]
      rfl
  let W : Type := {x : ℕ // ∃ t, x < (seq t).1.1}
  have hbound : ∀ {k : ℕ} (z : Fin k → W), ∃ t, ∀ i, (z i).1 < (seq t).1.1 := by
    intro k z
    choose t ht using fun i => (z i).2
    exact ⟨Finset.univ.sup t, fun i =>
      (ht i).trans_le (hmono (Finset.le_sup (Finset.mem_univ i)))⟩
  let lift : ∀ {k : ℕ} (z : Fin k ↪ W) (t : ℕ), (∀ i, (z i).1 < (seq t).1.1) →
      (Fin k ↪ Fin (seq t).1.1) := fun z t h =>
    ⟨fun i => ⟨(z i).1, h i⟩, fun i j hij =>
      z.injective (Subtype.ext (congrArg Fin.val hij))⟩
  let U : LStr Λ W := fun k z =>
    (seq (hbound z).choose).1.2 k (lift z _ (hbound z).choose_spec)
  have hU : ∀ {k : ℕ} (z : Fin k ↪ W) (t : ℕ) (h : ∀ i, (z i).1 < (seq t).1.1),
      U k z = (seq t).1.2 k (lift z t h) := by
    intro k z t h
    have key : ∀ (s : ℕ) (hs : ∀ i, (z i).1 < (seq s).1.1) (M : ℕ) (hsM : s ≤ M),
        (seq s).1.2 k (lift z s hs) =
          (seq M).1.2 k (lift z M fun i => (hs i).trans_le (hmono hsM)) := by
      intro s hs M hsM
      rw [← hchain s M hsM]
      rfl
    exact (key _ (hbound z).choose_spec _ (le_max_left _ t)).trans
      (key t h _ (le_max_right _ t)).symm
  have hUcomap : ∀ {m : ℕ} (f : Fin m ↪ W) (t : ℕ) (h : ∀ i, (f i).1 < (seq t).1.1),
      U.comap f = (seq t).1.2.comap (lift f t h) := by
    intro m f t h
    funext k z
    exact hU (z.trans f) t fun i => h (z i)
  have hUmem : ∀ (m : ℕ) (f : Fin m ↪ W), (⟨m, U.comap f⟩ : Σ m : ℕ, LStr Λ (Fin m)) ∈ 𝒜 := by
    intro m f
    obtain ⟨t, ht⟩ := hbound f
    rw [hUcomap f t ht]
    exact hres _ (seq t).2 _ _
  have hext : ∀ (k : ℕ) (a : Fin k ↪ W) (f : Fin k ↪ Fin (k + 1)) (B : LStr Λ (Fin (k + 1))),
      (⟨k + 1, B⟩ : Σ m : ℕ, LStr Λ (Fin m)) ∈ 𝒜 → B.comap f = U.comap a →
        ∃ b : Fin (k + 1) ↪ W, U.comap b = B ∧ f.trans b = a := by
    intro k a f B hB hBa
    obtain ⟨s, hs⟩ := hbound a
    obtain ⟨i, hi⟩ := hreq (some ⟨k, (seq s).1.1, lift a s hs, f, ⟨B, hB⟩⟩)
    let t := Nat.pair s i
    have hst : s ≤ t := Nat.left_le_pair s i
    have hun : Nat.unpair t = (s, i) := Nat.unpair_pair s i
    have ht1 : seq (t + 1) = next (seq t) (seq s) (req i) := by rw [hseq t, hun]
    have h' : ∃ b₀ : Fin (k + 1) ↪ Fin (seq (t + 1)).1.1,
        (seq (t + 1)).1.2.comap b₀ = B ∧ ∀ j, (b₀ (f j)).1 = (a j).1 := by
      rw [ht1]
      obtain ⟨b₀, hb₀, hfb⟩ := hreal (seq t) (seq s) (req i) (hmono hst) (hchain s t hst)
        k (lift a s hs) f ⟨B, hB⟩ hi (hBa.trans (hUcomap a s hs))
      exact ⟨b₀, hb₀, fun j => congrArg Fin.val (DFunLike.congr_fun hfb j)⟩
    obtain ⟨b₀, hb₀, hfb⟩ := h'
    let b : Fin (k + 1) ↪ W := ⟨fun j => ⟨(b₀ j).1, t + 1, (b₀ j).2⟩, fun x y h =>
      b₀.injective (Fin.ext (by exact congrArg Subtype.val h))⟩
    refine ⟨b, ?_, ?_⟩
    · rw [hUcomap b (t + 1) fun j => (b₀ j).2]
      exact hb₀
    · ext j : 1
      exact Subtype.ext (hfb j)
  refine ⟨W, inferInstance, U, hUmem, ?_⟩
  intro V _ S hS
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat V
  let Vn : ℕ → Type _ := fun n => {v : V // enc v < n}
  have hfin : ∀ n, Finite (Vn n) := fun n =>
    Finite.of_injective (fun v => (⟨enc v.1, v.2⟩ : Fin n)) fun v w h =>
      Subtype.ext (henc (congrArg Fin.val h))
  let Good : ∀ n, (Vn n ↪ W) → Prop := fun n e =>
    U.comap e = S.comap (Function.Embedding.subtype _)
  let incl : ∀ n, Vn n ↪ Vn (n + 1) := fun n =>
    ⟨fun v => ⟨v.1, Nat.lt_succ_of_lt v.2⟩, fun v w h =>
      Subtype.ext (by exact congrArg (fun x : Vn (n + 1) => x.1) h)⟩
  have hbase : ∃ e : Vn 0 ↪ W, Good 0 e := by
    have : IsEmpty (Vn 0) := ⟨fun v => Nat.not_lt_zero _ v.2⟩
    refine ⟨Function.Embedding.ofIsEmpty, ?_⟩
    funext k z
    let z₀ : Fin k ↪ Fin 0 :=
      ⟨fun i => (this.false (z i)).elim, fun i => (this.false (z i)).elim⟩
    let c : Fin 0 ↪ W := Function.Embedding.ofIsEmpty
    let d : Fin 0 ↪ V := Function.Embedding.ofIsEmpty
    have h0 := huniq _ (hUmem 0 c) _ (hS 0 d) rfl rfl
    have h1 : U.comap c = S.comap d := eq_of_heq (Sigma.mk.inj_iff.mp h0).2
    have h2 := congrFun (congrFun h1 k) z₀
    change U k (z.trans Function.Embedding.ofIsEmpty) =
      S k (z.trans (Function.Embedding.subtype _))
    have e1 : z.trans Function.Embedding.ofIsEmpty = z₀.trans c := by
      ext i : 1
      exact (this.false (z i)).elim
    have e2 : z.trans (Function.Embedding.subtype _) = z₀.trans d := by
      ext i : 1
      exact (this.false (z i)).elim
    rw [e1, e2]
    exact h2
  have hsucc : ∀ n (e : Vn n ↪ W), Good n e →
      ∃ e' : Vn (n + 1) ↪ W, Good (n + 1) e' ∧ (incl n).trans e' = e := by
    intro n e he
    by_cases hv : ∃ v₀ : V, enc v₀ = n
    · obtain ⟨v₀, hv₀⟩ := hv
      have := hfin n
      let α : Fin (Nat.card (Vn n)) ≃ Vn n := (Finite.equivFin (Vn n)).symm
      let k := Nat.card (Vn n)
      have hne₀ : ∀ i : Fin k, (α i).1 ≠ v₀ := fun i h => by
        have := (α i).2
        rw [h, hv₀] at this
        exact lt_irrefl _ this
      let βf : Fin (k + 1) → Vn (n + 1) :=
        Fin.lastCases ⟨v₀, by omega⟩ fun i => incl n (α i)
      have hβinj : Function.Injective βf := by
        intro x y
        induction x using Fin.lastCases with
        | last =>
          induction y using Fin.lastCases with
          | last => intro _; rfl
          | cast j =>
            intro h
            simp only [βf, Fin.lastCases_last, Fin.lastCases_castSucc] at h
            exact absurd (congrArg Subtype.val h).symm (hne₀ j)
        | cast i =>
          induction y using Fin.lastCases with
          | last =>
            intro h
            simp only [βf, Fin.lastCases_last, Fin.lastCases_castSucc] at h
            exact absurd (congrArg Subtype.val h) (hne₀ i)
          | cast j =>
            intro h
            simp only [βf, Fin.lastCases_castSucc] at h
            rw [α.injective ((incl n).injective h)]
      have hβsurj : Function.Surjective βf := by
        intro v
        by_cases h : enc v.1 < n
        · refine ⟨(α.symm ⟨v.1, h⟩).castSucc, ?_⟩
          simp only [βf, Fin.lastCases_castSucc, Equiv.apply_symm_apply]
          rfl
        · refine ⟨Fin.last k, ?_⟩
          simp only [βf, Fin.lastCases_last]
          have h' := v.2
          exact Subtype.ext (henc (by change enc v₀ = enc v.1; omega))
      let β : Fin (k + 1) ≃ Vn (n + 1) := Equiv.ofBijective βf ⟨hβinj, hβsurj⟩
      let βV : Fin (k + 1) ↪ V := β.toEmbedding.trans (Function.Embedding.subtype _)
      have hβc : ∀ i : Fin k, β i.castSucc = incl n (α i) := fun i => by
        change βf i.castSucc = _
        simp only [βf, Fin.lastCases_castSucc]
      have hcompat : (S.comap βV).comap Fin.castSuccEmb = U.comap (α.toEmbedding.trans e) := by
        have h1 : Fin.castSuccEmb.trans βV =
            α.toEmbedding.trans (Function.Embedding.subtype _) := by
          ext i : 1
          exact congrArg Subtype.val (hβc i)
        rw [comap_comap, h1, ← comap_comap, ← comap_comap, he]
      obtain ⟨b, hb, hbf⟩ := hext k (α.toEmbedding.trans e) Fin.castSuccEmb (S.comap βV)
        (hS _ βV) hcompat
      refine ⟨β.symm.toEmbedding.trans b, ?_, ?_⟩
      · have h1 : β.symm.toEmbedding.trans βV = Function.Embedding.subtype _ := by
          ext v : 1
          exact congrArg Subtype.val (β.apply_symm_apply v)
        change U.comap (β.symm.toEmbedding.trans b) = S.comap (Function.Embedding.subtype _)
        rw [← comap_comap, hb, comap_comap, h1]
      · ext v : 1
        obtain ⟨i, rfl⟩ := α.surjective v
        change b (β.symm (incl n (α i))) = e (α i)
        rw [← hβc i, Equiv.symm_apply_apply]
        exact DFunLike.congr_fun hbf i
    · have hlt : ∀ v : Vn (n + 1), enc v.1 < n := fun v => by
        have h1 := v.2
        have h2 : enc v.1 ≠ n := fun h => hv ⟨v.1, h⟩
        omega
      let r : Vn (n + 1) ↪ Vn n := ⟨fun v => ⟨v.1, hlt v⟩, fun v w h =>
        Subtype.ext (by exact congrArg (fun x : Vn n => x.1) h)⟩
      refine ⟨r.trans e, ?_, rfl⟩
      change U.comap (r.trans e) = S.comap (Function.Embedding.subtype _)
      rw [← comap_comap, he]
      rfl
  choose nxt hnxt hnxtr using hsucc
  let E' : ∀ n, {e : Vn n ↪ W // Good n e} := Nat.rec ⟨hbase.choose, hbase.choose_spec⟩
    fun n p => ⟨nxt n p.1 p.2, hnxt n p.1 p.2⟩
  have hcoh : ∀ n m (_ : n ≤ m) (v : V) (hv : enc v < n) (hv' : enc v < m),
      (E' m).1 ⟨v, hv'⟩ = (E' n).1 ⟨v, hv⟩ := by
    intro n m hnm v hv
    induction m, hnm using Nat.le_induction with
    | base => intro _; rfl
    | succ m hnm ih =>
      intro _
      have hm : enc v < m := lt_of_lt_of_le hv hnm
      exact (DFunLike.congr_fun (hnxtr m (E' m).1 (E' m).2) ⟨v, hm⟩).trans (ih hm)
  let e : V → W := fun v => (E' (enc v + 1)).1 ⟨v, Nat.lt_succ_self _⟩
  have he : ∀ n (v : V) (hv : enc v < n), e v = (E' n).1 ⟨v, hv⟩ := fun n v hv =>
    (hcoh (enc v + 1) n hv v (Nat.lt_succ_self _) hv).symm
  have heinj : Function.Injective e := by
    intro v w h
    have h1 := he (max (enc v) (enc w) + 1) v (by omega)
    have h2 := he (max (enc v) (enc w) + 1) w (by omega)
    rw [h1, h2] at h
    exact congrArg (fun x : Vn (max (enc v) (enc w) + 1) => x.1) ((E' _).1.injective h)
  refine ⟨⟨e, heinj⟩, ?_⟩
  funext k z
  let N := Finset.univ.sup (fun i => enc (z i)) + 1
  have hz : ∀ i, enc (z i) < N := fun i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i => enc (z i)) (Finset.mem_univ i))
  let z' : Fin k ↪ Vn N := ⟨fun i => ⟨z i, hz i⟩, fun i j h =>
    z.injective (by exact congrArg (fun x : Vn N => x.1) h)⟩
  have h1 := congrFun (congrFun (E' N).2 k) z'
  have h2 : z.trans ⟨e, heinj⟩ = z'.trans (E' N).1 := by
    ext i : 1
    exact he N (z i) (hz i)
  change U k (z.trans ⟨e, heinj⟩) = S k z
  rw [h2]
  exact h1

end LStr

end CFree
