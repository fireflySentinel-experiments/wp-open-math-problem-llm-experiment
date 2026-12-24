module

public import Challenge.Defs

@[expose] public section

open Matrix

namespace Lander

lemma plane_card_sum (d : V) (hd : d ≠ 0) (i : ZMod 2) :
    (Finset.univ.filter fun t : V => t ⬝ᵥ d = i).card = 4 ∧
      (∑ t ∈ Finset.univ.filter fun t : V => t ⬝ᵥ d = i, t) = 0 := by
  revert d i
  decide

lemma line_card (v d : V) (hv : v ≠ 0) (hd : d ≠ 0) (h : d ≠ v) (i : ZMod 2) :
    (Finset.univ.filter fun t : V => t ⬝ᵥ d = i ∧ t ⬝ᵥ v = 1).card = 2 := by
  revert v d i
  decide

lemma line_eq (a b d : V) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (hda : d ≠ a) (hdb : d ≠ b)
    (i : ZMod 2) (h : (Finset.univ.filter fun t : V => t ⬝ᵥ d = i ∧ t ⬝ᵥ a = 1) =
      Finset.univ.filter fun t : V => t ⬝ᵥ d = i ∧ t ⬝ᵥ b = 1) : a = b ∨ a + b = d := by
  revert a b d i
  decide

lemma exists_representatives {α : Type*} [DecidableEq α] (L₁ L₂ L₃ : Finset α)
    (h₁ : L₁.card = 2) (h₂ : L₂.card = 2) (h₃ : L₃.card = 2) (h : ¬(L₁ = L₃ ∧ L₂ = L₃)) :
    ∃ t₁ ∈ L₁, ∃ t₂ ∈ L₂, ∃ t₃ ∈ L₃, t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ := by
  obtain ⟨t₁, ht₁⟩ : L₁.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨t₂, ht₂, h12⟩ : ∃ t₂ ∈ L₂, t₂ ≠ t₁ := Finset.exists_mem_ne (by omega) t₁
  by_cases hex : L₃ ⊆ {t₁, t₂}
  · have h3 : L₃ = {t₁, t₂} :=
      Finset.eq_of_subset_of_card_le hex (by rw [Finset.card_pair h12.symm, h₃])
    have ht13 : t₁ ∈ L₃ := by simp [h3]
    have ht23 : t₂ ∈ L₃ := by simp [h3]
    have hout : ¬L₁ ⊆ L₃ ∨ ¬L₂ ⊆ L₃ := by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      exact h ⟨Finset.eq_of_subset_of_card_le hc.1 (by omega),
        Finset.eq_of_subset_of_card_le hc.2 (by omega)⟩
    rcases hout with hout | hout
    · obtain ⟨a, ha, ha3⟩ := Finset.not_subset.1 hout
      exact ⟨a, ha, t₂, ht₂, t₁, ht13, fun e => ha3 (e ▸ ht23), fun e => ha3 (e ▸ ht13), h12⟩
    · obtain ⟨a, ha, ha3⟩ := Finset.not_subset.1 hout
      exact ⟨t₁, ht₁, a, ha, t₂, ht23, fun e => ha3 (e ▸ ht13), h12.symm, fun e => ha3 (e ▸ ht23)⟩
  · obtain ⟨t₃, ht₃, hn⟩ := Finset.not_subset.1 hex
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, h12.symm, Ne.symm hn.1, Ne.symm hn.2⟩

theorem lem_planes (v : Fin 3 → V) (hv : Function.Injective v) (hv0 : ∀ k, v k ≠ 0)
    (d : V) (hd0 : d ≠ 0) (hd : ∀ k, d ≠ v k) (i : ZMod 2) :
    ∃ τ : Fin 4 → V, Function.Injective τ ∧ (∀ t : V, t ⬝ᵥ d = i ↔ ∃ n, τ n = t) ∧
      τ 0 + τ 1 + τ 2 + τ 3 = 0 ∧ ∀ k : Fin 3, τ k.succ ⬝ᵥ v k = 1 := by
  set plane := Finset.univ.filter fun t : V => t ⬝ᵥ d = i with hplane
  set L := fun k => Finset.univ.filter fun t : V => t ⬝ᵥ d = i ∧ t ⬝ᵥ v k = 1 with hL
  have hcard : ∀ k, (L k).card = 2 := fun k => line_card (v k) d (hv0 k) hd0 (hd k) i
  have heq : ∀ a b, a ≠ b → L a = L b → v a + v b = d := by
    intro a b hab h
    have := line_eq (v a) (v b) d (hv0 a) (hv0 b) hd0 (hd a) (hd b) i h
    exact this.resolve_left fun e => hab (hv e)
  have hnot : ¬(L 0 = L 2 ∧ L 1 = L 2) := by
    rintro ⟨h02, h12⟩
    have h1 := heq 0 2 (by decide) h02
    have h2 := heq 1 2 (by decide) h12
    exact absurd (hv (add_right_cancel (h1.trans h2.symm))) (by decide)
  obtain ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, h12, h13, h23⟩ :=
    exists_representatives (L 0) (L 1) (L 2) (hcard 0) (hcard 1) (hcard 2) hnot
  simp only [hL, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂ ht₃
  have hsub : ({t₁, t₂, t₃} : Finset V) ⊆ plane := by
    simp [hplane, Finset.insert_subset_iff, ht₁.1, ht₂.1, ht₃.1]
  have h3 : ({t₁, t₂, t₃} : Finset V).card = 3 :=
    Finset.card_eq_three.2 ⟨t₁, t₂, t₃, h12, h13, h23, rfl⟩
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, plane \ {t₁, t₂, t₃} = {t₀} := by
    refine Finset.card_eq_one.1 ?_
    rw [Finset.card_sdiff_of_subset hsub, h3, (plane_card_sum d hd0 i).1]
  have h0 : t₀ ∈ plane \ {t₁, t₂, t₃} := by simp [ht₀]
  rw [Finset.mem_sdiff] at h0
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h0
  obtain ⟨h0p, h01, h02, h03⟩ := h0
  have hpl : plane = {t₀, t₁, t₂, t₃} := by
    rw [← Finset.sdiff_union_of_subset hsub, ht₀, Finset.singleton_union]
  refine ⟨![t₀, t₁, t₂, t₃], ?_, fun t => ?_, ?_, fun k => ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | (simp at hab
         first
          | exact absurd hab (by assumption)
          | exact absurd hab.symm (by assumption))
  · have : t ⬝ᵥ d = i ↔ t ∈ plane := by simp [hplane]
    rw [this, hpl]
    simp [Fin.exists_fin_succ, eq_comm]
  · have hs := (plane_card_sum d hd0 i).2
    rw [← hplane, hpl, Finset.sum_insert (by simp [h01, h02, h03]),
      Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton] at hs
    simpa [add_assoc] using hs
  · fin_cases k
    · exact ht₁.2
    · exact ht₂.2
    · exact ht₃.2

def slopeFactor : Fin 3 → Fin 3 → V :=
  ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![0, 0, 1], ![1, 1, 1], ![0, 1, 1]],
    ![![0, 0, 1], ![1, 1, 1], ![0, 1, 1]]]

def slopeFirst : Fin 3 → Fin 3 → V :=
  ![![![0, 1, 0], ![0, 0, 1], ![0, 1, 1]],
    ![![0, 1, 0], ![1, 1, 0], ![1, 0, 1]],
    ![![0, 1, 0], ![1, 1, 0], ![1, 0, 1]]]

def slopeSecond : Fin 3 → Fin 3 → V :=
  ![![![1, 1, 0], ![1, 0, 1], ![1, 1, 1]],
    ![![0, 0, 1], ![0, 1, 1], ![1, 1, 1]],
    ![![0, 0, 1], ![0, 1, 1], ![1, 1, 1]]]

def slopeAt (j k : Fin 3) (s : Bool) : V := bif s then slopeSecond j k else slopeFirst j k

lemma slopeAt_injective (j : Fin 3) :
    Function.Injective fun m : Fin 3 × Bool => slopeAt j m.1 m.2 := by
  unfold Function.Injective
  revert j
  decide

lemma slopeAt_range (j : Fin 3) (p : V) :
    (p ≠ 0 ∧ p ≠ one8) ↔ ∃ m : Fin 3 × Bool, slopeAt j m.1 m.2 = p := by
  revert j p
  decide

lemma slopeFactor_ne_zero (j k : Fin 3) : slopeFactor j k ≠ 0 := by
  revert j k
  decide

lemma mul8_left_injective (a : V) (ha : a ≠ 0) : Function.Injective (mul8 a) := by
  unfold Function.Injective
  revert a
  decide

lemma mul8_ne_zero (a b : V) (ha : a ≠ 0) (hb : b ≠ 0) : mul8 a b ≠ 0 := by
  revert a b
  decide

lemma mul8_zero_right (a : V) : mul8 a 0 = 0 := by
  revert a
  decide

lemma exists_mul8_eq (a w : V) (ha : a ≠ 0) (hw : w ≠ 0) : ∃ c : V, c ≠ 0 ∧ mul8 a c = w := by
  obtain ⟨c, hc⟩ := Finite.surjective_of_injective (mul8_left_injective a ha) w
  refine ⟨c, fun h => hw ?_, hc⟩
  rw [← hc, h, mul8_zero_right]

lemma pt_inj {x b x' b' : V} : pt x b = pt x' b' ↔ x = x' ∧ b = b' := by
  have h : ∀ a b a' b' : ZMod 2, ((a.val : ZMod 4) + 2 * (b.val : ZMod 4) =
      (a'.val : ZMod 4) + 2 * (b'.val : ZMod 4)) → a = a' ∧ b = b' := by decide
  constructor
  · intro e
    exact ⟨funext fun i => (h _ _ _ _ (congrFun e i)).1,
      funext fun i => (h _ _ _ _ (congrFun e i)).2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma pt_reflect (x y₀ v y : V) : pt x y₀ + pt x y₀ = pt (x + v) y + pt (x + v) (y + v) := by
  have h : ∀ a b c d : ZMod 2,
      ((a.val : ZMod 4) + 2 * (b.val : ZMod 4)) + ((a.val : ZMod 4) + 2 * (b.val : ZMod 4)) =
      (((a + c).val : ZMod 4) + 2 * (d.val : ZMod 4)) +
        (((a + c).val : ZMod 4) + 2 * ((d + c).val : ZMod 4)) := by decide
  exact funext fun i => h (x i) (y₀ i) (v i) (y i)

lemma red_pt_sub (x b x' b' : V) : red (pt x b - pt x' b') = x + x' := by
  have h : ∀ a b c d : ZMod 2,
      (((((a.val : ZMod 4) + 2 * (b.val : ZMod 4)) -
        ((c.val : ZMod 4) + 2 * (d.val : ZMod 4))).val : ℕ) : ZMod 2) = a + c := by decide
  exact funext fun i => h (x i) (b i) (x' i) (b' i)

lemma addOrderOf_of_red_ne_zero (d : U) (h : red d ≠ 0) : addOrderOf d = 4 := by
  have h4 : 2 ^ (1 + 1) • d = 0 :=
    funext fun i => (by decide : ∀ x : ZMod 4, 2 ^ (1 + 1) • x = 0) (d i)
  have h2 : ¬2 ^ 1 • d = 0 := by
    intro h0
    refine h (funext fun i => ?_)
    exact (by decide : ∀ x : ZMod 4, 2 ^ 1 • x = 0 → (x.val : ZMod 2) = 0) (d i) (congrFun h0 i)
  exact addOrderOf_eq_prime_pow h2 h4

lemma pair_sub_eq {c p q : U} (h : c + c = p + q) : pair c (p - c) = {p, q} := by
  have h1 : c + (p - c) = p := by abel
  have h2 : c - (p - c) = q := by
    rw [sub_sub_eq_add_sub, h, add_sub_cancel_left]
  rw [pair, h1, h2]

theorem lem_slopes (j : Fin 3) :
    ∃ d : {c : V // c ≠ 0} → Fin 3 → U,
      (∀ c k, addOrderOf (d c k) = 4) ∧
      Pairwise (Function.onFun Disjoint fun m : {c : V // c ≠ 0} × Fin 3 =>
        pair (centre j m.1) (d m.1 m.2)) ∧
      Finset.univ.biUnion (fun m : {c : V // c ≠ 0} × Fin 3 =>
        pair (centre j m.1) (d m.1 m.2)) = slopePoints ∧
      ∀ c, Function.Injective fun k => red (d c k) := by
  let w : V → Fin 3 → V := fun c k => mul8 (slopeFactor j k) c
  let point : V → Fin 3 → Bool → U := fun c k s => pt (w c k) (mul8 (w c k) (slopeAt j k s))
  let d : {c : V // c ≠ 0} → Fin 3 → U := fun c k => point c k false - centre j c
  have hw : ∀ c : {c : V // c ≠ 0}, ∀ k, w c k ≠ 0 := fun c k =>
    mul8_ne_zero _ _ (slopeFactor_ne_zero j k) c.2
  have hrefl : ∀ c : V, c ≠ 0 → ∀ k,
      centre j c + centre j c = point c k false + point c k true := by
    have h : ∀ j : Fin 3, ∀ c : V, c ≠ 0 → ∀ k,
        centre j c + centre j c =
          pt (mul8 (slopeFactor j k) c) (mul8 (mul8 (slopeFactor j k) c) (slopeAt j k false)) +
          pt (mul8 (slopeFactor j k) c) (mul8 (mul8 (slopeFactor j k) c) (slopeAt j k true)) := by
      decide
    exact h j
  have hpair : ∀ c : {c : V // c ≠ 0}, ∀ k,
      pair (centre j c) (d c k) = {point c k false, point c k true} := fun c k =>
    pair_sub_eq (hrefl c c.2 k)
  have hmem : ∀ (c : {c : V // c ≠ 0}) k x,
      x ∈ pair (centre j c) (d c k) ↔ ∃ s, point c k s = x := by
    intro c k x
    rw [hpair, Finset.mem_insert, Finset.mem_singleton, Bool.exists_bool]
    simp only [eq_comm]
  have hred : ∀ c : V, c ≠ 0 → ∀ k, red (point c k false - centre j c) ≠ 0 := by
    have h : ∀ j : Fin 3, ∀ c : V, c ≠ 0 → ∀ k,
        red (pt (mul8 (slopeFactor j k) c)
          (mul8 (mul8 (slopeFactor j k) c) (slopeAt j k false)) - centre j c) ≠ 0 := by
      decide
    exact h j
  have hinj : ∀ c : V, c ≠ 0 →
      Function.Injective fun k => red (point c k false - centre j c) := by
    have h : ∀ j : Fin 3, ∀ c : V, c ≠ 0 → ∀ a b : Fin 3,
        red (pt (mul8 (slopeFactor j a) c)
          (mul8 (mul8 (slopeFactor j a) c) (slopeAt j a false)) - centre j c) =
        red (pt (mul8 (slopeFactor j b) c)
          (mul8 (mul8 (slopeFactor j b) c) (slopeAt j b false)) - centre j c) → a = b := by
      decide
    exact fun c hc a b => h j c hc a b
  refine ⟨d, fun c k => addOrderOf_of_red_ne_zero _ (hred c c.2 k), ?_, ?_,
    fun c => hinj c c.2⟩
  · intro m m' hne
    refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
    obtain ⟨s, hs⟩ := (hmem _ _ _).1 hx
    obtain ⟨s', hs'⟩ := (hmem _ _ _).1 hx'
    have h := pt_inj.1 (hs.trans hs'.symm)
    have hsl : slopeAt j m.2 s = slopeAt j m'.2 s' := by
      refine mul8_left_injective _ (hw m.1 m.2) ?_
      have h2 := h.2
      rwa [← h.1] at h2
    have hk : m.2 = m'.2 :=
      congrArg Prod.fst (slopeAt_injective j (a₁ := (m.2, s)) (a₂ := (m'.2, s')) hsl)
    have hc : (m.1 : V) = m'.1 := by
      refine mul8_left_injective _ (slopeFactor_ne_zero j m.2) ?_
      have h1 : w m.1 m.2 = w m'.1 m'.2 := h.1
      rwa [← hk] at h1
    exact Prod.ext (Subtype.ext hc) hk
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, slopePoints, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · rintro ⟨m, hm⟩
      obtain ⟨s, hs⟩ := (hmem _ _ _).1 hm
      have hsl := (slopeAt_range j (slopeAt j m.2 s)).2 ⟨(m.2, s), rfl⟩
      exact ⟨(w m.1 m.2, slopeAt j m.2 s), ⟨hw _ _, hsl.1, hsl.2⟩, hs⟩
    · rintro ⟨⟨a, p⟩, ⟨ha, hp⟩, rfl⟩
      obtain ⟨⟨k, s⟩, hks⟩ := (slopeAt_range j p).1 hp
      obtain ⟨c, hc, hcw⟩ := exists_mul8_eq (slopeFactor j k) a (slopeFactor_ne_zero j k) ha
      refine ⟨(⟨c, hc⟩, k), (hmem _ _ _).2 ⟨s, ?_⟩⟩
      change pt (mul8 (slopeFactor j k) c)
        (mul8 (mul8 (slopeFactor j k) c) (slopeAt j k s)) = pt a (mul8 a p)
      rw [hcw, hks]

lemma card_coordinate_zero (i : Fin 3) :
    (Finset.univ.filter fun y : V => y i = 0).card = 4 := by
  revert i
  decide

lemma card_setR : setR.card = 6 := by decide

lemma add_mem_setR (x v : V) (hx : x = 0 ∨ x = vecE) (hv : v ∈ setR) : x + v ∈ setR := by
  revert x v
  decide

lemma add_add_self_V (x v : V) : x + v + x = v := by
  revert x v
  decide

lemma add_self_add_V (x w : V) : x + (w + x) = w := by
  revert x w
  decide

lemma pivot_exists (v : V) (hv : v ≠ 0) : ∃ i : Fin 3, v i = 1 := by
  revert v
  decide

lemma fibers_aux (x : V) (hx : x = 0 ∨ x = vecE) (dir : V → Fin 3 → V)
    (hfour : ∀ v ∈ setR, (Finset.univ.filter fun m : V × Fin 3 => dir m.1 m.2 = v).card = 4) :
    ∃ d : V → Fin 3 → U,
      (∀ y k, addOrderOf (d y k) = 4 ∧ red (d y k) = dir y k) ∧
      Pairwise (Function.onFun Disjoint fun m : V × Fin 3 => pair (pt x m.1) (d m.1 m.2)) ∧
      Finset.univ.biUnion (fun m : V × Fin 3 => pair (pt x m.1) (d m.1 m.2)) = fiberPoints := by
  have hR : ∀ m : V × Fin 3, dir m.1 m.2 ∈ setR := by
    have h1 : (Finset.univ.filter fun m : V × Fin 3 => dir m.1 m.2 ∈ setR).card = 24 := by
      have h3 := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun m : V × Fin 3 => dir m.1 m.2 ∈ setR)
        (f := fun m => dir m.1 m.2) (t := setR) fun m hm => (Finset.mem_filter.1 hm).2
      rw [h3, Finset.sum_congr rfl (g := fun _ => 4)]
      · simp [card_setR]
      · intro v hv
        rw [Finset.filter_filter, ← hfour v hv]
        refine congrArg _ (Finset.filter_congr fun m _ => ?_)
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hv, h⟩⟩
    have h2 := Finset.eq_univ_of_card _ (h1.trans (by simp))
    intro m
    have h3 := Finset.mem_univ m
    rw [← h2] at h3
    exact (Finset.mem_filter.1 h3).2
  have hR0 : ∀ v ∈ setR, v ≠ 0 := fun v hv => (Finset.mem_filter.1 hv).2.1
  choose pivot hpivot using fun v (hv : v ∈ setR) => pivot_exists v (hR0 v hv)
  let reps : (v : V) → v ∈ setR → Finset V := fun v hv =>
    Finset.univ.filter fun y => y (pivot v hv) = 0
  have e : ∀ v (hv : v ∈ setR),
      {m : V × Fin 3 // dir m.1 m.2 = v} ≃ {y : V // y (pivot v hv) = 0} := by
    intro v hv
    refine Fintype.equivOfCardEq ?_
    rw [Fintype.card_subtype, Fintype.card_subtype, hfour v hv, card_coordinate_zero]
  let slot : (v : V) → v ∈ setR → (m : V × Fin 3) → dir m.1 m.2 = v → V :=
    fun v hv m h => (e v hv ⟨m, h⟩).1
  let rep : V × Fin 3 → V := fun m => slot (dir m.1 m.2) (hR m) m rfl
  have hrep : ∀ m v (hv : v ∈ setR) (h : dir m.1 m.2 = v), rep m = slot v hv m h := by
    intro m v hv h
    subst h
    rfl
  let d : V → Fin 3 → U := fun y k => pt (x + dir y k) (rep (y, k)) - pt x y
  have hred : ∀ y k, red (d y k) = dir y k := by
    intro y k
    rw [red_pt_sub, add_add_self_V]
  have hpair : ∀ m : V × Fin 3, pair (pt x m.1) (d m.1 m.2) =
      {pt (x + dir m.1 m.2) (rep m), pt (x + dir m.1 m.2) (rep m + dir m.1 m.2)} := fun m =>
    pair_sub_eq (pt_reflect x m.1 (dir m.1 m.2) (rep m))
  have hmem : ∀ (m : V × Fin 3) z, z ∈ pair (pt x m.1) (d m.1 m.2) →
      ∃ r, z = pt (x + dir m.1 m.2) r ∧ (r = rep m ∨ r = rep m + dir m.1 m.2) := by
    intro m z hz
    rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩
  have hzero : ∀ m v (hv : v ∈ setR) (h : dir m.1 m.2 = v), rep m (pivot v hv) = 0 := by
    intro m v hv h
    rw [hrep m v hv h]
    exact (e v hv ⟨m, h⟩).2
  refine ⟨d, fun y k => ⟨addOrderOf_of_red_ne_zero _ ?_, hred y k⟩, ?_, ?_⟩
  · rw [hred]
    exact hR0 _ (hR (y, k))
  · intro m m' hne
    refine Finset.disjoint_left.2 fun z hz hz' => hne ?_
    obtain ⟨r, hr, hr'⟩ := hmem m z hz
    obtain ⟨s, hs, hs'⟩ := hmem m' z hz'
    obtain ⟨h1, rfl⟩ := pt_inj.1 (hr.symm.trans hs)
    have hv : dir m'.1 m'.2 = dir m.1 m.2 := (add_left_cancel h1).symm
    rw [hv] at hs'
    have hp := hR m
    have h0 := hzero m _ hp rfl
    have h0' := hzero m' _ hp hv
    have h01 : ∀ a b : V, ∀ v : V, ∀ i : Fin 3, v i = 1 → a i = 0 → b i = 0 →
        ∀ r : V, (r = a ∨ r = a + v) → (r = b ∨ r = b + v) → a = b := by
      intro a b v i hvi ha hb r h1 h2
      have hbad : ∀ c : V, c i = 0 → (c + v) i ≠ 0 := by
        intro c hc
        rw [Pi.add_apply, hc, hvi]
        decide
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
      · exact h2
      · exact absurd (h2 ▸ ha) (hbad b hb)
      · exact absurd (h2.symm ▸ hb) (hbad a ha)
      · exact add_right_cancel h2
    have heq : rep m = rep m' :=
      h01 _ _ _ _ (hpivot _ hp) h0 h0' r hr' hs'
    rw [hrep m _ hp rfl, hrep m' _ hp hv] at heq
    exact congrArg Subtype.val ((e _ hp).injective (Subtype.ext heq))
  · ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiberPoints, Finset.mem_image,
      Finset.mem_product, and_true]
    constructor
    · rintro ⟨m, hm⟩
      obtain ⟨r, hr, -⟩ := hmem m z hm
      exact ⟨(x + dir m.1 m.2, r), add_mem_setR x _ hx (hR m), hr.symm⟩
    · rintro ⟨⟨a, y⟩, ha, rfl⟩
      set v := a + x with hvdef
      have hv : v ∈ setR := by
        rw [hvdef, add_comm]
        exact add_mem_setR x a hx ha
      have hxv : x + v = a := add_self_add_V x a
      obtain ⟨r, hr0, hry⟩ : ∃ r : V, r (pivot v hv) = 0 ∧ (y = r ∨ y = r + v) := by
        by_cases hy : y (pivot v hv) = 0
        · exact ⟨y, hy, Or.inl rfl⟩
        · refine ⟨y + v, ?_, Or.inr ?_⟩
          · rw [Pi.add_apply, hpivot v hv]
            exact (by decide : ∀ t : ZMod 2, t ≠ 0 → t + 1 = 0) _ hy
          · exact ((by decide : ∀ p q : V, p + q + q = p) y v).symm
      obtain ⟨⟨m, hm⟩, hme⟩ := (e v hv).surjective ⟨r, hr0⟩
      have hrm : rep m = r := by
        rw [hrep m v hv hm]
        exact congrArg Subtype.val hme
      refine ⟨m, ?_⟩
      rw [hpair, hm, hrm, hxv, Finset.mem_insert, Finset.mem_singleton]
      rcases hry with h | h
      · exact Or.inl (by rw [← h])
      · exact Or.inr (by rw [← h])

theorem lem_fibers (t : ZMod 9) (ht : t = 2 ∨ t = 5 ∨ t = 8) (dir : V → Fin 3 → V)
    (hfour : ∀ v ∈ setR, (Finset.univ.filter fun m : V × Fin 3 => dir m.1 m.2 = v).card = 4) :
    ∃ d : V → Fin 3 → U,
      (∀ y k, addOrderOf (d y k) = 4 ∧ red (d y k) = dir y k) ∧
      Pairwise (Function.onFun Disjoint fun m : V × Fin 3 =>
        pair (pt (if t = 2 then vecE else 0) m.1) (d m.1 m.2)) ∧
      Finset.univ.biUnion (fun m : V × Fin 3 =>
        pair (pt (if t = 2 then vecE else 0) m.1) (d m.1 m.2)) = fiberPoints := by
  refine fibers_aux _ ?_ dir hfour
  rcases ht with rfl | rfl | rfl <;> decide

def chLabel (q : ZMod 2) (s : V) (k : Fin 3) : Label :=
  ![(vecA + (Pi.single 2 q : V), embed s),
    (vecB + (Pi.single 2 (q + s 0) : V), embed ![q, s 1, s 2]),
    (vecA + vecB + (Pi.single 2 (s 0) : V), embed ![q, s 1, s 2])] k

def chDir (q : ZMod 2) (s : V) (k : Fin 3) : V :=
  ![vecA + (Pi.single 1 (s 1) : V),
    vecE + vecB + (q + s 0) • (vecA + vecB),
    vecB + s 0 • (vecA + vecE)] k

lemma chDir_dot (q : ZMod 2) (s : V) (k : Fin 3) : (chLabel q s k).1 ⬝ᵥ chDir q s k = 1 := by
  revert q s k
  decide

lemma chDir_mem (q : ZMod 2) (s : V) (k : Fin 3) : chDir q s k ∈ setR := by
  revert q s k
  decide

lemma chDir_four (q : ZMod 2) :
    ∀ v ∈ setR, (Finset.univ.filter fun m : V × Fin 3 => chDir q m.1 m.2 = v).card = 4 := by
  revert q
  decide

lemma chLabel_sum (q : ZMod 2) (s : V) : ∑ k, chLabel q s k = (0, embed s) := by
  revert q s
  decide

lemma chLabel_row (q q' : ZMod 2) (s s' : V) (k k' : Fin 3)
    (h : (chLabel q s k).1 = (chLabel q' s' k').1) : k = k' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have hw : ∀ q : ZMod 2, ∀ s : V, ∀ k : Fin 3,
      (chLabel q s k).1 0 = ![1, 0, 1] k ∧ (chLabel q s k).1 1 = ![0, 1, 1] k := by decide
  rw [(hw q s k).1, (hw q' s' k').1] at h0
  rw [(hw q s k).2, (hw q' s' k').2] at h1
  exact (by decide : ∀ a b : Fin 3, (![1, 0, 1] a : ZMod 2) = ![1, 0, 1] b →
    (![0, 1, 1] a : ZMod 2) = ![0, 1, 1] b → a = b) k k' h0 h1

lemma chLabel_row_injective (k : Fin 3) :
    Function.Injective fun m : ZMod 2 × V => chLabel m.1 m.2 k := by
  unfold Function.Injective
  revert k
  decide

lemma chLabel_injective :
    Function.Injective fun m : ZMod 2 × V × Fin 3 => chLabel m.1 m.2.1 m.2.2 := by
  rintro ⟨q, s, k⟩ ⟨q', s', k'⟩ h
  dsimp only at h
  have hk := chLabel_row q q' s s' k k' (congrArg Prod.fst h)
  subst hk
  have := chLabel_row_injective k (a₁ := (q, s)) (a₂ := (q', s')) h
  rw [Prod.mk.injEq] at this
  rw [this.1, this.2]

lemma chLabel_mem (q : ZMod 2) (s : V) (k : Fin 3) :
    (chLabel q s k).1 ∈ setR ∧ ∃ s' : V, embed s' = (chLabel q s k).2 := by
  revert q s k
  decide

lemma embed_injective : Function.Injective embed := by
  unfold Function.Injective
  decide

theorem lem_interchange :
    ∃ (ch : Fin 2 → V → Fin 3 → Label) (d : Fin 2 → V → Fin 3 → U),
      (Function.Injective fun m : Fin 2 × V × Fin 3 => ch m.1 m.2.1 m.2.2) ∧
      (∀ l : Label, (∃ q s k, ch q s k = l) ↔ l.1 ∈ setR ∧ ∃ s : V, embed s = l.2) ∧
      (∀ q, Pairwise (Function.onFun Disjoint fun m : V × Fin 3 =>
          pair (pt 0 m.1) (d q m.1 m.2)) ∧
        Finset.univ.biUnion (fun m : V × Fin 3 => pair (pt 0 m.1) (d q m.1 m.2)) = fiberPoints) ∧
      (∀ q s k, addOrderOf (d q s k) = 4 ∧ (ch q s k).1 ⬝ᵥ red (d q s k) = 1) ∧
      ∀ q s, ∑ k, ch q s k = (0, embed s) := by
  have h : ∀ q : ZMod 2, ∃ d : V → Fin 3 → U,
      (∀ y k, addOrderOf (d y k) = 4 ∧ red (d y k) = chDir q y k) ∧
      Pairwise (Function.onFun Disjoint fun m : V × Fin 3 => pair (pt 0 m.1) (d m.1 m.2)) ∧
      Finset.univ.biUnion (fun m : V × Fin 3 => pair (pt 0 m.1) (d m.1 m.2)) = fiberPoints :=
    fun q => fibers_aux 0 (Or.inl rfl) (chDir q) (chDir_four q)
  choose d hd using h
  refine ⟨chLabel, d, chLabel_injective, fun l => ?_, fun q => (hd q).2, fun q s k => ?_,
    fun q s => chLabel_sum q s⟩
  · have himage : Finset.univ.image (fun m : ZMod 2 × V × Fin 3 => chLabel m.1 m.2.1 m.2.2) =
        setR ×ˢ Finset.univ.image embed := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hx
        have := chLabel_mem m.1 m.2.1 m.2.2
        exact Finset.mem_product.2 ⟨this.1, by simpa using this.2⟩
      · rw [Finset.card_product, Finset.card_image_of_injective _ embed_injective,
          Finset.card_image_of_injective _ chLabel_injective, card_setR]
        simp [Fintype.card_prod, ZMod.card]
    have := Finset.ext_iff.1 himage l
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_product, Prod.exists] at this
    exact this
  · refine ⟨((hd q).1 s k).1, ?_⟩
    rw [((hd q).1 s k).2]
    exact chDir_dot q s k

end Lander
