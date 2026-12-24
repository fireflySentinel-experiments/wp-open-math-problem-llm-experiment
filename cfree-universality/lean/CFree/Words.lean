module

public import CFree.Theorem2.TM2ToCounter
public import CFree.Theorem2.RecordSystem
public import CFree.Transfer

@[expose] public section

namespace CherlinShelah.Words

open CFree CFree.Transfer

abbrev Instr : Type := ℕ × ℕ × ℕ × ℕ

abbrev RawMachine : Type := ℕ × ℕ × List Instr

def arity (R : ℕ) (a : Instr) : ℕ := if a.2.2.1 < 2 then R + 3 else R + 2

def arities (x : RawMachine) : List ℕ := x.2.2.map (arity x.2.1)

def sortAt (R : ℕ) (a : Instr) (k : ℕ) : ℕ :=
  if k < 2 then 0 else if k < R + 2 then k - 1 else a.2.2.2 + 1

def stateAt (a : Instr) (b : Bool) : ℕ := cond b a.2.1 a.1

def timeAt (b : Bool) : ℕ := cond b 1 0

def regAt (R : ℕ) (a : Instr) (b : Bool) (r : ℕ) : ℕ :=
  if b = true ∧ a.2.2.1 < 2 ∧ a.2.2.2 = r then R + 2 else r + 2

def succs (R : ℕ) (a : Instr) : List (ℕ × ℕ) :=
  if a.2.2.1 = 0 then [(a.2.2.2 + 2, R + 2)]
  else if a.2.2.1 = 1 then [(R + 2, a.2.2.2 + 2)] else []

def Clash {V : Type*} (R j₁ j₂ : ℕ) (a₁ a₂ : Instr) (z₁ z₂ : ℕ → V) : Prop :=
  (∃ p < arity R a₁, ∃ q < arity R a₂, z₁ p = z₂ q ∧ sortAt R a₁ p ≠ sortAt R a₂ q) ∨
  (∃ b₁ b₂ : Bool, z₁ (timeAt b₁) = z₂ (timeAt b₂) ∧
    (stateAt a₁ b₁ ≠ stateAt a₂ b₂ ∨ ∃ r < R, z₁ (regAt R a₁ b₁ r) ≠ z₂ (regAt R a₂ b₂ r))) ∨
  (z₁ 0 = z₂ 0 ∧ (j₁ ≠ j₂ ∨ ∃ p < arity R a₁, p < arity R a₂ ∧ z₁ p ≠ z₂ p)) ∨
  (a₁.2.2.2 = a₂.2.2.2 ∧ ∃ s ∈ succs R a₁, ∃ t ∈ succs R a₂,
    ¬(z₁ s.1 = z₂ t.1 ↔ z₁ s.2 = z₂ t.2)) ∨
  (a₁.2.2.1 = 2 ∧ a₁.2.2.2 = a₂.2.2.2 ∧ ∃ t ∈ succs R a₂, z₁ (a₁.2.2.2 + 2) = z₂ t.2)

def clashB (R j₁ j₂ : ℕ) (a₁ a₂ : Instr) (l₁ l₂ : List ℕ) : Bool :=
  listAny (fun p => listAny (fun q => (listGetDNat l₁ p == listGetDNat l₂ q) &&
      !(sortAt R a₁ p == sortAt R a₂ q)) (List.range (arity R a₂))) (List.range (arity R a₁)) ||
  listAny (fun b₁ => listAny (fun b₂ =>
      (listGetDNat l₁ (timeAt b₁) == listGetDNat l₂ (timeAt b₂)) &&
      (!(stateAt a₁ b₁ == stateAt a₂ b₂) ||
        listAny (fun r => !(listGetDNat l₁ (regAt R a₁ b₁ r) == listGetDNat l₂ (regAt R a₂ b₂ r)))
          (List.range R))) [false, true]) [false, true] ||
  ((listGetDNat l₁ 0 == listGetDNat l₂ 0) &&
    (!(j₁ == j₂) ||
      listAny (fun p => decide (p < arity R a₂) && !(listGetDNat l₁ p == listGetDNat l₂ p))
        (List.range (arity R a₁)))) ||
  ((a₁.2.2.2 == a₂.2.2.2) && listAny (fun s => listAny (fun t =>
      !((listGetDNat l₁ s.1 == listGetDNat l₂ t.1) == (listGetDNat l₁ s.2 == listGetDNat l₂ t.2)))
      (succs R a₂)) (succs R a₁)) ||
  ((a₁.2.2.1 == 2) && (a₁.2.2.2 == a₂.2.2.2) &&
    listAny (fun t => listGetDNat l₁ (a₁.2.2.2 + 2) == listGetDNat l₂ t.2) (succs R a₂))

lemma clashB_iff (R j₁ j₂ : ℕ) (a₁ a₂ : Instr) (l₁ l₂ : List ℕ) :
    clashB R j₁ j₂ a₁ a₂ l₁ l₂ = true ↔
      Clash R j₁ j₂ a₁ a₂ (listGetDNat l₁) (listGetDNat l₂) := by
  have key : ∀ (p q : Prop) [Decidable p] [Decidable q],
      (!(decide p == decide q)) = true ↔ ¬(p ↔ q) := by
    intro p q _ _
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  have hsucc : ∀ s t : ℕ × ℕ,
      (!((listGetDNat l₁ s.1 == listGetDNat l₂ t.1) ==
          (listGetDNat l₁ s.2 == listGetDNat l₂ t.2))) = true ↔
        ¬(listGetDNat l₁ s.1 = listGetDNat l₂ t.1 ↔ listGetDNat l₁ s.2 = listGetDNat l₂ t.2) := by
    intro s t
    exact key _ _
  unfold clashB Clash
  simp only [Bool.or_eq_true, Bool.and_eq_true, listAny_eq_true, hsucc, or_assoc, and_assoc,
    List.mem_range, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq, decide_eq_true_eq,
    List.mem_cons, List.not_mem_nil, or_false]
  have hb : ∀ P : Bool → Prop, (∃ b, (b = false ∨ b = true) ∧ P b) ↔ ∃ b, P b := by
    intro P
    exact exists_congr fun b => by cases b <;> simp
  simp only [hb]

def WellFormed (R : ℕ) (a : Instr) : Prop := a.2.2.1 < 3 → a.2.2.2 < R

lemma two_le_arity (R : ℕ) (a : Instr) : 2 ≤ arity R a := by
  unfold arity
  split <;> omega

lemma timeAt_lt (R : ℕ) (a : Instr) (b : Bool) : timeAt b < arity R a := by
  have := two_le_arity R a
  cases b <;> simp [timeAt] <;> omega

lemma regAt_lt {R r : ℕ} (a : Instr) (b : Bool) (h : r < R) : regAt R a b r < arity R a := by
  unfold regAt arity
  split_ifs <;> omega

lemma succs_lt {R : ℕ} {a : Instr} (hw : WellFormed R a) {s : ℕ × ℕ} (hs : s ∈ succs R a) :
    s.1 < arity R a ∧ s.2 < arity R a := by
  unfold succs at hs
  unfold WellFormed at hw
  unfold arity
  split_ifs at hs with h0 h1
  · rw [List.mem_singleton] at hs
    subst hs
    have := hw (by omega)
    simp only [h0]
    constructor <;> split_ifs <;> omega
  · rw [List.mem_singleton] at hs
    subst hs
    have := hw (by omega)
    simp only [h1]
    constructor <;> split_ifs <;> omega
  · simp at hs

lemma Clash.congr {V W : Type*} {R j₁ j₂ : ℕ} {a₁ a₂ : Instr} (h₁ : WellFormed R a₁)
    (h₂ : WellFormed R a₂) {z₁ z₂ : ℕ → V} {w₁ w₂ : ℕ → W}
    (h : ∀ p < arity R a₁, ∀ q < arity R a₂, z₁ p = z₂ q ↔ w₁ p = w₂ q)
    (c : Clash R j₁ j₂ a₁ a₂ z₁ z₂) : Clash R j₁ j₂ a₁ a₂ w₁ w₂ := by
  have h0₁ : 0 < arity R a₁ := lt_of_lt_of_le Nat.two_pos (two_le_arity R a₁)
  have h0₂ : 0 < arity R a₂ := lt_of_lt_of_le Nat.two_pos (two_le_arity R a₂)
  rcases c with ⟨p, hp, q, hq, he, hne⟩ | ⟨b₁, b₂, ht, hd⟩ | ⟨h0, hd⟩ | ⟨hr, s, hs, t, ht, hd⟩ |
    ⟨hk, hr, t, ht, he⟩
  · exact Or.inl ⟨p, hp, q, hq, (h p hp q hq).mp he, hne⟩
  · refine Or.inr (Or.inl ⟨b₁, b₂, (h _ (timeAt_lt _ _ _) _ (timeAt_lt _ _ _)).mp ht, ?_⟩)
    refine hd.imp_right fun ⟨r, hr, hne⟩ => ⟨r, hr, fun e => hne ?_⟩
    exact (h _ (regAt_lt _ _ hr) _ (regAt_lt _ _ hr)).mpr e
  · refine Or.inr (Or.inr (Or.inl ⟨(h 0 h0₁ 0 h0₂).mp h0, ?_⟩))
    exact hd.imp_right fun ⟨p, hp, hp', hne⟩ => ⟨p, hp, hp', fun e => hne ((h p hp p hp').mpr e)⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hr, s, hs, t, ht, ?_⟩)))
    rwa [← h _ (succs_lt h₁ hs).1 _ (succs_lt h₂ ht).1,
      ← h _ (succs_lt h₁ hs).2 _ (succs_lt h₂ ht).2]
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hk, hr, t, ht, ?_⟩)))
    have hlt : a₁.2.2.2 + 2 < arity R a₁ := by
      have := h₁ (by omega)
      unfold arity
      split <;> omega
    exact (h _ hlt _ (succs_lt h₂ ht).2).mp he

def instr (x : RawMachine) (j : ℕ) : Instr := x.2.2.getD j (0, 0, 0, 0)

def width (x : RawMachine) (j : ℕ) : ℕ := arity x.2.1 (instr x j)

def fresh (r : ℕ) (l : List ℕ) : ℕ := (l.flatMap fun v => bif decide (r ≤ v) then [v] else []).length

def pairStructure (x : RawMachine) (j₁ j₂ : ℕ) (l : List ℕ) : FinStructure :=
  (width x j₁ + fresh (width x j₁) l, [(j₁, List.range (width x j₁)), (j₂, l)])

def obstructed (x : RawMachine) (j₁ j₂ : ℕ) (l : List ℕ) : Bool :=
  isFact (arities x) (width x j₁ + fresh (width x j₁) l) (j₂, l) &&
    clashB x.2.1 j₁ j₂ (instr x j₁) (instr x j₂) (List.range (width x j₁)) l

def obstructions (x : RawMachine) : List FinStructure :=
  (List.range x.2.2.length).flatMap fun j₁ =>
    (List.range x.2.2.length).flatMap fun j₂ =>
      (allLists (width x j₁ + width x j₂) (width x j₂)).flatMap fun l =>
        bif obstructed x j₁ j₂ l then [pairStructure x j₁ j₂ l] else []

lemma primrec_arity {α : Type*} [Primcodable α] {R : α → ℕ} {a : α → Instr} (hR : Primrec R)
    (ha : Primrec a) : Primrec fun x => arity (R x) (a x) := by
  have h : Primrec fun x => (a x).2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ha))
  exact Primrec.ite (Primrec.nat_lt.comp h (Primrec.const 2))
    (Primrec.nat_add.comp hR (Primrec.const 3)) (Primrec.nat_add.comp hR (Primrec.const 2))

lemma primrec_arities : Primrec arities := by
  refine Primrec.list_map (Primrec.snd.comp Primrec.snd) ?_
  exact (primrec_arity (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂

lemma primrec_width {α : Type*} [Primcodable α] {x : α → RawMachine} {j : α → ℕ}
    (hx : Primrec x) (hj : Primrec j) : Primrec fun a => width (x a) (j a) :=
  primrec_arity (Primrec.fst.comp (Primrec.snd.comp hx))
    ((Primrec.list_getD (0, 0, 0, 0)).comp (Primrec.snd.comp (Primrec.snd.comp hx)) hj)

lemma primrec_fresh {α : Type*} [Primcodable α] {r : α → ℕ} {l : α → List ℕ} (hr : Primrec r)
    (hl : Primrec l) : Primrec fun a => fresh (r a) (l a) := by
  refine Primrec.list_length.comp (Primrec.list_flatMap hl ?_)
  refine (Primrec.cond (Primrec.nat_le.comp (hr.comp Primrec.fst) Primrec.snd).decide
    (Primrec.list_cons.comp Primrec.snd (Primrec.const [])) (Primrec.const [])).to₂

lemma primrec_sortAt {α : Type*} [Primcodable α] {R k : α → ℕ} {a : α → Instr} (hR : Primrec R)
    (ha : Primrec a) (hk : Primrec k) : Primrec fun x => sortAt (R x) (a x) (k x) := by
  have h : Primrec fun x => (a x).2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ha))
  exact Primrec.ite (Primrec.nat_lt.comp hk (Primrec.const 2)) (Primrec.const 0)
    (Primrec.ite (Primrec.nat_lt.comp hk (Primrec.nat_add.comp hR (Primrec.const 2)))
      (Primrec.nat_sub.comp hk (Primrec.const 1)) (Primrec.succ.comp h))

lemma primrec_stateAt {α : Type*} [Primcodable α] {a : α → Instr} {b : α → Bool}
    (ha : Primrec a) (hb : Primrec b) : Primrec fun x => stateAt (a x) (b x) :=
  Primrec.cond hb (Primrec.fst.comp (Primrec.snd.comp ha)) (Primrec.fst.comp ha)

lemma primrec_timeAt {α : Type*} [Primcodable α] {b : α → Bool} (hb : Primrec b) :
    Primrec fun x => timeAt (b x) :=
  Primrec.cond hb (Primrec.const 1) (Primrec.const 0)

lemma primrec_regAt {α : Type*} [Primcodable α] {R r : α → ℕ} {a : α → Instr} {b : α → Bool}
    (hR : Primrec R) (ha : Primrec a) (hb : Primrec b) (hr : Primrec r) :
    Primrec fun x => regAt (R x) (a x) (b x) (r x) := by
  have h1 : Primrec fun x => (a x).2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ha))
  have h2 : Primrec fun x => (a x).2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ha))
  exact Primrec.ite
    ((Primrec.eq.comp hb (Primrec.const true)).and
      ((Primrec.nat_lt.comp h1 (Primrec.const 2)).and (Primrec.eq.comp h2 hr)))
    (Primrec.nat_add.comp hR (Primrec.const 2)) (Primrec.nat_add.comp hr (Primrec.const 2))

lemma primrec_succs {α : Type*} [Primcodable α] {R : α → ℕ} {a : α → Instr} (hR : Primrec R)
    (ha : Primrec a) : Primrec fun x => succs (R x) (a x) := by
  have h1 : Primrec fun x => (a x).2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ha))
  have h2 : Primrec fun x => (a x).2.2.2 + 2 :=
    Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ha)))
      (Primrec.const 2)
  have h3 : Primrec fun x => R x + 2 := Primrec.nat_add.comp hR (Primrec.const 2)
  exact Primrec.ite (Primrec.eq.comp h1 (Primrec.const 0))
    (Primrec.list_cons.comp (h2.pair h3) (Primrec.const []))
    (Primrec.ite (Primrec.eq.comp h1 (Primrec.const 1))
      (Primrec.list_cons.comp (h3.pair h2) (Primrec.const [])) (Primrec.const []))

abbrev ClashArg : Type := ℕ × ℕ × ℕ × Instr × Instr × List ℕ × List ℕ

abbrev ClashArg.R (c : ClashArg) : ℕ := c.1

abbrev ClashArg.j₁ (c : ClashArg) : ℕ := c.2.1

abbrev ClashArg.j₂ (c : ClashArg) : ℕ := c.2.2.1

abbrev ClashArg.a₁ (c : ClashArg) : Instr := c.2.2.2.1

abbrev ClashArg.a₂ (c : ClashArg) : Instr := c.2.2.2.2.1

abbrev ClashArg.l₁ (c : ClashArg) : List ℕ := c.2.2.2.2.2.1

abbrev ClashArg.l₂ (c : ClashArg) : List ℕ := c.2.2.2.2.2.2

lemma primrec_clashArg :
    Primrec ClashArg.R ∧ Primrec ClashArg.j₁ ∧ Primrec ClashArg.j₂ ∧ Primrec ClashArg.a₁ ∧
      Primrec ClashArg.a₂ ∧ Primrec ClashArg.l₁ ∧ Primrec ClashArg.l₂ := by
  have h1 : Primrec fun c : ClashArg => c.2 := Primrec.snd
  have h2 : Primrec fun c : ClashArg => c.2.2 := Primrec.snd.comp h1
  have h3 : Primrec fun c : ClashArg => c.2.2.2 := Primrec.snd.comp h2
  have h4 : Primrec fun c : ClashArg => c.2.2.2.2 := Primrec.snd.comp h3
  have h5 : Primrec fun c : ClashArg => c.2.2.2.2.2 := Primrec.snd.comp h4
  exact ⟨Primrec.fst, Primrec.fst.comp h1, Primrec.fst.comp h2, Primrec.fst.comp h3,
    Primrec.fst.comp h4, Primrec.fst.comp h5, Primrec.snd.comp h5⟩

lemma primrec_clashB_sort : Primrec fun c : ClashArg =>
    listAny (fun p => listAny (fun q => (listGetDNat c.l₁ p == listGetDNat c.l₂ q) &&
      !(sortAt c.R c.a₁ p == sortAt c.R c.a₂ q)) (List.range (arity c.R c.a₂)))
      (List.range (arity c.R c.a₁)) := by
  obtain ⟨hR, _, _, ha₁, ha₂, hl₁, hl₂⟩ := primrec_clashArg
  refine primrec_listAny (Primrec.list_range.comp (primrec_arity hR ha₁)) ?_
  refine primrec_listAny (Primrec.list_range.comp
    (primrec_arity (hR.comp Primrec.fst) (ha₂.comp Primrec.fst))) ?_
  have hc : Primrec fun y : (ClashArg × ℕ) × ℕ => y.1.1 := Primrec.fst.comp Primrec.fst
  have hp : Primrec fun y : (ClashArg × ℕ) × ℕ => y.1.2 := Primrec.snd.comp Primrec.fst
  exact Primrec.and.comp
    (Primrec.beq.comp (primrec_listGetDNat.comp (hl₁.comp hc) hp)
      (primrec_listGetDNat.comp (hl₂.comp hc) Primrec.snd))
    (Primrec.not.comp (Primrec.beq.comp (primrec_sortAt (hR.comp hc) (ha₁.comp hc) hp)
      (primrec_sortAt (hR.comp hc) (ha₂.comp hc) Primrec.snd)))

lemma primrec_clashB_time : Primrec fun c : ClashArg =>
    listAny (fun b₁ => listAny (fun b₂ =>
      (listGetDNat c.l₁ (timeAt b₁) == listGetDNat c.l₂ (timeAt b₂)) &&
      (!(stateAt c.a₁ b₁ == stateAt c.a₂ b₂) ||
        listAny (fun r => !(listGetDNat c.l₁ (regAt c.R c.a₁ b₁ r) ==
          listGetDNat c.l₂ (regAt c.R c.a₂ b₂ r))) (List.range c.R))) [false, true])
      [false, true] := by
  obtain ⟨hR, _, _, ha₁, ha₂, hl₁, hl₂⟩ := primrec_clashArg
  refine primrec_listAny (Primrec.const [false, true]) ?_
  refine primrec_listAny (Primrec.const [false, true]) ?_
  have hc : Primrec fun y : (ClashArg × Bool) × Bool => y.1.1 := Primrec.fst.comp Primrec.fst
  have hb₁ : Primrec fun y : (ClashArg × Bool) × Bool => y.1.2 := Primrec.snd.comp Primrec.fst
  refine Primrec.and.comp
    (Primrec.beq.comp (primrec_listGetDNat.comp (hl₁.comp hc) (primrec_timeAt hb₁))
      (primrec_listGetDNat.comp (hl₂.comp hc) (primrec_timeAt Primrec.snd)))
    (Primrec.or.comp
      (Primrec.not.comp (Primrec.beq.comp (primrec_stateAt (ha₁.comp hc) hb₁)
        (primrec_stateAt (ha₂.comp hc) Primrec.snd))) ?_)
  refine primrec_listAny (Primrec.list_range.comp (hR.comp hc)) ?_
  have hc' : Primrec fun y : ((ClashArg × Bool) × Bool) × ℕ => y.1.1.1 :=
    hc.comp Primrec.fst
  have hb₁' : Primrec fun y : ((ClashArg × Bool) × Bool) × ℕ => y.1.1.2 :=
    hb₁.comp Primrec.fst
  have hb₂' : Primrec fun y : ((ClashArg × Bool) × Bool) × ℕ => y.1.2 :=
    Primrec.snd.comp Primrec.fst
  exact Primrec.not.comp (Primrec.beq.comp
    (primrec_listGetDNat.comp (hl₁.comp hc')
      (primrec_regAt (hR.comp hc') (ha₁.comp hc') hb₁' Primrec.snd))
    (primrec_listGetDNat.comp (hl₂.comp hc')
      (primrec_regAt (hR.comp hc') (ha₂.comp hc') hb₂' Primrec.snd)))

lemma primrec_clashB_source : Primrec fun c : ClashArg =>
    (listGetDNat c.l₁ 0 == listGetDNat c.l₂ 0) &&
    (!(c.j₁ == c.j₂) ||
      listAny (fun p => decide (p < arity c.R c.a₂) &&
        !(listGetDNat c.l₁ p == listGetDNat c.l₂ p)) (List.range (arity c.R c.a₁))) := by
  obtain ⟨hR, hj₁, hj₂, ha₁, ha₂, hl₁, hl₂⟩ := primrec_clashArg
  refine Primrec.and.comp
    (Primrec.beq.comp (primrec_listGetDNat.comp hl₁ (Primrec.const 0))
      (primrec_listGetDNat.comp hl₂ (Primrec.const 0)))
    (Primrec.or.comp (Primrec.not.comp (Primrec.beq.comp hj₁ hj₂)) ?_)
  refine primrec_listAny (Primrec.list_range.comp (primrec_arity hR ha₁)) ?_
  exact Primrec.and.comp
    (Primrec.nat_lt.comp Primrec.snd
      (primrec_arity (hR.comp Primrec.fst) (ha₂.comp Primrec.fst))).decide
    (Primrec.not.comp (Primrec.beq.comp
      (primrec_listGetDNat.comp (hl₁.comp Primrec.fst) Primrec.snd)
      (primrec_listGetDNat.comp (hl₂.comp Primrec.fst) Primrec.snd)))

lemma primrec_clashB_succ : Primrec fun c : ClashArg =>
    (c.a₁.2.2.2 == c.a₂.2.2.2) && listAny (fun s => listAny (fun t =>
      !((listGetDNat c.l₁ s.1 == listGetDNat c.l₂ t.1) ==
        (listGetDNat c.l₁ s.2 == listGetDNat c.l₂ t.2))) (succs c.R c.a₂)) (succs c.R c.a₁) := by
  obtain ⟨hR, _, _, ha₁, ha₂, hl₁, hl₂⟩ := primrec_clashArg
  have hreg : ∀ {a : ClashArg → Instr}, Primrec a → Primrec fun c => (a c).2.2.2 := fun ha =>
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ha))
  refine Primrec.and.comp (Primrec.beq.comp (hreg ha₁) (hreg ha₂)) ?_
  refine primrec_listAny (primrec_succs hR ha₁) ?_
  refine primrec_listAny (primrec_succs (hR.comp Primrec.fst) (ha₂.comp Primrec.fst)) ?_
  have hc : Primrec fun y : (ClashArg × ℕ × ℕ) × ℕ × ℕ => y.1.1 := Primrec.fst.comp Primrec.fst
  have hs : Primrec fun y : (ClashArg × ℕ × ℕ) × ℕ × ℕ => y.1.2 := Primrec.snd.comp Primrec.fst
  exact Primrec.not.comp (Primrec.beq.comp
    (Primrec.beq.comp (primrec_listGetDNat.comp (hl₁.comp hc) (Primrec.fst.comp hs))
      (primrec_listGetDNat.comp (hl₂.comp hc) (Primrec.fst.comp Primrec.snd)))
    (Primrec.beq.comp (primrec_listGetDNat.comp (hl₁.comp hc) (Primrec.snd.comp hs))
      (primrec_listGetDNat.comp (hl₂.comp hc) (Primrec.snd.comp Primrec.snd))))

lemma primrec_clashB_zero : Primrec fun c : ClashArg =>
    (c.a₁.2.2.1 == 2) && (c.a₁.2.2.2 == c.a₂.2.2.2) &&
    listAny (fun t => listGetDNat c.l₁ (c.a₁.2.2.2 + 2) == listGetDNat c.l₂ t.2)
      (succs c.R c.a₂) := by
  obtain ⟨hR, _, _, ha₁, ha₂, hl₁, hl₂⟩ := primrec_clashArg
  have hreg : ∀ {a : ClashArg → Instr}, Primrec a → Primrec fun c => (a c).2.2.2 := fun ha =>
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ha))
  have hkind : Primrec fun c : ClashArg => c.a₁.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ha₁))
  refine Primrec.and.comp (Primrec.and.comp (Primrec.beq.comp hkind (Primrec.const 2))
    (Primrec.beq.comp (hreg ha₁) (hreg ha₂))) ?_
  refine primrec_listAny (primrec_succs hR ha₂) ?_
  exact Primrec.beq.comp
    (primrec_listGetDNat.comp (hl₁.comp Primrec.fst)
      (Primrec.nat_add.comp ((hreg ha₁).comp Primrec.fst) (Primrec.const 2)))
    (primrec_listGetDNat.comp (hl₂.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

lemma primrec_clashB :
    Primrec fun c : ClashArg => clashB c.R c.j₁ c.j₂ c.a₁ c.a₂ c.l₁ c.l₂ :=
  Primrec.or.comp (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp primrec_clashB_sort
    primrec_clashB_time) primrec_clashB_source) primrec_clashB_succ) primrec_clashB_zero

abbrev PairArg : Type := ((RawMachine × ℕ) × ℕ) × List ℕ

lemma primrec_pairArg :
    Primrec (fun z : PairArg => z.1.1.1) ∧ Primrec (fun z : PairArg => z.1.1.2) ∧
      Primrec (fun z : PairArg => z.1.2) ∧ Primrec (fun z : PairArg => z.2) := by
  have h1 : Primrec fun z : PairArg => z.1 := Primrec.fst
  have h2 : Primrec fun z : PairArg => z.1.1 := Primrec.fst.comp h1
  exact ⟨Primrec.fst.comp h2, Primrec.snd.comp h2, Primrec.snd.comp h1, Primrec.snd⟩

lemma primrec_pairSize :
    Primrec fun z : PairArg => width z.1.1.1 z.1.1.2 + fresh (width z.1.1.1 z.1.1.2) z.2 := by
  obtain ⟨hx, hj₁, _, hl⟩ := primrec_pairArg
  have hw := primrec_width hx hj₁
  exact Primrec.nat_add.comp hw (primrec_fresh hw hl)

lemma primrec_instr {α : Type*} [Primcodable α] {x : α → RawMachine} {j : α → ℕ}
    (hx : Primrec x) (hj : Primrec j) : Primrec fun a => instr (x a) (j a) :=
  (Primrec.list_getD (0, 0, 0, 0)).comp (Primrec.snd.comp (Primrec.snd.comp hx)) hj

lemma primrec_clashB_comp {α : Type*} [Primcodable α] {g : α → ClashArg} (hg : Primrec g) :
    Primrec fun a => clashB (g a).R (g a).j₁ (g a).j₂ (g a).a₁ (g a).a₂ (g a).l₁ (g a).l₂ :=
  primrec_clashB.comp hg

lemma primrec_pairFact : Primrec fun z : PairArg =>
    isFact (arities z.1.1.1)
      (width z.1.1.1 z.1.1.2 + fresh (width z.1.1.1 z.1.1.2) z.2) (z.1.2, z.2) := by
  obtain ⟨hx, _, hj₂, hl⟩ := primrec_pairArg
  exact primrec_isFact (primrec_arities.comp hx) primrec_pairSize (hj₂.pair hl)

lemma primrec_pairClash : Primrec fun z : PairArg =>
    clashB z.1.1.1.2.1 z.1.1.2 z.1.2 (instr z.1.1.1 z.1.1.2) (instr z.1.1.1 z.1.2)
      (List.range (width z.1.1.1 z.1.1.2)) z.2 := by
  obtain ⟨hx, hj₁, hj₂, hl⟩ := primrec_pairArg
  have hrange := Primrec.list_range.comp (primrec_width hx hj₁)
  have hR : Primrec fun z : PairArg => z.1.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp hx)
  have harg : Primrec fun z : PairArg =>
      ((z.1.1.1.2.1, z.1.1.2, z.1.2, instr z.1.1.1 z.1.1.2,
        instr z.1.1.1 z.1.2, List.range (width z.1.1.1 z.1.1.2), z.2) : ClashArg) :=
    hR.pair (hj₁.pair (hj₂.pair ((primrec_instr hx hj₁).pair
      ((primrec_instr hx hj₂).pair (hrange.pair hl)))))
  have h := primrec_clashB_comp harg
  exact h

lemma primrec_obstructed :
    Primrec fun z : PairArg => obstructed z.1.1.1 z.1.1.2 z.1.2 z.2 :=
  Primrec.and.comp primrec_pairFact primrec_pairClash

lemma primrec_pairStructure :
    Primrec fun z : PairArg => pairStructure z.1.1.1 z.1.1.2 z.1.2 z.2 := by
  obtain ⟨hx, hj₁, hj₂, hl⟩ := primrec_pairArg
  have hrange := Primrec.list_range.comp (primrec_width hx hj₁)
  exact primrec_pairSize.pair (Primrec.list_cons.comp (hj₁.pair hrange)
    (Primrec.list_cons.comp (hj₂.pair hl) (Primrec.const [])))

lemma primrec_obstructions : Primrec obstructions := by
  have hlen : Primrec fun x : RawMachine => x.2.2.length :=
    Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)
  refine Primrec.list_flatMap (Primrec.list_range.comp hlen) ?_
  refine Primrec.list_flatMap (Primrec.list_range.comp (hlen.comp Primrec.fst)) ?_
  have hx : Primrec fun y : (RawMachine × ℕ) × ℕ => y.1.1 := Primrec.fst.comp Primrec.fst
  have hj₁ : Primrec fun y : (RawMachine × ℕ) × ℕ => y.1.2 := Primrec.snd.comp Primrec.fst
  have hw₁ := primrec_width hx hj₁
  have hw₂ := primrec_width hx (Primrec.snd (α := RawMachine × ℕ) (β := ℕ))
  refine Primrec.list_flatMap (primrec_allLists.comp (Primrec.nat_add.comp hw₁ hw₂) hw₂) ?_
  exact (Primrec.cond primrec_obstructed
    (Primrec.list_cons.comp primrec_pairStructure (Primrec.const []))
    (Primrec.const [])).to₂

lemma mem_obstructions {x : RawMachine} {A : FinStructure} :
    A ∈ obstructions x ↔ ∃ j₁ < x.2.2.length, ∃ j₂ < x.2.2.length, ∃ l : List ℕ,
      l.length = width x j₂ ∧ (∀ v ∈ l, v < width x j₁ + width x j₂) ∧
      obstructed x j₁ j₂ l = true ∧ A = pairStructure x j₁ j₂ l := by
  simp only [obstructions, List.mem_flatMap, List.mem_range, mem_allLists]
  have h : ∀ j₁ j₂ l, A ∈ (bif obstructed x j₁ j₂ l then [pairStructure x j₁ j₂ l] else []) ↔
      obstructed x j₁ j₂ l = true ∧ A = pairStructure x j₁ j₂ l := by
    intro j₁ j₂ l
    cases obstructed x j₁ j₂ l <;> simp
  simp only [h, and_assoc]

lemma fresh_eq (r : ℕ) (l : List ℕ) : fresh r l = (l.filter fun v => decide (r ≤ v)).length := by
  unfold fresh
  congr 1
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih]
    by_cases h : r ≤ a <;> simp [h]

lemma mem_of_fresh {r v : ℕ} {l : List ℕ} (hn : l.Nodup) (hlt : ∀ u ∈ l, u < r + fresh r l)
    (hr : r ≤ v) (hv : v < r + fresh r l) : v ∈ l := by
  have hsub : (l.filter fun u => decide (r ≤ u)).toFinset ⊆ Finset.Ico r (r + fresh r l) := by
    intro u hu
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hu
    exact Finset.mem_Ico.mpr ⟨hu.2, hlt u hu.1⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Nat.card_Ico, List.toFinset_card_of_nodup (hn.filter _), ← fresh_eq]
    omega)
  have : v ∈ (l.filter fun u => decide (r ≤ u)).toFinset := by
    rw [heq]
    exact Finset.mem_Ico.mpr ⟨hr, hv⟩
  rw [List.mem_toFinset, List.mem_filter] at this
  exact this.1

def slot {V : Type*} {n : ℕ} (h : 0 < n) (t : Fin n → V) (k : ℕ) : V := t ⟨k % n, Nat.mod_lt _ h⟩

lemma slot_of_lt {V : Type*} {n k : ℕ} (h : 0 < n) (t : Fin n → V) (hk : k < n) :
    slot h t k = t ⟨k, hk⟩ :=
  congrArg t (Fin.ext (Nat.mod_eq_of_lt hk))

section Machine

variable (M : CounterMachine)

def code (j : Fin M.arrows.length) : Instr :=
  ((M.arrows[j.1]).src.1, (M.arrows[j.1]).dst.1, (M.arrows[j.1]).op.toRaw.1,
    (M.arrows[j.1]).op.toRaw.2)

lemma length_raw : M.toRaw.2.2.length = M.arrows.length := by
  simp [CounterMachine.toRaw]

lemma instr_raw (j : Fin M.arrows.length) : instr M.toRaw j.1 = code M j := by
  simp [instr, code, CounterMachine.toRaw, List.getD_eq_getElem?_getD]

lemma wellFormed_code (j : Fin M.arrows.length) : WellFormed M.numRegs (code M j) := by
  unfold WellFormed code
  cases (M.arrows[j.1]).op <;> simp [RegOp.toRaw]

lemma arity_code (j : Fin M.arrows.length) : arity M.numRegs (code M j) = recArity M j := by
  unfold arity recArity code
  cases (M.arrows[j.1]).op <;> simp [RegOp.toRaw, RegOp.hasDstVal]

lemma width_raw (j : Fin M.arrows.length) : width M.toRaw j.1 = recArity M j := by
  unfold width
  rw [instr_raw]
  exact arity_code M j

lemma recArity_pos (j : Fin M.arrows.length) : 0 < recArity M j :=
  lt_of_lt_of_le Nat.two_pos (two_le_recArity M j)

lemma sortAt_code (j : Fin M.arrows.length) (k : Fin (recArity M j)) :
    sortAt M.numRegs (code M j) k.1 = (fieldKind M j k).elim 0 fun r => r.1 + 1 := by
  unfold sortAt fieldKind
  by_cases h0 : k.1 < 2
  · rw [ite_eq_left h0, dite_eq_left h0]
    rfl
  · rw [ite_eq_right h0, dite_eq_right h0]
    by_cases h1 : k.1 < M.numRegs + 2
    · rw [ite_eq_left h1, dite_eq_left h1]
      simp only [Option.elim]
      omega
    · rw [ite_eq_right h1, dite_eq_right h1]
      have hd := hasDstVal_of_ge h1
      unfold code
      cases h : (M.arrows[j.1]).op <;> simp [h, RegOp.hasDstVal] at hd <;>
        simp [RegOp.toRaw, RegOp.modReg]

lemma sortAt_code_eq_iff (j₁ j₂ : Fin M.arrows.length) (k₁ : Fin (recArity M j₁))
    (k₂ : Fin (recArity M j₂)) :
    sortAt M.numRegs (code M j₁) k₁.1 = sortAt M.numRegs (code M j₂) k₂.1 ↔
      fieldKind M j₁ k₁ = fieldKind M j₂ k₂ := by
  rw [sortAt_code, sortAt_code]
  cases fieldKind M j₁ k₁ <;> cases fieldKind M j₂ k₂ <;> simp [Fin.val_inj]

lemma stateAt_code (j : Fin M.arrows.length) (b : Bool) :
    stateAt (code M j) b = (timeState M j b).1 := by
  cases b <;> rfl

lemma timeAt_code (j : Fin M.arrows.length) (b : Bool) : timeAt b = (timeIdx M j b).1 := by
  cases b <;> rfl

lemma regAt_code (j : Fin M.arrows.length) (b : Bool) (r : Fin M.numRegs) :
    regAt M.numRegs (code M j) b r.1 = (timeRegIdx M j b r).1 := by
  have hsrc : (srcRegIdx M j r).1 = r.1 + 2 := Nat.add_comm _ _
  cases b
  · simp [regAt, timeRegIdx, hsrc]
  · have h : ((code M j).2.2.1 < 2 ∧ (code M j).2.2.2 = r.1) ↔
        (M.arrows[j.1]).op.modReg = some r := by
      unfold code
      cases h : (M.arrows[j.1]).op <;> simp [RegOp.toRaw, RegOp.modReg, Fin.val_inj]
    simp only [regAt, true_and, h, timeRegIdx, ite_true, dstRegIdx]
    split_ifs
    · rfl
    · exact hsrc.symm

lemma mem_succs_code {j : Fin M.arrows.length} {s : ℕ × ℕ}
    (hs : s ∈ succs M.numRegs (code M j)) :
    ∃ (r : Fin M.numRegs) (a b : Fin (recArity M j)), succIndices M j r = some (a, b) ∧
      (code M j).2.2.2 = r.1 ∧ s = (a.1, b.1) := by
  have hsrc : ∀ r, (srcRegIdx M j r).1 = r.1 + 2 := fun r => Nat.add_comm _ _
  have hdst : ∀ r, (M.arrows[j.1]).op.modReg = some r →
      (dstRegIdx M j r).1 = M.numRegs + 2 := by
    intro r h
    rw [dstRegIdx, dite_eq_left h]
  unfold succs code at hs
  unfold succIndices code
  cases h : (M.arrows[j.1]).op with
  | inc r =>
    simp [h, RegOp.toRaw] at hs
    subst hs
    refine ⟨r, _, _, ite_eq_left rfl, rfl, ?_⟩
    rw [hsrc, hdst r (by rw [h]; rfl)]
  | dec r =>
    simp [h, RegOp.toRaw] at hs
    subst hs
    refine ⟨r, _, _, ite_eq_left rfl, rfl, ?_⟩
    rw [hsrc, hdst r (by rw [h]; rfl)]
  | isZero r => simp [h, RegOp.toRaw] at hs
  | noop => simp [h, RegOp.toRaw] at hs

lemma succs_of_succIndices {j : Fin M.arrows.length} {r : Fin M.numRegs}
    {a b : Fin (recArity M j)} (h : succIndices M j r = some (a, b)) :
    (a.1, b.1) ∈ succs M.numRegs (code M j) ∧ (code M j).2.2.2 = r.1 := by
  have hsrc : ∀ r, (srcRegIdx M j r).1 = r.1 + 2 := fun r => Nat.add_comm _ _
  have hdst : ∀ r, (M.arrows[j.1]).op.modReg = some r →
      (dstRegIdx M j r).1 = M.numRegs + 2 := by
    intro r h
    rw [dstRegIdx, dite_eq_left h]
  unfold succIndices at h
  unfold succs code
  cases hop : (M.arrows[j.1]).op with
  | inc r' =>
    simp [hop] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [RegOp.toRaw, hsrc, hdst r' (by rw [hop]; rfl)]
  | dec r' =>
    simp [hop] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [RegOp.toRaw, hsrc, hdst r' (by rw [hop]; rfl)]
  | isZero r' => simp [hop] at h
  | noop => simp [hop] at h

lemma zeroIndex_code {j : Fin M.arrows.length} {r : Fin M.numRegs} {a : Fin (recArity M j)}
    (h : zeroIndex M j r = some a) :
    (code M j).2.2.1 = 2 ∧ (code M j).2.2.2 = r.1 ∧ a.1 = r.1 + 2 := by
  unfold zeroIndex at h
  unfold code
  cases hop : (M.arrows[j.1]).op <;> simp [hop] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl, Nat.add_comm _ _⟩

lemma zeroIndex_of_code {j : Fin M.arrows.length} (h : (code M j).2.2.1 = 2) :
    ∃ (r : Fin M.numRegs) (a : Fin (recArity M j)), zeroIndex M j r = some a ∧
      (code M j).2.2.2 = r.1 ∧ a.1 = r.1 + 2 := by
  unfold code at h ⊢
  unfold zeroIndex
  cases hop : (M.arrows[j.1]).op with
  | inc r => simp [hop, RegOp.toRaw] at h
  | dec r => simp [hop, RegOp.toRaw] at h
  | isZero r => exact ⟨r, _, ite_eq_left rfl, rfl, Nat.add_comm _ _⟩
  | noop => simp [hop, RegOp.toRaw] at h

def ClashFree {V : Type*} (S : RecordSystem M V) : Prop :=
  ∀ (j₁ j₂ : Fin M.arrows.length) (t₁ : Fin (recArity M j₁) → V)
    (t₂ : Fin (recArity M j₂) → V), S.hasRec j₁ t₁ → S.hasRec j₂ t₂ →
    ¬ Clash M.numRegs j₁.1 j₂.1 (code M j₁) (code M j₂)
      (slot (recArity_pos M j₁) t₁) (slot (recArity_pos M j₂) t₂)

lemma clashFree_of_compatible {V : Type*} {S : RecordSystem M V} (h : CFree.Compatible M S) :
    ClashFree M S := by
  intro j₁ j₂ t₁ t₂ h₁ h₂ c
  obtain ⟨hkind, htime, hsource, hreg⟩ := h
  have lt₁ : ∀ p, p < arity M.numRegs (code M j₁) → p < recArity M j₁ := fun p hp => by
    rwa [arity_code] at hp
  have lt₂ : ∀ p, p < arity M.numRegs (code M j₂) → p < recArity M j₂ := fun p hp => by
    rwa [arity_code] at hp
  have s₁ : ∀ k : Fin (recArity M j₁), slot (recArity_pos M j₁) t₁ k.1 = t₁ k :=
    fun k => slot_of_lt _ _ k.2
  have s₂ : ∀ k : Fin (recArity M j₂), slot (recArity_pos M j₂) t₂ k.1 = t₂ k :=
    fun k => slot_of_lt _ _ k.2
  rcases c with ⟨p, hp, q, hq, he, hne⟩ | ⟨b₁, b₂, ht, hd⟩ | ⟨h0, hd⟩ | ⟨hr, s, hs, t, ht, hd⟩ |
    ⟨hk, hr, t, ht, he⟩
  · rw [s₁ ⟨p, lt₁ p hp⟩, s₂ ⟨q, lt₂ q hq⟩] at he
    exact hne ((sortAt_code_eq_iff M j₁ j₂ ⟨p, lt₁ p hp⟩ ⟨q, lt₂ q hq⟩).mpr
      (hkind j₁ j₂ t₁ t₂ _ _ h₁ h₂ he))
  · rw [timeAt_code M j₁ b₁, s₁] at ht
    rw [timeAt_code M j₂ b₂, s₂] at ht
    obtain ⟨hstate, hvals⟩ := htime j₁ j₂ t₁ t₂ b₁ b₂ h₁ h₂ ht
    rcases hd with hd | ⟨r, hr, hd⟩
    · rw [stateAt_code, stateAt_code] at hd
      exact hd (congrArg Fin.val hstate)
    · apply hd
      rw [regAt_code M j₁ b₁ ⟨r, hr⟩, s₁, regAt_code M j₂ b₂ ⟨r, hr⟩, s₂]
      exact hvals ⟨r, hr⟩
  · have z₁ := s₁ (srcTimeIdx M j₁)
    have z₂ := s₂ (srcTimeIdx M j₂)
    change slot _ t₁ 0 = t₁ (srcTimeIdx M j₁) at z₁
    change slot _ t₂ 0 = t₂ (srcTimeIdx M j₂) at z₂
    rw [z₁, z₂] at h0
    obtain ⟨hj, heq⟩ := hsource j₁ j₂ t₁ t₂ h₁ h₂ h0
    subst hj
    rcases hd with hd | ⟨p, hp, _, hd⟩
    · exact hd rfl
    · apply hd
      rw [s₁ ⟨p, lt₁ p hp⟩, s₂ ⟨p, lt₁ p hp⟩]
      exact heq _
  · obtain ⟨r, a, b, hab, hr₁, rfl⟩ := mem_succs_code M hs
    obtain ⟨r', a', b', hab', hr₂, rfl⟩ := mem_succs_code M ht
    have hrr : r = r' := Fin.ext (by omega)
    subst hrr
    have e₁ : S.RegSucc r (t₁ a) (t₁ b) := ⟨j₁, t₁, a, b, h₁, hab, rfl, rfl⟩
    have e₂ : S.RegSucc r (t₂ a') (t₂ b') := ⟨j₂, t₂, a', b', h₂, hab', rfl, rfl⟩
    apply hd
    change slot _ t₁ a.1 = slot _ t₂ a'.1 ↔ slot _ t₁ b.1 = slot _ t₂ b'.1
    rw [s₁, s₁, s₂, s₂]
    constructor
    · intro e
      rw [← e] at e₂
      exact (hreg r).1 _ _ _ e₁ e₂
    · intro e
      rw [← e] at e₂
      exact (hreg r).2.1 _ _ _ e₁ e₂
  · obtain ⟨r, a, ha, hr₁, hav⟩ := zeroIndex_of_code M hk
    obtain ⟨r', a', b', hab', hr₂, rfl⟩ := mem_succs_code M ht
    have hrr : r = r' := Fin.ext (by omega)
    subst hrr
    have e₁ : S.RegZero r (t₁ a) := ⟨j₁, t₁, a, h₁, ha, rfl⟩
    have e₂ : S.RegSucc r (t₂ a') (t₂ b') := ⟨j₂, t₂, a', b', h₂, hab', rfl, rfl⟩
    rw [hr₁, ← hav, s₁] at he
    change t₁ a = slot _ t₂ b'.1 at he
    rw [s₂] at he
    rw [← he] at e₂
    exact (hreg r).2.2 _ _ e₁ e₂

lemma compatible_of_clashFree {V : Type*} {S : RecordSystem M V} (h : ClashFree M S) :
    CFree.Compatible M S := by
  have lt₁ : ∀ (j : Fin M.arrows.length) (k : Fin (recArity M j)),
      k.1 < arity M.numRegs (code M j) := fun j k => by
    rw [arity_code]
    exact k.2
  have sl : ∀ (j : Fin M.arrows.length) (t : Fin (recArity M j) → V) (k : Fin (recArity M j)),
      slot (recArity_pos M j) t k.1 = t k := fun j t k => slot_of_lt _ _ k.2
  refine ⟨?_, ?_, ?_, fun r => ⟨?_, ?_, ?_⟩⟩
  · intro j₁ j₂ t₁ t₂ k₁ k₂ h₁ h₂ he
    by_contra hne
    refine h j₁ j₂ t₁ t₂ h₁ h₂ (Or.inl ⟨k₁.1, lt₁ j₁ k₁, k₂.1, lt₁ j₂ k₂, ?_, fun e => ?_⟩)
    · rwa [sl, sl]
    · exact hne ((sortAt_code_eq_iff M j₁ j₂ k₁ k₂).mp e)
  · intro j₁ j₂ t₁ t₂ b₁ b₂ h₁ h₂ he
    have ht : slot (recArity_pos M j₁) t₁ (timeAt b₁) =
        slot (recArity_pos M j₂) t₂ (timeAt b₂) := by
      rw [timeAt_code M j₁ b₁, sl, timeAt_code M j₂ b₂, sl]
      exact he
    refine ⟨?_, fun r => ?_⟩
    · by_contra hne
      refine h j₁ j₂ t₁ t₂ h₁ h₂ (Or.inr (Or.inl ⟨b₁, b₂, ht, Or.inl fun e => hne ?_⟩))
      rw [stateAt_code, stateAt_code] at e
      exact Fin.ext e
    · by_contra hne
      refine h j₁ j₂ t₁ t₂ h₁ h₂
        (Or.inr (Or.inl ⟨b₁, b₂, ht, Or.inr ⟨r.1, r.2, fun e => hne ?_⟩⟩))
      rwa [regAt_code, sl, regAt_code, sl] at e
  · intro j₁ j₂ t₁ t₂ h₁ h₂ he
    have h0 : slot (recArity_pos M j₁) t₁ 0 = slot (recArity_pos M j₂) t₂ 0 := by
      have z₁ := sl j₁ t₁ (srcTimeIdx M j₁)
      have z₂ := sl j₂ t₂ (srcTimeIdx M j₂)
      change slot _ t₁ 0 = t₁ (srcTimeIdx M j₁) at z₁
      change slot _ t₂ 0 = t₂ (srcTimeIdx M j₂) at z₂
      rw [z₁, z₂]
      exact he
    have hj : j₁ = j₂ := by
      by_contra hne
      exact h j₁ j₂ t₁ t₂ h₁ h₂
        (Or.inr (Or.inr (Or.inl ⟨h0, Or.inl fun e => hne (Fin.ext e)⟩)))
    subst hj
    refine ⟨rfl, fun k => ?_⟩
    by_contra hne
    refine h j₁ j₁ t₁ t₂ h₁ h₂
      (Or.inr (Or.inr (Or.inl ⟨h0, Or.inr ⟨k.1, lt₁ j₁ k, lt₁ j₁ k, fun e => hne ?_⟩⟩)))
    rwa [sl, sl] at e
  · rintro x y₁ y₂ ⟨j₁, t₁, a, b, h₁, hab, rfl, rfl⟩ ⟨j₂, t₂, a', b', h₂, hab', hx, rfl⟩
    obtain ⟨m₁, r₁⟩ := succs_of_succIndices M hab
    obtain ⟨m₂, r₂⟩ := succs_of_succIndices M hab'
    by_contra hne
    refine h j₁ j₂ t₁ t₂ h₁ h₂
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨r₁.trans r₂.symm, _, m₁, _, m₂, fun e => hne ?_⟩))))
    change slot _ t₁ a.1 = slot _ t₂ a'.1 ↔ slot _ t₁ b.1 = slot _ t₂ b'.1 at e
    rw [sl, sl, sl, sl] at e
    exact e.mp hx.symm
  · rintro x₁ x₂ y ⟨j₁, t₁, a, b, h₁, hab, rfl, rfl⟩ ⟨j₂, t₂, a', b', h₂, hab', rfl, hy⟩
    obtain ⟨m₁, r₁⟩ := succs_of_succIndices M hab
    obtain ⟨m₂, r₂⟩ := succs_of_succIndices M hab'
    by_contra hne
    refine h j₁ j₂ t₁ t₂ h₁ h₂
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨r₁.trans r₂.symm, _, m₁, _, m₂, fun e => hne ?_⟩))))
    change slot _ t₁ a.1 = slot _ t₂ a'.1 ↔ slot _ t₁ b.1 = slot _ t₂ b'.1 at e
    rw [sl, sl, sl, sl] at e
    exact e.mpr hy.symm
  · rintro x y ⟨j₁, t₁, a, h₁, ha, rfl⟩ ⟨j₂, t₂, a', b', h₂, hab', rfl, hy⟩
    obtain ⟨k₁, r₁, av⟩ := zeroIndex_code M ha
    obtain ⟨m₂, r₂⟩ := succs_of_succIndices M hab'
    refine h j₁ j₂ t₁ t₂ h₁ h₂
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨k₁, r₁.trans r₂.symm, _, m₂, ?_⟩))))
    rw [r₁, ← av, sl]
    change t₁ a = slot _ t₂ b'.1
    rw [sl]
    exact hy.symm

def index (j : Fin M.arrows.length) : Fin (arities M.toRaw).length :=
  ⟨j.1, by simp [arities, length_raw]⟩

def unindex (i : Fin (arities M.toRaw).length) : Fin M.arrows.length :=
  ⟨i.1, by
    have h := i.2
    simpa [arities, length_raw] using h⟩

lemma get_arities (i : Fin (arities M.toRaw).length) :
    (arities M.toRaw).get i = recArity M (unindex M i) := by
  rw [← width_raw, List.get_eq_getElem]
  have h : i.1 < M.toRaw.2.2.length := by
    have := i.2
    simpa [arities] using this
  simp only [arities, List.getElem_map, width, instr, unindex, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h, Option.getD_some]

def toRec {V : Type*} (Z : RelStructure (arities M.toRaw) V) : RecordSystem M V where
  hasRec j t := (fun k => t (k.cast (get_arities M (index M j)))) ∈ Z.rel (index M j)
  inj j t h := by
    intro a b e
    have := Z.distinct (index M j) _ h
      (a₁ := a.cast (get_arities M (index M j)).symm)
      (a₂ := b.cast (get_arities M (index M j)).symm) e
    have h' := congrArg Fin.val this
    exact Fin.ext h'

def ofRec {V : Type*} (S : RecordSystem M V) : RelStructure (arities M.toRaw) V where
  rel i := {z | S.hasRec (unindex M i) fun k => z (k.cast (get_arities M i).symm)}
  distinct i z h := by
    intro a b e
    have := S.inj _ _ h (a₁ := a.cast (get_arities M i)) (a₂ := b.cast (get_arities M i)) e
    have h' := congrArg Fin.val this
    exact Fin.ext h'

lemma toRec_ofRec {V : Type*} (S : RecordSystem M V) : toRec M (ofRec M S) = S := by
  cases S
  rfl

lemma mem_rel_iff {V : Type*} (Z : RelStructure (arities M.toRaw) V)
    (i : Fin (arities M.toRaw).length) (z : Fin ((arities M.toRaw).get i) → V) :
    z ∈ Z.rel i ↔ (toRec M Z).hasRec (unindex M i) fun k => z (k.cast (get_arities M i).symm) := by
  rfl

theorem embedding {V W : Type*} {S : RecordSystem M V} {Z : RelStructure (arities M.toRaw) W}
    (e : RecordEmb M S (toRec M Z)) : (ofRec M S).InjHom Z :=
  ⟨e, e.toEmbedding.injective, fun i z hz => by
    rw [mem_rel_iff]
    exact e.map_rec _ _ hz⟩

lemma recordEmb_of_injHom {V W : Type*} {Y : RelStructure (arities M.toRaw) V}
    {Z : RelStructure (arities M.toRaw) W} (h : Y.InjHom Z) :
    Nonempty (RecordEmb M (toRec M Y) (toRec M Z)) := by
  obtain ⟨f, hf, hm⟩ := h
  exact ⟨⟨⟨f, hf⟩, fun j t ht => hm _ _ ht⟩⟩

lemma compatible_of_inClass {V : Type*} {Z : RelStructure (arities M.toRaw) V}
    (hZ : CherlinShelah.InClass (obstructions M.toRaw) Z) : CFree.Compatible M (toRec M Z) := by
  classical
  apply compatible_of_clashFree
  intro j₁ j₂ t₁ t₂ h₁ h₂ c
  have n₁ : (List.ofFn t₁).Nodup := List.nodup_ofFn.mpr ((toRec M Z).inj _ _ h₁)
  have n₂ : (List.ofFn t₂).Nodup := List.nodup_ofFn.mpr ((toRec M Z).inj _ _ h₂)
  obtain ⟨extra, hextra⟩ : ∃ e, e = (List.ofFn t₂).filter fun v => decide (v ∉ List.ofFn t₁) :=
    ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = List.ofFn t₁ ++ extra := ⟨_, rfl⟩
  have nw : w.Nodup := by
    rw [hw, List.nodup_append']
    refine ⟨n₁, hextra ▸ n₂.filter _, fun a ha hb => ?_⟩
    rw [hextra, List.mem_filter, decide_eq_true_eq] at hb
    exact hb.2 ha
  have mem₂ : ∀ v ∈ List.ofFn t₂, v ∈ w := by
    intro v hv
    rw [hw, List.mem_append]
    by_cases h : v ∈ List.ofFn t₁
    · exact Or.inl h
    · exact Or.inr (by rw [hextra, List.mem_filter, decide_eq_true_eq]; exact ⟨hv, h⟩)
  obtain ⟨l, hl⟩ : ∃ l, l = (List.ofFn t₂).map fun v => w.idxOf v := ⟨_, rfl⟩
  have len : l.length = recArity M j₂ := by simp [hl]
  have lget : ∀ (k : ℕ) (hk : k < recArity M j₂), l[k]'(by omega) = w.idxOf (t₂ ⟨k, hk⟩) := by
    intro k hk
    simp [hl]
  have nl : l.Nodup := by
    rw [hl]
    refine n₂.map_on fun a ha b _ e => ?_
    exact (List.idxOf_inj (mem₂ a ha)).mp e
  have freshl : fresh (recArity M j₁) l = extra.length := by
    have hiff : ∀ v ∈ List.ofFn t₂,
        decide (recArity M j₁ ≤ w.idxOf v) = decide (v ∉ List.ofFn t₁) := by
      intro v _
      rw [decide_eq_decide, hw, List.idxOf_append]
      split_ifs with h
      · have := List.idxOf_lt_length_iff.mpr h
        rw [List.length_ofFn] at this
        exact ⟨fun h' => absurd h' (by omega), fun h' => absurd h h'⟩
      · exact ⟨fun _ => h, fun _ => by rw [List.length_ofFn]; omega⟩
    rw [fresh_eq, hl, List.filter_map, List.length_map, hextra]
    exact congrArg List.length (List.filter_congr hiff)
  have lenw : w.length = recArity M j₁ + fresh (recArity M j₁) l := by
    rw [freshl, hw, List.length_append, List.length_ofFn]
  have ltl : ∀ v ∈ l, v < w.length := by
    intro v hv
    rw [hl, List.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact List.idxOf_lt_length_iff.mpr (mem₂ u hu)
  have lew : w.length ≤ recArity M j₁ + recArity M j₂ := by
    rw [hw, List.length_append, List.length_ofFn, hextra]
    exact Nat.add_le_add_left (le_trans (List.length_filter_le _ _) (by simp)) _
  have get₁ : ∀ (k : ℕ) (hk : k < recArity M j₁), w[k]? = some (t₁ ⟨k, hk⟩) := by
    intro k hk
    rw [hw, List.getElem?_append_left (by simpa using hk),
      List.getElem?_eq_getElem (by simpa using hk), List.getElem_ofFn]
  have get₂ : ∀ (k : ℕ) (hk : k < recArity M j₂),
      w[l[k]'(by omega)]? = some (t₂ ⟨k, hk⟩) := by
    intro k hk
    have hm : t₂ ⟨k, hk⟩ ∈ w := mem₂ _ (by rw [List.mem_ofFn]; exact ⟨_, rfl⟩)
    rw [lget k hk, List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hm),
      List.getElem_idxOf]
  have r₁ : ∀ (k : ℕ), k < recArity M j₁ → listGetDNat (List.range (recArity M j₁)) k = k := by
    intro k hk
    simp [listGetDNat, hk]
  have r₂ : ∀ (k : ℕ) (hk : k < recArity M j₂), listGetDNat l k = l[k]'(by omega) := by
    intro k hk
    simp [listGetDNat, len, hk]
  have hc : Clash M.numRegs j₁.1 j₂.1 (code M j₁) (code M j₂)
      (listGetDNat (List.range (recArity M j₁))) (listGetDNat l) := by
    refine Clash.congr (wellFormed_code M j₁) (wellFormed_code M j₂) (fun p hp q hq => ?_) c
    rw [arity_code] at hp hq
    rw [slot_of_lt _ _ hp, slot_of_lt _ _ hq, r₁ p hp, r₂ q hq]
    have hlq : l[q]'(by omega) < w.length := ltl _ (List.getElem_mem _)
    have hpw : p < w.length := by omega
    have e₁ := get₁ p hp
    have e₂ := get₂ q hq
    rw [List.getElem?_eq_getElem hpw, Option.some.injEq] at e₁
    rw [List.getElem?_eq_getElem hlq, Option.some.injEq] at e₂
    rw [← e₁, ← e₂]
    exact nw.getElem_inj_iff
  have hA : pairStructure M.toRaw j₁.1 j₂.1 l ∈ obstructions M.toRaw := by
    refine mem_obstructions.mpr ⟨j₁.1, by rw [length_raw]; exact j₁.2, j₂.1,
      by rw [length_raw]; exact j₂.2, l, by rw [width_raw]; exact len, fun v hv => ?_, ?_, rfl⟩
    · rw [width_raw, width_raw]
      exact lt_of_lt_of_le (ltl v hv) lew
    · rw [obstructed, Bool.and_eq_true, isFact_iff, clashB_iff, width_raw, instr_raw, instr_raw]
      have hj₂ : j₂.1 < (arities M.toRaw).length := (index M j₂).2
      refine ⟨⟨hj₂, ?_, nl, fun v hv => lenw ▸ ltl v hv⟩, hc⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₂, Option.getD_some]
      change l.length = (arities M.toRaw).get (index M j₂)
      rw [get_arities]
      exact len
  apply hZ _ hA
  have hsize : (pairStructure M.toRaw j₁.1 j₂.1 l).1 = w.length := by
    change width M.toRaw j₁.1 + fresh (width M.toRaw j₁.1) l = w.length
    rw [width_raw, lenw]
  refine ⟨fun u => w[u.1]'(hsize ▸ u.2), fun a b e => Fin.ext (nw.getElem_inj_iff.mp e), ?_⟩
  intro i z hz
  obtain ⟨_, hz⟩ := hz
  change (i.1, List.ofFn fun k => (z k).1) ∈
    [(j₁.1, List.range (width M.toRaw j₁.1)), (j₂.1, l)] at hz
  rw [width_raw, List.mem_cons, List.mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at hz
  have case : ∀ (j : Fin M.arrows.length) (t : Fin (recArity M j) → V), (toRec M Z).hasRec j t →
      i.1 = j.1 → (∀ (k : Fin ((arities M.toRaw).get i)) (hk : k.1 < recArity M j),
        w[(z k).1]? = some (t ⟨k.1, hk⟩)) →
      (fun u => w[u.1]'(hsize ▸ u.2)) ∘ z ∈ Z.rel i := by
    intro j t ht hij hget
    have hu : unindex M i = j := Fin.ext hij
    subst hu
    rw [mem_rel_iff]
    have heq : (fun k : Fin (recArity M (unindex M i)) =>
        ((fun u => w[u.1]'(hsize ▸ u.2)) ∘ z) (k.cast (get_arities M i).symm)) = t := by
      funext k
      have := hget (k.cast (get_arities M i).symm) k.2
      have hlt : (z (k.cast (get_arities M i).symm)).1 < w.length := hsize ▸ (z _).2
      rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at this
      exact this
    rw [heq]
    exact ht
  rcases hz with ⟨hi, hz⟩ | ⟨hi, hz⟩
  · refine case j₁ t₁ h₁ hi fun k hk => ?_
    have := congrArg (fun m : List ℕ => m[k.1]?) hz
    simp only [List.getElem?_ofFn, k.2, dite_true, List.getElem?_range hk, Option.some.injEq]
      at this
    rw [this]
    exact get₁ k.1 hk
  · refine case j₂ t₂ h₂ hi fun k hk => ?_
    have := congrArg (fun m : List ℕ => m[k.1]?) hz
    simp only [List.getElem?_ofFn, k.2, dite_true] at this
    rw [List.getElem?_eq_getElem (show k.1 < l.length by omega), Option.some.injEq] at this
    rw [this]
    exact get₂ k.1 hk

lemma inClass_of_compatible {V : Type*} {Z : RelStructure (arities M.toRaw) V}
    (hZ : CFree.Compatible M (toRec M Z)) : CherlinShelah.InClass (obstructions M.toRaw) Z := by
  rintro A hA ⟨f, hf, hm⟩
  obtain ⟨j₁, hj₁, j₂, hj₂, l, len, _, hob, rfl⟩ := mem_obstructions.mp hA
  rw [length_raw] at hj₁ hj₂
  obtain ⟨i₁, rfl⟩ : ∃ i : Fin M.arrows.length, i.1 = j₁ := ⟨⟨j₁, hj₁⟩, rfl⟩
  obtain ⟨i₂, rfl⟩ : ∃ i : Fin M.arrows.length, i.1 = j₂ := ⟨⟨j₂, hj₂⟩, rfl⟩
  rw [obstructed, Bool.and_eq_true, isFact_iff, clashB_iff, width_raw, instr_raw, instr_raw] at hob
  obtain ⟨⟨_, _, nl, ltl⟩, hc⟩ := hob
  rw [width_raw] at len
  have hsize : (pairStructure M.toRaw i₁.1 i₂.1 l).1 =
      recArity M i₁ + fresh (recArity M i₁) l := by
    change width M.toRaw i₁.1 + fresh (width M.toRaw i₁.1) l = _
    rw [width_raw]
  have key : ∀ (j : Fin M.arrows.length) (m : List ℕ) (hm' : m.length = recArity M j),
      m.Nodup → (∀ v ∈ m, v < recArity M i₁ + fresh (recArity M i₁) l) →
      (j.1, m) ∈ (pairStructure M.toRaw i₁.1 i₂.1 l).2 →
      ∃ t : Fin (recArity M j) → V, (toRec M Z).hasRec j t ∧
        ∀ (k : ℕ) (hk : k < recArity M j),
          ∃ h : m[k]'(by omega) < (pairStructure M.toRaw i₁.1 i₂.1 l).1,
            t ⟨k, hk⟩ = f ⟨m[k]'(by omega), h⟩ := by
    intro j m hm' nm ltm hmem
    have hlt : ∀ (k : ℕ) (hk : k < recArity M j),
        m[k]'(by omega) < (pairStructure M.toRaw i₁.1 i₂.1 l).1 := fun k hk =>
      hsize ▸ ltm _ (List.getElem_mem _)
    have harity : (arities M.toRaw).get (index M j) = recArity M j := get_arities M (index M j)
    let z : Fin ((arities M.toRaw).get (index M j)) →
        Fin (pairStructure M.toRaw i₁.1 i₂.1 l).1 := fun k =>
      ⟨m[k.1]'(by omega), hlt k.1 (by omega)⟩
    have hz : z ∈ ((pairStructure M.toRaw i₁.1 i₂.1 l).toRel (arities M.toRaw)).rel
        (index M j) := by
      refine ⟨fun a b e => Fin.ext (nm.getElem_inj_iff.mp (congrArg Fin.val e)), ?_⟩
      have hof : (List.ofFn fun k => (z k).1) = m := by
        refine List.ext_getElem (by rw [List.length_ofFn]; omega) fun k h₁ h₂ => ?_
        rw [List.getElem_ofFn]
      change (j.1, List.ofFn fun k => (z k).1) ∈ (pairStructure M.toRaw i₁.1 i₂.1 l).2
      rw [hof]
      exact hmem
    refine ⟨fun k => f (z (k.cast harity.symm)), hm _ _ hz, fun k hk => ⟨hlt k hk, rfl⟩⟩
  have pairs : (pairStructure M.toRaw i₁.1 i₂.1 l).2 =
      [(i₁.1, List.range (recArity M i₁)), (i₂.1, l)] := by
    change [(i₁.1, List.range (width M.toRaw i₁.1)), (i₂.1, l)] = _
    rw [width_raw]
  obtain ⟨t₁, h₁, e₁⟩ := key i₁ (List.range (recArity M i₁)) List.length_range List.nodup_range
    (fun v hv => by
      rw [List.mem_range] at hv
      omega) (by rw [pairs]; exact List.mem_cons_self)
  obtain ⟨t₂, h₂, e₂⟩ := key i₂ l len nl ltl
    (by rw [pairs]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _))
  refine clashFree_of_compatible M hZ i₁ i₂ t₁ t₂ h₁ h₂
    (Clash.congr (wellFormed_code M i₁) (wellFormed_code M i₂) (fun p hp q hq => ?_) hc)
  rw [arity_code] at hp hq
  rw [slot_of_lt _ _ hp, slot_of_lt _ _ hq]
  obtain ⟨b₁, q₁⟩ := e₁ p hp
  obtain ⟨b₂, q₂⟩ := e₂ q hq
  have r₁ : listGetDNat (List.range (recArity M i₁)) p = p := by simp [listGetDNat, hp]
  have r₂ : listGetDNat l q = l[q]'(by omega) := by simp [listGetDNat, len, hq]
  rw [q₁, q₂, r₁, r₂]
  simp only [List.getElem_range]
  constructor
  · intro e
    exact congrArg f (Fin.ext e)
  · intro e
    exact congrArg Fin.val (hf e)

lemma obstructions_connected :
    ∀ A ∈ obstructions M.toRaw, (A.toRel (arities M.toRaw)).joinGraph.Connected ∧
      (A.toRel (arities M.toRaw)).HasFact := by
  intro A hA
  obtain ⟨j₁, hj₁, j₂, hj₂, l, len, _, hob, rfl⟩ := mem_obstructions.mp hA
  rw [length_raw] at hj₁ hj₂
  obtain ⟨i₁, rfl⟩ : ∃ i : Fin M.arrows.length, i.1 = j₁ := ⟨⟨j₁, hj₁⟩, rfl⟩
  obtain ⟨i₂, rfl⟩ : ∃ i : Fin M.arrows.length, i.1 = j₂ := ⟨⟨j₂, hj₂⟩, rfl⟩
  rw [obstructed, Bool.and_eq_true, isFact_iff, clashB_iff, width_raw, instr_raw, instr_raw] at hob
  obtain ⟨⟨_, _, nl, ltl⟩, hc⟩ := hob
  rw [width_raw] at len
  have hsize : (pairStructure M.toRaw i₁.1 i₂.1 l).1 =
      recArity M i₁ + fresh (recArity M i₁) l := by
    change width M.toRaw i₁.1 + fresh (width M.toRaw i₁.1) l = _
    rw [width_raw]
  have pairs : (pairStructure M.toRaw i₁.1 i₂.1 l).2 =
      [(i₁.1, List.range (recArity M i₁)), (i₂.1, l)] := by
    change [(i₁.1, List.range (width M.toRaw i₁.1)), (i₂.1, l)] = _
    rw [width_raw]
  have pos₁ := recArity_pos M i₁
  have pos₂ := recArity_pos M i₂
  have block : ∀ (j : Fin M.arrows.length) (m : List ℕ) (hm' : m.length = recArity M j),
      m.Nodup → (∀ v ∈ m, v < recArity M i₁ + fresh (recArity M i₁) l) →
      (j.1, m) ∈ (pairStructure M.toRaw i₁.1 i₂.1 l).2 →
      ∃ z ∈ ((pairStructure M.toRaw i₁.1 i₂.1 l).toRel (arities M.toRaw)).rel (index M j),
        ∀ x : Fin (pairStructure M.toRaw i₁.1 i₂.1 l).1, x.1 ∈ m → x ∈ Set.range z := by
    intro j m hm' nm ltm hmem
    have harity : (arities M.toRaw).get (index M j) = recArity M j := get_arities M (index M j)
    let z : Fin ((arities M.toRaw).get (index M j)) →
        Fin (pairStructure M.toRaw i₁.1 i₂.1 l).1 := fun k =>
      ⟨m[k.1]'(by omega), hsize ▸ ltm _ (List.getElem_mem _)⟩
    refine ⟨z, ⟨fun a b e => Fin.ext (nm.getElem_inj_iff.mp (congrArg Fin.val e)), ?_⟩,
      fun x hx => ?_⟩
    · have hof : (List.ofFn fun k => (z k).1) = m := by
        refine List.ext_getElem (by rw [List.length_ofFn]; omega) fun k h₁ h₂ => ?_
        rw [List.getElem_ofFn]
      change (j.1, List.ofFn fun k => (z k).1) ∈ (pairStructure M.toRaw i₁.1 i₂.1 l).2
      rw [hof]
      exact hmem
    · obtain ⟨k, hk, e⟩ := List.getElem_of_mem hx
      exact ⟨⟨k, by omega⟩, Fin.ext e⟩
  obtain ⟨z₁, hz₁, c₁⟩ := block i₁ (List.range (recArity M i₁)) List.length_range List.nodup_range
    (fun v hv => by
      rw [List.mem_range] at hv
      omega) (by rw [pairs]; exact List.mem_cons_self)
  obtain ⟨z₂, hz₂, c₂⟩ := block i₂ l len nl ltl
    (by rw [pairs]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have shared : ∃ v, v < recArity M i₁ ∧ v ∈ l := by
    have get : ∀ p < recArity M i₁, ∀ q < recArity M i₂,
        listGetDNat (List.range (recArity M i₁)) p = listGetDNat l q →
        ∃ v, v < recArity M i₁ ∧ v ∈ l := by
      intro p hp q hq e
      have r₁ : listGetDNat (List.range (recArity M i₁)) p = p := by simp [listGetDNat, hp]
      have r₂ : listGetDNat l q = l[q]'(by omega) := by simp [listGetDNat, len, hq]
      rw [r₁, r₂] at e
      exact ⟨p, hp, e ▸ List.getElem_mem _⟩
    have a₁ : arity M.numRegs (code M i₁) = recArity M i₁ := arity_code M i₁
    have a₂ : arity M.numRegs (code M i₂) = recArity M i₂ := arity_code M i₂
    have w₁ := wellFormed_code M i₁
    have w₂ := wellFormed_code M i₂
    rcases hc with ⟨p, hp, q, hq, he, _⟩ | ⟨b₁, b₂, ht, _⟩ | ⟨h0, _⟩ | ⟨_, s, hs, t, ht, hd⟩ |
      ⟨hk, _, t, ht, he⟩
    · exact get p (a₁ ▸ hp) q (a₂ ▸ hq) he
    · exact get _ (a₁ ▸ timeAt_lt _ _ _) _ (a₂ ▸ timeAt_lt _ _ _) ht
    · exact get 0 pos₁ 0 pos₂ h0
    · by_contra hne
      refine hd ⟨fun e => ?_, fun e => ?_⟩
      · exact absurd (get _ (a₁ ▸ (succs_lt w₁ hs).1) _ (a₂ ▸ (succs_lt w₂ ht).1) e) hne
      · exact absurd (get _ (a₁ ▸ (succs_lt w₁ hs).2) _ (a₂ ▸ (succs_lt w₂ ht).2) e) hne
    · have hlt : (code M i₁).2.2.2 + 2 < recArity M i₁ := by
        have := w₁ (by omega)
        rw [← a₁]
        unfold arity
        split <;> omega
      exact get _ hlt _ (a₂ ▸ (succs_lt w₂ ht).2) he
  obtain ⟨v, hv₁, hv₂⟩ := shared
  have hv : v < (pairStructure M.toRaw i₁.1 i₂.1 l).1 := by omega
  refine ⟨?_, index M i₁, z₁, hz₁⟩
  have adj : ∀ (i : Fin (arities M.toRaw).length)
      (z : Fin ((arities M.toRaw).get i) → Fin (pairStructure M.toRaw i₁.1 i₂.1 l).1),
      z ∈ ((pairStructure M.toRaw i₁.1 i₂.1 l).toRel (arities M.toRaw)).rel i →
      ∀ x y, x ∈ Set.range z → y ∈ Set.range z →
      ((pairStructure M.toRaw i₁.1 i₂.1 l).toRel (arities M.toRaw)).joinGraph.Reachable x y := by
    intro i z hz x y hx hy
    by_cases h : x = y
    · exact h ▸ SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ⟨h, Or.inl ⟨i, z, hz, hx, hy⟩⟩
  have reach : ∀ x, ((pairStructure M.toRaw i₁.1 i₂.1 l).toRel
      (arities M.toRaw)).joinGraph.Reachable ⟨v, hv⟩ x := by
    intro x
    by_cases hx : x.1 < recArity M i₁
    · exact adj _ z₁ hz₁ _ _ (c₁ _ (List.mem_range.mpr hv₁)) (c₁ _ (List.mem_range.mpr hx))
    · have hxl : x.1 ∈ l := mem_of_fresh nl ltl (by omega) (hsize ▸ x.2)
      exact adj _ z₂ hz₂ _ _ (c₂ _ hv₂) (c₂ _ hxl)
  exact (SimpleGraph.connected_iff _).mpr ⟨fun x y => (reach x).symm.trans (reach y), ⟨⟨v, hv⟩⟩⟩

def words : Set (ℕ → Fin M.arrows.length) := Set.range fun r : InfRun M => r.arr

lemma countable_infRun_iff : Countable (InfRun M) ↔ (words M).Countable := by
  refine ⟨fun _ => Set.countable_range _, fun h => ?_⟩
  have := h.to_subtype
  refine Function.Injective.countable
    (f := fun r : InfRun M => (r.cfg 0, (⟨r.arr, r, rfl⟩ : words M))) fun r s e => ?_
  obtain ⟨h0, ha⟩ := Prod.mk.inj e
  have ha' : r.arr = s.arr := congrArg Subtype.val ha
  have hc : ∀ t, r.cfg t = s.cfg t := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih =>
      have v₁ := r.valid t
      have v₂ := s.valid t
      rw [← ha', ← ih] at v₂
      exact Arrow.validStep_unique v₁ v₂
  cases r
  cases s
  congr 1
  funext t
  exact hc t

lemma arr_eq_of_start {U : Type*} {S : RecordSystem M U} (hS : CFree.Compatible M S)
    {r s : InfRun M} (e : RecordEmb M (infRunRecordSystem M r) S)
    (f : RecordEmb M (infRunRecordSystem M s) S) (h0 : e (Sum.inl 0) = f (Sum.inl 0)) :
    r.arr = s.arr := by
  have hr : ∀ t, S.hasRec (r.arr t) (e ∘ runTup M r t) := fun t =>
    e.map_rec _ _ ⟨t, rfl, rfl⟩
  have hs : ∀ t, S.hasRec (s.arr t) (f ∘ runTup M s t) := fun t =>
    f.map_rec _ _ ⟨t, rfl, rfl⟩
  have source : ∀ t, e (Sum.inl t) = f (Sum.inl t) →
      (e ∘ runTup M r t) (srcTimeIdx M (r.arr t)) =
        (f ∘ runTup M s t) (srcTimeIdx M (s.arr t)) := by
    intro t h
    simpa only [Function.comp_apply, runTup_srcTime] using h
  have htime : ∀ t, e (Sum.inl t) = f (Sum.inl t) := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih =>
      obtain ⟨hj, htup⟩ := hS.2.2.1 _ _ _ _ (hr t) (hs t) (source t ih)
      have h := htup (dstTimeIdx M (r.arr t))
      have hcast : (dstTimeIdx M (r.arr t)).cast (congrArg (recArity M) hj) =
          dstTimeIdx M (s.arr t) := Fin.ext rfl
      rw [hcast] at h
      simpa only [Function.comp_apply, runTup_dstTime] using h
  funext t
  exact (hS.2.2.1 _ _ _ _ (hr t) (hs t) (source t (htime t))).1

lemma hasUniversalStructure_iff :
    CherlinShelah.HasUniversalStructure (arities M.toRaw) (obstructions M.toRaw) ↔
      (words M).Countable := by
  constructor
  · rintro ⟨U, Z, hU, hZ, huniv⟩
    have hS := compatible_of_inClass M hZ
    have choose : ∀ w : words M, ∃ r : InfRun M, r.arr = w.1 := fun w => w.2
    choose run hrun using choose
    have emb : ∀ w : words M,
        Nonempty (RecordEmb M (infRunRecordSystem M (run w)) (toRec M Z)) := by
      intro w
      have hin : CherlinShelah.InClass (obstructions M.toRaw)
          (ofRec M (infRunRecordSystem M (run w))) :=
        inClass_of_compatible M (by
          rw [toRec_ofRec]
          exact compatible_infRunRecordSystem M (run w))
      have := recordEmb_of_injHom M (huniv _ _ hin)
      rwa [toRec_ofRec] at this
    have e := fun w => Classical.choice (emb w)
    have : Countable (words M) := by
      refine Function.Injective.countable (f := fun w => e w (Sum.inl 0)) fun a b h => ?_
      apply Subtype.ext
      rw [← hrun a, ← hrun b]
      exact arr_eq_of_start M hS (e a) (e b) h
    exact Set.countable_coe_iff.mp this
  · intro h
    obtain ⟨U, hU, S, hS, huniv⟩ :=
      exists_universal_recordSystem M ((countable_infRun_iff M).mpr h)
    refine ⟨U, ofRec M S, hU, inClass_of_compatible M (by rwa [toRec_ofRec]), fun V _ Y hY => ?_⟩
    obtain ⟨e⟩ := huniv V (toRec M Y) (compatible_of_inClass M hY)
    have e' : RecordEmb M (toRec M Y) (toRec M (ofRec M S)) := (toRec_ofRec M S).symm ▸ e
    obtain ⟨f, hf, hm⟩ := embedding M e'
    exact ⟨f, hf, fun j z hz => hm j z hz⟩

end Machine

end CherlinShelah.Words

namespace CherlinShelah

open CFree CherlinShelah.Words

theorem words :
    ∃ Bof : ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ) → List FinGraph, Computable Bof ∧
      ∀ M : CounterMachine, M.arrows ≠ [] →
        (∀ B ∈ Bof M.toRaw, B.Connected ∧ B.HasEdge) ∧
        [(Set.range fun r : InfRun M => r.arr).Countable,
          CherlinShelah.HasStrongUniversal (Bof M.toRaw),
          CherlinShelah.HasWeakUniversal (Bof M.toRaw)].TFAE := by
  obtain ⟨Bof, hB, h⟩ := CherlinShelah.transfer
  refine ⟨fun x => Bof (arities x, Words.obstructions x),
    hB.comp (primrec_arities.pair primrec_obstructions).to_comp, fun M hM => ?_⟩
  have hL : arities M.toRaw ≠ [] := by
    simpa [arities, CounterMachine.toRaw] using hM
  have hr : ∀ r ∈ arities M.toRaw, 2 ≤ r := by
    intro r hr
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
    exact two_le_arity _ _
  obtain ⟨hc, ht⟩ := h _ _ hL hr (obstructions_connected M)
  refine ⟨hc, ?_⟩
  have h1 := hasUniversalStructure_iff M
  unfold Words.words at h1
  tfae_have 1 ↔ 2 := h1.symm.trans (ht.out 1 2)
  tfae_have 1 ↔ 3 := h1.symm.trans (ht.out 1 3)
  tfae_finish

end CherlinShelah
