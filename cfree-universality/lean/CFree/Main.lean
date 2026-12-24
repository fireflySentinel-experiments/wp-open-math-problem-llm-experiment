module

public import CFree.Upper
public import CFree.Reduction
public import CFree.Theorem2.KleenePi11

@[expose] public section

namespace CherlinShelah

open Nat.Partrec

def ArithTerm.toLib {k : ℕ} : ArithTerm k → CFree.ArithTerm k
  | .var i => .var i
  | .zero => .zero
  | .one => .one
  | .add t₁ t₂ => .add t₁.toLib t₂.toLib
  | .mul t₁ t₂ => .mul t₁.toLib t₂.toLib
  | .oracle t => .oracle t.toLib

def ArithTerm.ofLib {k : ℕ} : CFree.ArithTerm k → ArithTerm k
  | .var i => .var i
  | .zero => .zero
  | .one => .one
  | .add t₁ t₂ => .add (ArithTerm.ofLib t₁) (ArithTerm.ofLib t₂)
  | .mul t₁ t₂ => .mul (ArithTerm.ofLib t₁) (ArithTerm.ofLib t₂)
  | .oracle t => .oracle (ArithTerm.ofLib t)

lemma ArithTerm.eval_toLib (f : ℕ → ℕ) {k : ℕ} (env : Fin k → ℕ) (t : ArithTerm k) :
    t.toLib.eval f env = t.eval f env := by
  induction t <;> simp [ArithTerm.toLib, ArithTerm.eval, CFree.ArithTerm.eval, *]

lemma ArithTerm.eval_ofLib (f : ℕ → ℕ) {k : ℕ} (env : Fin k → ℕ) (t : CFree.ArithTerm k) :
    (ArithTerm.ofLib t).eval f env = t.eval f env := by
  induction t <;> simp [ArithTerm.ofLib, ArithTerm.eval, CFree.ArithTerm.eval, *]

def ArithFormula.toLib : ∀ {k : ℕ}, ArithFormula k → CFree.ArithFormula k
  | _, .eq t₁ t₂ => .eq t₁.toLib t₂.toLib
  | _, .lt t₁ t₂ => .lt t₁.toLib t₂.toLib
  | _, .not φ => .not φ.toLib
  | _, .and φ ψ => .and φ.toLib ψ.toLib
  | _, .or φ ψ => .or φ.toLib ψ.toLib
  | _, .all φ => .all φ.toLib
  | _, .ex φ => .ex φ.toLib

def ArithFormula.ofLib : ∀ {k : ℕ}, CFree.ArithFormula k → ArithFormula k
  | _, .eq t₁ t₂ => .eq (ArithTerm.ofLib t₁) (ArithTerm.ofLib t₂)
  | _, .lt t₁ t₂ => .lt (ArithTerm.ofLib t₁) (ArithTerm.ofLib t₂)
  | _, .not φ => .not (ArithFormula.ofLib φ)
  | _, .and φ ψ => .and (ArithFormula.ofLib φ) (ArithFormula.ofLib ψ)
  | _, .or φ ψ => .or (ArithFormula.ofLib φ) (ArithFormula.ofLib ψ)
  | _, .all φ => .all (ArithFormula.ofLib φ)
  | _, .ex φ => .ex (ArithFormula.ofLib φ)

lemma ArithFormula.eval_toLib (f : ℕ → ℕ) {k : ℕ} (env : Fin k → ℕ) (φ : ArithFormula k) :
    φ.toLib.eval f env ↔ φ.eval f env := by
  induction φ <;>
    simp [ArithFormula.toLib, ArithFormula.eval, CFree.ArithFormula.eval, ArithTerm.eval_toLib, *]

lemma ArithFormula.eval_ofLib (f : ℕ → ℕ) {k : ℕ} (env : Fin k → ℕ) (φ : CFree.ArithFormula k) :
    (ArithFormula.ofLib φ).eval f env ↔ φ.eval f env := by
  induction φ <;>
    simp [ArithFormula.ofLib, ArithFormula.eval, CFree.ArithFormula.eval, ArithTerm.eval_ofLib, *]

lemma isPi11_toLib {A : ℕ → Prop} (h : IsPi11 A) : CFree.IsPi11 A := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.toLib, fun e =>
    (hφ e).trans (forall_congr' fun f => (ArithFormula.eval_toLib f _ φ).symm)⟩

lemma isPi11_ofLib {A : ℕ → Prop} (h : CFree.IsPi11 A) : IsPi11 A := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨ArithFormula.ofLib φ, fun e =>
    (hφ e).trans (forall_congr' fun f => (ArithFormula.eval_ofLib f _ φ).symm)⟩

lemma hasBranch_iff_hasInfiniteBranch (p : List ℕ → Prop) :
    CFree.HasBranch p ↔ HasInfiniteBranch {s | p s} := by
  refine exists_congr fun x => forall_congr' fun n => ?_
  have hl : (List.range n).map x = List.ofFn fun i : Fin n => x i.1 :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  rw [Set.mem_ofPred_eq, hl]

lemma isPi11_hasStrongUniversal (b : List FinGraph → Bool) (hb : Primrec b) :
    IsPi11 fun e => b (Denumerable.ofNat (List FinGraph) e) = true ∧
      CherlinShelah.HasStrongUniversal (Denumerable.ofNat (List FinGraph) e) := by
  let T : ℕ → List ℕ → Bool := fun e s =>
    !b (Denumerable.ofNat (List FinGraph) e) || obsTree (Denumerable.ofNat (List FinGraph) e) s
  have hC : Primrec fun p : ℕ × List ℕ => Denumerable.ofNat (List FinGraph) p.1 :=
    (Primrec.ofNat (List FinGraph)).comp Primrec.fst
  have hT : Primrec fun p : ℕ × List ℕ => T p.1 p.2 :=
    Primrec.or.comp (Primrec.not.comp (hb.comp hC)) (primrec_obsTree.comp hC Primrec.snd)
  refine isPi11_ofLib (CFree.isPi11_iff_computableTree.mpr ⟨T, hT.to_comp, fun e => ?_, fun e => ?_⟩)
  · intro s t hts hs
    simp only [T, Bool.or_eq_true] at hs ⊢
    exact hs.imp_right fun h => isTree_obsTree _ s t hts h
  · rw [CFree.IsWellFoundedTree, hasBranch_iff_hasInfiniteBranch]
    cases h : b (Denumerable.ofNat (List FinGraph) e) with
    | false =>
      refine iff_of_false (fun h' => Bool.false_ne_true h'.1) (not_not_intro ?_)
      exact ⟨fun _ => 0, fun n => by simp [T, h]⟩
    | true =>
      have hT' : {s | T e s = true} =
          {s | obsTree (Denumerable.ofNat (List FinGraph) e) s = true} := by
        ext s
        simp [T, h]
      rw [hT', ← strongUniversal_iff_obsTree]
      exact and_iff_right rfl

lemma hasWeakUniversal_of_hasStrongUniversal {C : List FinGraph}
    (h : CherlinShelah.HasStrongUniversal C) : CherlinShelah.HasWeakUniversal C := by
  obtain ⟨U, H, hU, hC, huniv⟩ := h
  refine ⟨U, H, hU, hC, fun V _ G hG => ?_⟩
  obtain ⟨f⟩ := huniv V G hG
  exact ⟨f.toCopy⟩

lemma pi11_reduces_to_universality (P : ℕ → Prop) (hP : IsPi11 P) :
    ∃ f : ℕ → List FinGraph, Computable f ∧ (∀ e, ConnectedFamily (f e)) ∧
      (∀ e, P e ↔ CherlinShelah.HasStrongUniversal (f e)) ∧
      ∀ e, P e ↔ CherlinShelah.HasWeakUniversal (f e) := by
  obtain ⟨T, hT, hTree, hiff⟩ := CFree.isPi11_to_primrecTree (isPi11_toLib hP)
  obtain ⟨Cof, hCof, h⟩ := reduction
  let g : ℕ → ℕ := fun n => bif T n.unpair.1 (Denumerable.ofNat (List ℕ) n.unpair.2) then 1 else 0
  have hg : Primrec g :=
    Primrec.cond
      (hT.comp (Primrec.pair (Primrec.fst.comp Primrec.unpair)
        ((Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair))))
      (Primrec.const 1) (Primrec.const 0)
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hg.to_comp.partrec)
  have hcode : Computable fun e => Code.curry c e :=
    (Code.primrec₂_curry.comp (Primrec.const c) Primrec.id).to_comp
  have hdec : ∀ e, Decides (Code.curry c e) {s | T e s = true} := by
    intro e s
    have hv : (Code.curry c e).eval (Encodable.encode s) =
        Part.some (bif T e s then 1 else 0) := by
      rw [Code.eval_curry, hc]
      change Part.some (g (Nat.pair e (Encodable.encode s))) = _
      have hs : Denumerable.ofNat (List ℕ) (Encodable.encode s) = s := Denumerable.ofNat_encode s
      simp only [g, Nat.unpair_pair, hs]
    cases hs : T e s
    · exact Or.inr ⟨by simp [hs], by rw [hv, hs]; rfl⟩
    · exact Or.inl ⟨hs, by rw [hv, hs]; rfl⟩
  have hred : ∀ e, ConnectedFamily (Cof (Code.curry c e)) ∧
      (P e → CherlinShelah.HasStrongUniversal (Cof (Code.curry c e))) ∧
      (CherlinShelah.HasWeakUniversal (Cof (Code.curry c e)) → P e) := by
    intro e
    obtain ⟨hcon, hwf, hib⟩ := h {s | T e s = true} (Code.curry c e)
      (fun s t hts hs => hTree e s t hts hs) (hdec e)
    have hP : P e ↔ ¬ HasInfiniteBranch {s | T e s = true} :=
      (hiff e).trans (not_congr (hasBranch_iff_hasInfiniteBranch _))
    exact ⟨fun F hF => (hcon F hF).1, fun hp => hwf (hP.mp hp),
      fun hw => hP.mpr fun hb => hib hb hw⟩
  exact ⟨fun e => Cof (Code.curry c e), hCof.comp hcode, fun e => (hred e).1,
    fun e => ⟨(hred e).2.1, fun hs => (hred e).2.2 (hasWeakUniversal_of_hasStrongUniversal hs)⟩,
    fun e => ⟨fun hp => hasWeakUniversal_of_hasStrongUniversal ((hred e).2.1 hp), (hred e).2.2⟩⟩

lemma isPi11_halting : IsPi11 fun e => ((Denumerable.ofNat Code e).eval 0).Dom := by
  let T : ℕ → List ℕ → Bool := fun e s =>
    (Code.evaln s.length (Denumerable.ofNat Code e) 0).isNone
  have hT : Primrec fun p : ℕ × List ℕ => T p.1 p.2 := by
    have he : Primrec fun p : ℕ × List ℕ =>
        Code.evaln p.2.length (Denumerable.ofNat Code p.1) 0 :=
      Code.primrec_evaln.comp (Primrec.pair
        (Primrec.pair (Primrec.list_length.comp Primrec.snd)
          ((Primrec.ofNat Code).comp Primrec.fst))
        (Primrec.const 0))
    exact (Primrec.not.comp (Primrec.option_isSome.comp he)).of_eq fun p => by
      simp [T, ← Option.not_isSome]
  refine isPi11_ofLib (CFree.isPi11_iff_computableTree.mpr ⟨T, hT.to_comp, fun e => ?_, fun e => ?_⟩)
  · intro s t hts hs
    simp only [T, Option.isNone_iff_eq_none] at hs ⊢
    refine Option.eq_none_iff_forall_not_mem.mpr fun v hv => ?_
    have := Code.evaln_mono hts.length_le hv
    rw [hs] at this
    exact Option.not_mem_none v this
  · constructor
    · rintro hd ⟨x, hx⟩
      obtain ⟨k, hk⟩ := Code.evaln_complete.mp (Part.get_mem hd)
      have := hx k
      simp only [T, List.length_ofFn, Option.isNone_iff_eq_none] at this
      rw [this] at hk
      exact Option.not_mem_none _ hk
    · intro hwf
      by_contra hd
      refine hwf ⟨fun _ => 0, fun n => ?_⟩
      simp only [T, List.length_ofFn, Option.isNone_iff_eq_none]
      refine Option.eq_none_iff_forall_not_mem.mpr fun v hv => ?_
      exact hd (Part.dom_iff_mem.mpr ⟨v, Code.evaln_sound hv⟩)

lemma not_computablePred_of_halting_reduces {S : List FinGraph → Prop} {f : ℕ → List FinGraph}
    (hf : Computable f) (h : ∀ e, ((Denumerable.ofNat Code e).eval 0).Dom ↔ S (f e)) :
    ¬ ComputablePred S := by
  intro hS
  have hred : ManyOneReducible (fun c : Code => (c.eval 0).Dom) S := by
    refine ⟨fun c => f (Encodable.encode c), hf.comp Computable.encode, fun c => ?_⟩
    have := h (Encodable.encode c)
    rwa [Denumerable.ofNat_encode] at this
  exact ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible hred hS)

theorem mainResult :
    IsPi11Complete (fun _ => True) CherlinShelah.HasStrongUniversal ∧
    IsPi11Complete ConnectedFamily CherlinShelah.HasStrongUniversal ∧
    IsPi11Hard ConnectedFamily CherlinShelah.HasWeakUniversal ∧
    ¬ ComputablePred CherlinShelah.HasStrongUniversal ∧
    ¬ ComputablePred CherlinShelah.HasWeakUniversal := by
  have hstrong : IsPi11Hard ConnectedFamily CherlinShelah.HasStrongUniversal := by
    intro P hP
    obtain ⟨f, hf, hcon, hs, _⟩ := pi11_reduces_to_universality P hP
    exact ⟨f, hf, hcon, hs⟩
  refine ⟨⟨?_, fun P hP => ?_⟩, ⟨?_, hstrong⟩, fun P hP => ?_, ?_⟩
  · have h := isPi11_hasStrongUniversal (fun _ => true) (Primrec.const true)
    simpa only [true_and] using h
  · obtain ⟨f, hf, _, hs⟩ := hstrong P hP
    exact ⟨f, hf, fun _ => trivial, hs⟩
  · have hb : Primrec fun C : List FinGraph => C.all connectedB :=
      CFree.primrec_list_all Primrec.id (Primrec₂.mk (primrec_connectedB.comp Primrec.snd))
    have h := isPi11_hasStrongUniversal _ hb
    have hiff : ∀ C : List FinGraph, C.all connectedB = true ↔ ConnectedFamily C := fun C => by
      simp only [List.all_eq_true, connectedB_iff, ConnectedFamily]
    simpa only [hiff] using h
  · obtain ⟨f, hf, hcon, _, hw⟩ := pi11_reduces_to_universality P hP
    exact ⟨f, hf, hcon, hw⟩
  · obtain ⟨f, hf, _, hs, hw⟩ := pi11_reduces_to_universality _ isPi11_halting
    exact ⟨not_computablePred_of_halting_reduces hf hs,
      not_computablePred_of_halting_reduces hf hw⟩

end CherlinShelah
