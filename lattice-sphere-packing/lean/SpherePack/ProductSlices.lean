module

public import SpherePack.ProductGluing

@[expose] public section

open Module MeasureTheory Real Submodule ZSpan
noncomputable section
namespace SpherePack.X.ProductData

open LatGen LatXAux.Y LatXAux.Fib Config SPX

variable {c : Config} {u : Finset (Fin c.n) → ℕ} (D : ProductData c u)

abbrev FibIdx (c : Config) (j : Fin c.n) :=
  {o : c.Comp × c.Pt // o.1 j = none ∧ good c o.1 o.2}

variable {j : Fin c.n}

abbrev oi (o : FibIdx c j) : c.Comp := o.1.1
abbrev oσ (o : FibIdx c j) : c.Pt := o.1.2
theorem ohi (o : FibIdx c j) : oi o j = none := o.2.1
theorem ohg (o : FibIdx c j) : good c (oi o) (oσ o) := o.2.2

def secL (S : Finset c.Comp) (o : FibIdx c j) : Finset (Line (c.p j) (c.k j)) :=
  Finset.univ.filter (fun ℓ => Function.update (oi o) j (some ℓ) ∈ S)
def secE (S : Finset c.Comp) (o : FibIdx c j) : Bool := decide (oi o ∈ S)

abbrev YFo (S : Finset c.Comp) (o : FibIdx c j) :=
  YF (c.p j) (c.k j) (u ((c.trivSet (oi o)).erase j)) (D.mult (oi o)) (secL S o) (secE S o)

def pieceAt (o : FibIdx c j) := D.piece j (oi o) (ohi o)

theorem good_update_some {c : Config} (i : c.Comp) (t : c.Pt) (hg : good c i t) (j : Fin c.n)
    (ℓ : Line (c.p j) (c.k j)) (s : ZMod (c.p j)) (hs : s ≠ 0) :
    good c (Function.update i j (some ℓ)) (Function.update t j s) := by
  intro j'
  by_cases h : j' = j
  · subst h; simp [hs]
  · rw [Function.update_of_ne h, Function.update_of_ne h]; exact hg j'

theorem good_update_none {c : Config} (i : c.Comp) (t : c.Pt) (hg : good c i t) (j : Fin c.n) :
    good c (Function.update i j none) (Function.update t j 0) := by
  intro j'
  by_cases h : j' = j
  · subst h; simp
  · rw [Function.update_of_ne h, Function.update_of_ne h]; exact hg j'

theorem oσ_j (o : FibIdx c j) : oσ o j = 0 := (ohg o j).2 (ohi o)

def Ψ (S : Finset c.Comp) (o : FibIdx c j) : D.YFo S o → YS c D.mult S
  | ⟨Sum.inl y, hy⟩ => ⟨⟨Function.update (oi o) j (some y.1),
      Fin.cast (D.cast_eq (oi o) j y.1) y.2.1, Function.update (oσ o) j y.2.2⟩,
      good_update_some _ _ (ohg o) j y.1 y.2.2 hy.2, (Finset.mem_filter.1 hy.1).2⟩
  | ⟨Sum.inr m, hm⟩ => ⟨⟨oi o, m, oσ o⟩,
      ohg o, by
        have h : secE S o = true := hm
        simpa [secE] using h⟩

theorem slice_Ψ (S : Finset c.Comp) (o : FibIdx c j) (x : c.E D.mult) (pos : D.YFo S o) :
    D.slice j (oi o) (oσ o) x pos.1 = x (D.Ψ S o pos).1 := by
  obtain ⟨y, hy⟩ := pos
  cases y <;> rfl

abbrev βj (S : Finset c.Comp) (j : Fin c.n) (y : YS c D.mult S) : FibIdx c j :=
  ⟨(Function.update y.1.1 j none, Function.update y.1.2.2 j 0),
    by simp, good_update_none _ _ y.2.1 j⟩

theorem βj_Ψ (S : Finset c.Comp) (o : FibIdx c j) (pos : D.YFo S o) :
    D.βj S j (D.Ψ S o pos) = o := by
  have h₁ : Function.update (oi o) j none = oi o := Function.update_eq_self_iff.2 (ohi o).symm
  have h₂ : Function.update (oσ o) j 0 = oσ o := Function.update_eq_self_iff.2 (oσ_j o).symm
  obtain ⟨y, hy⟩ := pos
  apply Subtype.ext
  cases y <;> simp only [Ψ, Function.update_idem, h₁, h₂]

theorem Ψ_injective (S : Finset c.Comp) (o : FibIdx c j) : Function.Injective (D.Ψ S o) := by
  rintro ⟨y, hy⟩ ⟨y', hy'⟩ h
  have h1 := congrArg Subtype.val h
  cases y with
  | inl y =>
    obtain ⟨ℓ, κ, s⟩ := y
    cases y' with
    | inl y' =>
      obtain ⟨ℓ', κ', s'⟩ := y'
      simp only [Ψ, X_eq_iff] at h1
      obtain ⟨hc, hv, ht⟩ := h1
      have hℓ : ℓ = ℓ' := by
        have := congrFun hc j
        simp only [Function.update_self, Option.some.injEq] at this
        exact this
      subst hℓ
      have hs : s = s' := by
        have := congrFun ht j
        simpa using this
      subst hs
      have hκ : κ = κ' := Fin.ext hv
      subst hκ
      rfl
    | inr m' =>
      simp only [Ψ, X_eq_iff] at h1
      have := congrFun h1.1 j
      rw [Function.update_self, ohi o] at this
      exact absurd this (by simp)
  | inr m =>
    cases y' with
    | inl y' =>
      simp only [Ψ, X_eq_iff] at h1
      have := congrFun h1.1 j
      rw [Function.update_self, ohi o] at this
      exact absurd this.symm (by simp)
    | inr m' =>
      simp only [Ψ, X_eq_iff] at h1
      have hm : m = m' := Fin.ext h1.2.1
      subst hm
      rfl

theorem Ψ_surj (S : Finset c.Comp) (o : FibIdx c j) (y : YS c D.mult S)
    (hy : D.βj S j y = o) : ∃ pos, D.Ψ S o pos = y := by
  subst o
  obtain ⟨⟨i, κ, t⟩, hg, hS⟩ := y
  dsimp only at hg hS
  cases hij : i j with
  | none =>
    have hi' : Function.update i j none = i := Function.update_eq_self_iff.2 hij.symm
    have ht' : Function.update t j 0 = t := Function.update_eq_self_iff.2 ((hg j).2 hij).symm
    refine ⟨⟨Sum.inr (Fin.cast (congrArg D.mult hi').symm κ), ?_⟩, ?_⟩
    · show secE S _ = true
      simp only [secE, oi, hi', decide_eq_true_eq]
      exact hS
    · apply Subtype.ext
      show (⟨Function.update i j none, _, Function.update t j 0⟩ : c.Index D.mult) = ⟨i, κ, t⟩
      rw [X_eq_iff]
      exact ⟨hi', rfl, ht'⟩
  | some ℓ =>
    have he : Function.update (Function.update i j none) j (some ℓ) = i := by
      rw [Function.update_idem]
      exact Function.update_eq_self_iff.2 hij.symm
    have htj : t j ≠ 0 := fun h0 => by rw [(hg j).1 h0] at hij; exact absurd hij (by simp)
    let κ' := Fin.cast ((D.cast_eq (Function.update i j none) j ℓ).trans (congrArg D.mult he)).symm κ
    refine ⟨⟨Sum.inl (ℓ, κ', t j), ?_, htj⟩, ?_⟩
    · show ℓ ∈ secL S _
      simp only [secL, oi, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [he]
      exact hS
    · apply Subtype.ext
      show (⟨Function.update (Function.update i j none) j (some ℓ), _,
        Function.update (Function.update t j 0) j (t j)⟩ : c.Index D.mult) = ⟨i, κ, t⟩
      rw [X_eq_iff]
      refine ⟨he, rfl, ?_⟩
      rw [Function.update_idem]
      exact Function.update_eq_self j t

def blockEquiv (S : Finset c.Comp) (o : FibIdx c j) :
    D.YFo S o ≃ {y // D.βj S j y = o} :=
  Equiv.ofBijective (fun pos => ⟨D.Ψ S o pos, D.βj_Ψ S o pos⟩)
    ⟨fun p p' h => D.Ψ_injective S o (congrArg Subtype.val h),
     fun y => by
      obtain ⟨pos, hpos⟩ := D.Ψ_surj S o y.1 y.2
      exact ⟨pos, Subtype.ext hpos⟩⟩

def ψS (S : Finset c.Comp) : (YS c D.mult S → ℝ) →ₗ[ℝ] c.V D.mult :=
  (c.VS D.mult S).subtype ∘ₗ (φG c D.mult S).toLinearMap

@[simp] theorem ψS_apply (S : Finset c.Comp) (f : YS c D.mult S → ℝ) :
    ((D.ψS S f : c.V D.mult) : c.E D.mult) = extG c D.mult S f := rfl

variable (j) in
def Mj (S : Finset c.Comp) : Submodule ℤ (YS c D.mult S → ℝ) :=
  (D.Lj j).comap ((D.ψS S).restrictScalars ℤ)

theorem slice_mem_fibSec (S : Finset c.Comp) (o : FibIdx c j) (f : YS c D.mult S → ℝ) :
    D.slice j (oi o) (oσ o) (extG c D.mult S f) ∈
      fibSec (c.p j) (c.k j) (u ((c.trivSet (oi o)).erase j)) (D.mult (oi o)) (secL S o) (secE S o) := by
  rw [mem_fibSec]
  refine ⟨fun ℓ κ => ?_, fun ℓ hℓ κ s => ?_, fun he m => ?_⟩
  · simp only [slice_inl]
    exact ((mem_V _ _ _).1 (extG_memV _ _ S f) _ _ (oσ o) j).1 (by simp)
  · rw [slice_inl]
    apply extG_supp
    simpa [secL] using hℓ
  · rw [slice_inr]
    apply extG_supp
    simpa [secE] using he

theorem slice_extG (S : Finset c.Comp) (o : FibIdx c j) (f : YS c D.mult S → ℝ) :
    D.slice j (oi o) (oσ o) (extG c D.mult S f) =
      extF (c.p j) (c.k j) (u ((c.trivSet (oi o)).erase j)) (D.mult (oi o)) (secL S o) (secE S o) (fun pos => f (D.Ψ S o pos)) := by
  have := fibSec_eq_zero _ _ _ _ _ _
    (D.slice j (oi o) (oσ o) (extG c D.mult S f) -
      extF (c.p j) (c.k j) (u ((c.trivSet (oi o)).erase j)) (D.mult (oi o)) (secL S o) (secE S o) (fun pos => f (D.Ψ S o pos)))
    (sub_mem (D.slice_mem_fibSec S o f) (extF_mem _ _ _ _ _ _ _)) (fun pos => by
      rw [PiLp.sub_apply, slice_Ψ, extG_Y, extF_Y, sub_self])
  exact sub_eq_zero.1 this

theorem slice_const (i : c.Comp) (σ : c.Pt)
    (x : c.E D.mult)
    (hx : x ∈ c.V D.mult) (j' : Fin c.n) (hj' : i j' = none) :
    D.slice j i σ x = D.slice j i (Function.update σ j' 0) x := by
  rw [mem_V] at hx
  ext y
  cases y with
  | inl y =>
    obtain ⟨ℓ, κ, s⟩ := y
    rw [slice_inl, slice_inl]
    by_cases h : j' = j
    · subst h; rw [Function.update_idem]
    · rw [Function.update_comm h]
      symm
      exact (hx _ _ _ j').2 (by rw [Function.update_of_ne h]; exact hj') 0
  | inr m =>
    rw [slice_inr, slice_inr]
    exact ((hx _ _ _ j').2 hj' 0).symm

theorem slice_sum (i : c.Comp) (σ : c.Pt)
    (hi : i j = none) (x : c.E D.mult)
    (hx : x ∈ c.V D.mult) (j' : Fin c.n) (hj' : i j' ≠ none) :
    ∑ s, D.slice j i (Function.update σ j' s) x = 0 := by
  rw [mem_V] at hx
  have hne : j' ≠ j := fun h => by subst h; exact hj' hi
  ext y
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  cases y with
  | inl y =>
    obtain ⟨ℓ, κ, s₀⟩ := y
    simp only [slice_inl]
    rw [Finset.sum_congr rfl fun s _ => by rw [Function.update_comm hne]]
    exact (hx _ _ _ j').1 (by rw [Function.update_of_ne hne]; exact hj')
  | inr m =>
    simp only [slice_inr]
    exact (hx _ _ _ j').1 hj'

theorem slice_all (i : c.Comp) (hi : i j = none) (x : c.E D.mult)
    (hx : x ∈ c.V D.mult)
    (hY : ∀ σ, good c i σ → D.slice j i σ x ∈ (D.piece j i hi).lattice) :
    ∀ σ, D.slice j i σ x ∈ (D.piece j i hi).lattice := by
  refine pt_induction c (Finset.univ.filter (fun j' => i j' ≠ none)) _ (fun σ hσ => ?_)
    (fun σ j' hj' h => ?_) (fun σ j' hj' hσ h => ?_)
  · exact hY σ fun j' => by have := hσ j'; simp at this; exact this
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj'
    rw [D.slice_const (j := j) i σ x hx j' hj']; exact h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
    have hs := D.slice_sum i σ hi x hx j' hj'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod (c.p j')))] at hs
    have h0 : Function.update σ j' 0 = σ := by rw [← hσ]; exact Function.update_eq_self j' σ
    rw [h0, add_eq_zero_iff_eq_neg] at hs
    rw [hs]
    exact neg_mem (Submodule.sum_mem _ fun s hs' => h s (Finset.ne_of_mem_erase hs'))

theorem mem_Mj (S : Finset c.Comp) (f : YS c D.mult S → ℝ) :
    f ∈ D.Mj j S ↔ ∀ o : FibIdx c j, (fun pos => f (D.Ψ S o pos)) ∈
      (D.pieceAt o).coords (secL S o) (secE S o) := by
  constructor
  · intro hf o
    have hf' : D.ψS S f ∈ D.Lj j := hf
    have := hf' (oi o) (oσ o) (ohi o)
    rw [ψS_apply, slice_extG] at this
    exact this
  · intro hf
    show D.ψS S f ∈ D.Lj j
    intro i σ hi
    refine D.slice_all i hi _ (D.ψS S f).2 (fun σ' hσ' => ?_) σ
    let o : FibIdx c j := ⟨(i, σ'), hi, hσ'⟩
    show D.slice j (oi o) (oσ o) (extG c D.mult S f) ∈ _
    rw [slice_extG]
    exact hf o

end SpherePack.X.ProductData
