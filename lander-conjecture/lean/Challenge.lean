module

public import Challenge.Defs

@[expose] public section

open Matrix

namespace Lander

theorem thm_main :
    (∃ D : Finset GGroup, IsDifferenceSet D 147456 73536 36672) ∧ ¬ LanderConjecture := by
  sorry

theorem cor_family :
    (∀ r s : ℕ, ∃ D : Finset (ZMod 9 × (Fin 3 → ZMod 8) × (Fin r → ZMod 4) ×
        (Fin (5 + 2 * s) → ZMod 2)),
      IsHadamardDifferenceSet D (192 * 2 ^ (r + s))) ∧
    ∀ a : ℕ, 7 ≤ a → FLSSQuestion a := by
  sorry

theorem lem_sum (Y : AddChar A ℤˣ → GroupRing) (hY : ∀ ν, E ν * Y ν * invol (Y ν) = 9 • E ν)
    (haug : aug (Y 0) = 3)
    (hF : ∀ g, (∑ ν, E ν * Y ν).coeff g = 2 ∨ (∑ ν, E ν * Y ν).coeff g = -2) :
    IsHadamardDifferenceSet (Finset.univ.filter fun g => (∑ ν, E ν * Y ν).coeff g < 0) 192 := by
  sorry

theorem lem_identities (ν : AddChar A ℤˣ) :
    (∀ (g h : GGroup) (ε δ : ℤ), (ε = 1 ∨ ε = -1) → (δ = 1 ∨ δ = -1) →
      E ν * (ε • (bracket g * T) + δ • (bracket h * (3 - T))) *
        invol (ε • (bracket g * T) + δ • (bracket h * (3 - T))) = 9 • E ν) ∧
    (∀ (g : GGroup) (z : HGroup), (∃ a : A, (a : HGroup) = 4 • z ∧ ν a = -1) →
      E ν * (bracket g * (-1 + 2 * bracket (0, z) + 2 * bracket (0, 3 • z))) *
        invol (bracket g * (-1 + 2 * bracket (0, z) + 2 * bracket (0, 3 • z))) = 9 • E ν) := by
  sorry

theorem prop_partition {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (P : I → Point) (Q R : J → Point) (ε : J → ℤ)
    (νI : I → Label) (νJ : J → Label)
    (νpair : (I ⊕ J × Fin 2) × Fin 3 → Label) (d : (I ⊕ J × Fin 2) × Fin 3 → U)
    (hdistinct : Function.Injective (Sum.elim (fun i => triple (P i)) fun j => triple (R j)))
    (haux : ∀ j, (∀ i, triple (Q j) ≠ triple (P i)) ∧ ∀ j', triple (Q j) ≠ triple (R j'))
    (hfour : ∀ j,
      (Finset.univ.filter fun j' => triple (Q j') = triple (Q j)).card = 4 ∧
      (∑ j' ∈ Finset.univ.filter (fun j' => triple (Q j') = triple (Q j)), νJ j') = 0 ∧
      (∏ j' ∈ Finset.univ.filter (fun j' => triple (Q j') = triple (Q j)), ε j') = -1)
    (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (horder : ∀ m, addOrderOf (d m) = 4)
    (hdisjoint : Pairwise (Function.onFun Disjoint fun m => pair (markedPoint P R m.1) (0, d m)))
    (hcover : Finset.univ.biUnion (fun m => pair (markedPoint P R m.1) (0, d m)) =
      (Finset.univ.biUnion (fun i => triple (P i)) ∪ Finset.univ.biUnion (fun j => triple (R j)) ∪
        Finset.univ.biUnion (fun j => triple (Q j)))ᶜ)
    (hdirection : ∀ m, (νpair m).1 ⬝ᵥ red (d m) = 1)
    (hsum : ∀ M, ∑ k, νpair (M, k) = Sum.elim νI (fun m => νJ m.1) M)
    (honce : Function.Bijective (Sum.elim (Sum.elim νI νJ) νpair))
    (hprincipal : ∃ j, νJ j = 0 ∧ ε j = 1) :
    ∃ D : Finset GGroup, IsHadamardDifferenceSet D 192 := by
  sorry

theorem lem_planes (v : Fin 3 → V) (hv : Function.Injective v) (hv0 : ∀ k, v k ≠ 0)
    (d : V) (hd0 : d ≠ 0) (hd : ∀ k, d ≠ v k) (i : ZMod 2) :
    ∃ τ : Fin 4 → V, Function.Injective τ ∧ (∀ t : V, t ⬝ᵥ d = i ↔ ∃ n, τ n = t) ∧
      τ 0 + τ 1 + τ 2 + τ 3 = 0 ∧ ∀ k : Fin 3, τ k.succ ⬝ᵥ v k = 1 := by
  sorry

theorem lem_slopes (j : Fin 3) :
    ∃ d : {c : V // c ≠ 0} → Fin 3 → U,
      (∀ c k, addOrderOf (d c k) = 4) ∧
      Pairwise (Function.onFun Disjoint fun m : {c : V // c ≠ 0} × Fin 3 =>
        pair (centre j m.1) (d m.1 m.2)) ∧
      Finset.univ.biUnion (fun m : {c : V // c ≠ 0} × Fin 3 =>
        pair (centre j m.1) (d m.1 m.2)) = slopePoints ∧
      ∀ c, Function.Injective fun k => red (d c k) := by
  sorry

theorem lem_fibers (t : ZMod 9) (ht : t = 2 ∨ t = 5 ∨ t = 8) (dir : V → Fin 3 → V)
    (hfour : ∀ v ∈ setR, (Finset.univ.filter fun m : V × Fin 3 => dir m.1 m.2 = v).card = 4) :
    ∃ d : V → Fin 3 → U,
      (∀ y k, addOrderOf (d y k) = 4 ∧ red (d y k) = dir y k) ∧
      Pairwise (Function.onFun Disjoint fun m : V × Fin 3 =>
        pair (pt (if t = 2 then vecE else 0) m.1) (d m.1 m.2)) ∧
      Finset.univ.biUnion (fun m : V × Fin 3 =>
        pair (pt (if t = 2 then vecE else 0) m.1) (d m.1 m.2)) = fiberPoints := by
  sorry

theorem lem_interchange :
    ∃ (ch : Fin 2 → V → Fin 3 → Label) (d : Fin 2 → V → Fin 3 → U),
      (Function.Injective fun m : Fin 2 × V × Fin 3 => ch m.1 m.2.1 m.2.2) ∧
      (∀ l : Label, (∃ q s k, ch q s k = l) ↔ l.1 ∈ setR ∧ ∃ s : V, embed s = l.2) ∧
      (∀ q, Pairwise (Function.onFun Disjoint fun m : V × Fin 3 =>
          pair (pt 0 m.1) (d q m.1 m.2)) ∧
        Finset.univ.biUnion (fun m : V × Fin 3 => pair (pt 0 m.1) (d q m.1 m.2)) = fiberPoints) ∧
      (∀ q s k, addOrderOf (d q s k) = 4 ∧ (ch q s k).1 ⬝ᵥ red (d q s k) = 1) ∧
      ∀ q s, ∑ k, ch q s k = (0, embed s) := by
  sorry

end Lander
