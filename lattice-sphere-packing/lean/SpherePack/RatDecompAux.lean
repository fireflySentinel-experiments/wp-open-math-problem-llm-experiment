module

public import Mathlib

@[expose] public section

open Module
open scoped MonoidAlgebra
noncomputable section
namespace SpherePack

section Abs

variable (k : Type) [Field k] (G : Type) [Group G] (M : Type) [AddCommGroup M] [Module k M]
  [Module k[G] M] [IsScalarTower k k[G] M]

def gAct (g : G) : M →ₗ[k] M where
  toFun x := MonoidAlgebra.single g (1 : k) • x
  map_add' x y := smul_add _ x y
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [smul_comm]

def gRep : G →* Module.End k M where
  toFun g := gAct k G M g
  map_one' := by
    ext x
    show MonoidAlgebra.single (1 : G) (1 : k) • x = x
    rw [← MonoidAlgebra.one_def, one_smul]
  map_mul' g h := by
    ext x
    show MonoidAlgebra.single (g * h) (1 : k) • x =
      MonoidAlgebra.single g (1 : k) • MonoidAlgebra.single h (1 : k) • x
    rw [← mul_smul, MonoidAlgebra.single_mul_single, mul_one]

def conjRep {N N' : Type} [AddCommGroup N] [Module k N] [AddCommGroup N'] [Module k N']
    (e : N ≃ₗ[k] N') (σ : G →* Module.End k N) : G →* Module.End k N' where
  toFun g := e.conj (σ g)
  map_one' := by
    ext x
    simp [LinearEquiv.conj_apply]
  map_mul' g h := by
    ext x
    simp [LinearEquiv.conj_apply]

theorem conjRep_apply {N N' : Type} [AddCommGroup N] [Module k N] [AddCommGroup N'] [Module k N']
    (e : N ≃ₗ[k] N') (σ : G →* Module.End k N) (g : G) (y : N') :
    conjRep k G e σ g y = e (σ g (e.symm y)) := rfl

end Abs

section Decomp

variable {k : Type} [Field k] {G : Type} [Group G] [Finite G] [NeZero (Nat.card G : k)] {M : Type} [AddCommGroup M]
  [Module k M] [Module k[G] M] [IsScalarTower k k[G] M] [FiniteDimensional k M]

theorem abs_decomp [Fintype (isotypicComponents k[G] M)] :
    ∃ (r a : isotypicComponents k[G] M → ℕ)
      (E : M ≃ₗ[k] ((c : isotypicComponents k[G] M) → Fin (r c) → Fin (a c) → k))
      (ρ : ∀ c, G →* Module.End k (Fin (a c) → k)),
      (∀ g w c j, E (gAct k G M g w) c j = ρ c g (E w c j)) ∧
      (∀ c (y : Fin (a c) → k), y ≠ 0 → Submodule.span k (Set.range fun g : G => ρ c g y) = ⊤) ∧
      (∀ c w, w ∈ c.1 ↔ ∀ c', c' ≠ c → E w c' = 0) ∧
      (∀ c, finrank k c.1 = r c * a c) ∧
      (∀ c, 0 < a c) ∧
      (∀ c (S : Submodule k[G] M), IsSimpleModule k[G] S → isotypicComponent k[G] M S = c.1 →
        finrank k S = a c) := by
  classical
  have : IsNoetherian k[G] M := isNoetherian_of_tower k inferInstance
  have : Module.Finite k[G] M := inferInstance
  have hS : ∀ c : isotypicComponents k[G] M, ∃ S : Submodule k[G] M,
      IsSimpleModule k[G] S ∧ c.1 = isotypicComponent k[G] M S := fun c => c.2
  choose S hSs hSc using hS
  have hiso : ∀ c : isotypicComponents k[G] M, IsIsotypicOfType k[G] c.1 (S c) := fun c => by
    have := hSs c
    rw [hSc c]
    exact IsIsotypicOfType.isotypicComponent _ _ _
  have hfun : ∀ c : isotypicComponents k[G] M, ∃ n : ℕ, Nonempty (c.1 ≃ₗ[k[G]] Fin n → S c) :=
    fun c => (hiso c).linearEquiv_fun
  choose r Ψ using hfun
  have hfin : ∀ c : isotypicComponents k[G] M, FiniteDimensional k (S c) := fun c =>
    Module.Finite.of_injective ((S c).subtype.restrictScalars k) (S c).subtype_injective
  let a : isotypicComponents k[G] M → ℕ := fun c => finrank k (S c)
  let e : ∀ c : isotypicComponents k[G] M, S c ≃ₗ[k] (Fin (a c) → k) := fun c =>
    haveI := hfin c
    (Module.finBasis k (S c)).equivFun
  have ind : iSupIndep (fun c : isotypicComponents k[G] M => c.1) :=
    (sSupIndep_iff _).mp (sSupIndep_isotypicComponents k[G] M)
  have htop : ⨆ c : isotypicComponents k[G] M, c.1 = ⊤ :=
    (sSup_eq_iSup' _).symm.trans (sSup_isotypicComponents k[G] M)
  let Φ1 : M ≃ₗ[k[G]] ((c : isotypicComponents k[G] M) → Fin (r c) → S c) :=
    ((ind.linearEquiv htop).symm.trans
      DFinsupp.linearEquivFunOnFintype).trans
      (LinearEquiv.piCongrRight fun c => (Ψ c).some)
  let E : M ≃ₗ[k] ((c : isotypicComponents k[G] M) → Fin (r c) → Fin (a c) → k) :=
    (Φ1.restrictScalars k).trans
      (LinearEquiv.piCongrRight fun c => LinearEquiv.piCongrRight fun _ => e c)
  let ρ : ∀ c : isotypicComponents k[G] M, G →* Module.End k (Fin (a c) → k) := fun c =>
    conjRep k G (e c) (gRep k G (S c))
  refine ⟨r, a, E, ρ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g w c j
    have h1 : Φ1 (gAct k G M g w) = MonoidAlgebra.single g (1 : k) • Φ1 w := map_smul Φ1 _ _
    show e c ((Φ1 (gAct k G M g w)) c j) =
      conjRep k G (e c) (gRep k G (S c)) g (e c ((Φ1 w) c j))
    rw [h1, conjRep_apply, LinearEquiv.symm_apply_apply]
    rfl
  · intro c y hy
    have hy' : (e c).symm y ≠ 0 := by simpa using hy
    set x := (e c).symm y with hx
    have h0 : Submodule.span k[G] {x} = ⊤ := by
      have := hSs c
      rcases eq_bot_or_eq_top (Submodule.span k[G] {x}) with h | h
      · exact absurd (Submodule.span_singleton_eq_bot.mp h) hy'
      · exact h
    have hspan : Submodule.span k (Set.range fun g : G => MonoidAlgebra.single g (1 : k) • x) =
        ⊤ := by
      rw [eq_top_iff]
      intro z hz0
      have hz : z ∈ Submodule.span k[G] {x} := by rw [h0]; trivial
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
      clear hz hz0
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp
      | add u v hu hv => rw [add_smul]; exact Submodule.add_mem _ hu hv
      | single g t =>
        have : (MonoidAlgebra.single g t : k[G]) • x = t • (MonoidAlgebra.single g (1 : k) • x) := by
          rw [← smul_assoc, MonoidAlgebra.smul_single', mul_one]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
    have hmap : Submodule.span k (Set.range fun g : G => ρ c g y) =
        (Submodule.span k (Set.range fun g : G => MonoidAlgebra.single g (1 : k) • x)).map
          (e c).toLinearMap := by
      rw [Submodule.map_span, ← Set.range_comp]
      congr 2
    rw [hmap, hspan, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (e c).surjective
  · intro c w
    have key : ∀ c' : isotypicComponents k[G] M,
        E w c' = 0 ↔ (ind.linearEquiv htop).symm w c' = 0 := by
      intro c'
      have hΦ : Φ1 w c' = (Ψ c').some ((ind.linearEquiv htop).symm w c') := rfl
      rw [← (map_eq_zero_iff _ (Ψ c').some.injective), ← hΦ]
      constructor
      · intro h
        funext j
        have h3 : e c' (Φ1 w c' j) = 0 := congrFun h j
        exact (map_eq_zero_iff _ (e c').injective).mp h3
      · intro h
        funext j
        show e c' (Φ1 w c' j) = 0
        rw [h]
        simp
    simp_rw [key]
    constructor
    · intro hw c' hne
      rw [iSupIndep.linearEquiv_symm_apply ind htop hw]
      exact DFinsupp.single_eq_of_ne hne
    · intro h
      have h2 : (ind.linearEquiv htop).symm w =
          DFinsupp.single c ((ind.linearEquiv htop).symm w c) := by
        refine DFinsupp.ext fun c' => ?_
        by_cases hc : c' = c
        · subst hc
          simp
        · rw [DFinsupp.single_eq_of_ne hc]
          exact h c' hc
      have h3 : w = (ind.linearEquiv htop) (DFinsupp.single c ((ind.linearEquiv htop).symm w c)) := by
        rw [← h2]
        simp
      rw [h3]
      simp
  · intro c
    have := hfin c
    have h1 := ((Ψ c).some.restrictScalars k).finrank_eq
    rw [h1, Module.finrank_pi_fintype]
    simp [a]
  · intro c
    have := hfin c
    have := IsSimpleModule.nontrivial k[G] (S c)
    exact Module.finrank_pos
  · intro c S' hS' hc
    have h1 : IsIsotypicOfType k[G] c.1 S' := by
      rw [← hc]
      exact IsIsotypicOfType.isotypicComponent _ _ _
    have hle : S c ≤ c.1 := by
      rw [hSc c]
      exact (S c).le_isotypicComponent
    have := hSs c
    obtain ⟨f⟩ := isIsotypicOfType_submodule_iff.mp h1 (S c) hle
    have := hfin c
    exact (f.restrictScalars k).finrank_eq.symm

end Decomp

end SpherePack
