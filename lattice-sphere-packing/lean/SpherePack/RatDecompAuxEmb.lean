module

public import SpherePack.Rational

@[expose] public section

open Module Matrix
open scoped MonoidAlgebra
noncomputable section
namespace SpherePack

section Transl

variable {d : ℕ} {G : Type} [Group G] (A : G →* Matrix.orthogonalGroup (Fin d) ℝ)
  (Λ : Submodule ℤ (RE d)) (ρV : Representation ℚ G (ratSpan Λ))

def embMap : ρV.asModule →ₗ[ℚ] RE d := (ratSpan Λ).subtype ∘ₗ ρV.asModuleEquiv.toLinearMap

theorem embMap_injective : Function.Injective (embMap Λ ρV) :=
  Subtype.val_injective.comp ρV.asModuleEquiv.injective

def emb (N : Submodule ℚ[G] ρV.asModule) : Submodule ℚ (RE d) :=
  (N.restrictScalars ℚ).map (embMap Λ ρV)

theorem mem_emb {N : Submodule ℚ[G] ρV.asModule} {x : RE d} :
    x ∈ emb Λ ρV N ↔ ∃ m ∈ N, embMap Λ ρV m = x := by
  simp [emb]

theorem emb_le (N : Submodule ℚ[G] ρV.asModule) : emb Λ ρV N ≤ ratSpan Λ := by
  rintro x hx
  obtain ⟨m, -, rfl⟩ := (mem_emb Λ ρV).mp hx
  exact (ρV.asModuleEquiv m).2

theorem emb_injective : Function.Injective (emb Λ ρV) := by
  intro N N' h
  ext m
  constructor
  · intro hm
    have : embMap Λ ρV m ∈ emb Λ ρV N' := h ▸ (mem_emb Λ ρV).mpr ⟨m, hm, rfl⟩
    obtain ⟨m', hm', he⟩ := (mem_emb Λ ρV).mp this
    exact (embMap_injective Λ ρV he) ▸ hm'
  · intro hm
    have : embMap Λ ρV m ∈ emb Λ ρV N := h ▸ (mem_emb Λ ρV).mpr ⟨m, hm, rfl⟩
    obtain ⟨m', hm', he⟩ := (mem_emb Λ ρV).mp this
    exact (embMap_injective Λ ρV he) ▸ hm'

theorem emb_le_iff {N N' : Submodule ℚ[G] ρV.asModule} :
    emb Λ ρV N ≤ emb Λ ρV N' ↔ N ≤ N' := by
  constructor
  · intro h m hm
    have : embMap Λ ρV m ∈ emb Λ ρV N' := h ((mem_emb Λ ρV).mpr ⟨m, hm, rfl⟩)
    obtain ⟨m', hm', he⟩ := (mem_emb Λ ρV).mp this
    exact (embMap_injective Λ ρV he) ▸ hm'
  · intro h x hx
    obtain ⟨m, hm, rfl⟩ := (mem_emb Λ ρV).mp hx
    exact (mem_emb Λ ρV).mpr ⟨m, h hm, rfl⟩

theorem emb_bot : emb Λ ρV ⊥ = ⊥ := by
  ext x
  simp [mem_emb, eq_comm]

def embEquiv (N : Submodule ℚ[G] ρV.asModule) : ↥N ≃ₗ[ℚ] ↥(emb Λ ρV N) :=
  LinearEquiv.ofBijective
    (((embMap Λ ρV).comp (N.subtype.restrictScalars ℚ)).codRestrict (emb Λ ρV N)
      (fun m => (mem_emb Λ ρV).mpr ⟨m, m.2, rfl⟩))
    ⟨fun a b h => by
      have h' : embMap Λ ρV (a : ρV.asModule) = embMap Λ ρV (b : ρV.asModule) :=
        congrArg (fun z : ↥(emb Λ ρV N) => (z : RE d)) h
      exact Subtype.ext (embMap_injective Λ ρV h'), by
      rintro ⟨x, hx⟩
      obtain ⟨m, hm, rfl⟩ := (mem_emb Λ ρV).mp hx
      exact ⟨⟨m, hm⟩, rfl⟩⟩

theorem coe_embEquiv (N : Submodule ℚ[G] ρV.asModule) (m : ↥N) :
    ((embEquiv Λ ρV N m : ↥(emb Λ ρV N)) : RE d) = embMap Λ ρV (m : ρV.asModule) := rfl

variable (hρ : ∀ g (v : ratSpan Λ), ((ρV g v : ratSpan Λ) : RE d) = orthAct A g v)

include hρ

theorem embMap_single_smul (g : G) (m : ρV.asModule) :
    embMap Λ ρV (MonoidAlgebra.single g (1 : ℚ) • m) = orthAct A g (embMap Λ ρV m) := by
  have h2 : embMap Λ ρV m = ((ρV.asModuleEquiv m : ratSpan Λ) : RE d) := rfl
  rw [h2, ← hρ g]
  have := ρV.single_smul (1 : ℚ) g m
  simp only [one_smul] at this
  show ((ρV.asModuleEquiv (MonoidAlgebra.single g (1 : ℚ) • m) : ratSpan Λ) : RE d) = _
  rw [this]
  rfl

theorem emb_invariant (N : Submodule ℚ[G] ρV.asModule) : IsInvariant A (emb Λ ρV N) := by
  intro g x hx
  obtain ⟨m, hm, rfl⟩ := (mem_emb Λ ρV).mp hx
  rw [← embMap_single_smul A Λ ρV hρ]
  exact (mem_emb Λ ρV).mpr ⟨_, N.smul_mem _ hm, rfl⟩

theorem exists_emb {N' : Submodule ℚ (RE d)} (hle : N' ≤ ratSpan Λ) (hinv : IsInvariant A N') :
    ∃ N : Submodule ℚ[G] ρV.asModule, emb Λ ρV N = N' := by
  let N : Submodule ℚ[G] ρV.asModule :=
    { carrier := {m | embMap Λ ρV m ∈ N'}
      add_mem' := fun {a b} ha hb => by
        simpa [map_add] using N'.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := by
        intro r m hm
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp
        | add u v hu hv => 
          simp only [Set.mem_ofPred_eq, add_smul, map_add] at *
          exact N'.add_mem hu hv
        | single g t =>
          have : (MonoidAlgebra.single g t : ℚ[G]) • m =
              t • (MonoidAlgebra.single g (1 : ℚ) • m) := by
            rw [← smul_assoc, MonoidAlgebra.smul_single', mul_one]
          simp only [Set.mem_ofPred_eq] at *
          rw [this, map_smul, embMap_single_smul A Λ ρV hρ]
          exact N'.smul_mem _ (hinv g _ hm) }
  refine ⟨N, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨m, hm, rfl⟩ := (mem_emb Λ ρV).mp hx
    exact hm
  · intro hx
    exact (mem_emb Λ ρV).mpr ⟨ρV.asModuleEquiv.symm ⟨x, hle hx⟩, by
      show embMap Λ ρV _ ∈ N'
      simpa [embMap] using hx, by simp [embMap]⟩

theorem isConstituent_emb_iff (N : Submodule ℚ[G] ρV.asModule) :
    IsConstituent A Λ (emb Λ ρV N) ↔ IsAtom N := by
  constructor
  · rintro ⟨-, hne, -, hmin⟩
    refine ⟨fun h => hne (by rw [h, emb_bot]), fun b hb => ?_⟩
    by_contra hb0
    rcases hmin (emb Λ ρV b) ((emb_le_iff Λ ρV).mpr hb.le) (emb_invariant A Λ ρV hρ b) with h | h
    · exact hb0 (emb_injective Λ ρV (h.trans (emb_bot Λ ρV).symm))
    · exact hb.ne (emb_injective Λ ρV h)
  · rintro ⟨hne, hatom⟩
    refine ⟨emb_le Λ ρV N, fun h => hne (emb_injective Λ ρV (h.trans (emb_bot Λ ρV).symm)),
      emb_invariant A Λ ρV hρ N, ?_⟩
    intro N'' hle hinv
    obtain ⟨b, rfl⟩ := exists_emb A Λ ρV hρ (hle.trans (emb_le Λ ρV N)) hinv
    by_cases hb : b = N
    · right
      rw [hb]
    · left
      have hlt : b < N := lt_of_le_of_ne ((emb_le_iff Λ ρV).mp hle) hb
      rw [hatom b hlt, emb_bot]

theorem exists_isConstituent {N' : Submodule ℚ (RE d)} (h : IsConstituent A Λ N') :
    ∃ N : Submodule ℚ[G] ρV.asModule, emb Λ ρV N = N' ∧ IsAtom N := by
  obtain ⟨N, rfl⟩ := exists_emb A Λ ρV hρ h.1 h.2.2.1
  exact ⟨N, rfl, (isConstituent_emb_iff A Λ ρV hρ N).mp h⟩

theorem equivariantIso_emb_iff (N N' : Submodule ℚ[G] ρV.asModule) :
    EquivariantIso A (emb Λ ρV N) (emb Λ ρV N') ↔ Nonempty (↥N ≃ₗ[ℚ[G]] ↥N') := by
  constructor
  · rintro ⟨f, hf⟩
    let F : ↥N ≃ₗ[ℚ] ↥N' := ((embEquiv Λ ρV N).trans f).trans (embEquiv Λ ρV N').symm
    have hFc : ∀ w : ↥N, embMap Λ ρV ((F w : ↥N') : ρV.asModule) =
        ((f (embEquiv Λ ρV N w) : ↥(emb Λ ρV N')) : RE d) := by
      intro w
      have : embEquiv Λ ρV N' (F w) = f (embEquiv Λ ρV N w) := by
        simp [F]
      rw [← this]
      rfl
    have hF : ∀ (g : G) (v : ↥N), F (MonoidAlgebra.single g (1 : ℚ) • v) =
        MonoidAlgebra.single g (1 : ℚ) • F v := by
      intro g v
      apply Subtype.ext
      apply embMap_injective Λ ρV
      rw [hFc]
      have hy : embEquiv Λ ρV N (MonoidAlgebra.single g (1 : ℚ) • v) =
          ⟨orthAct A g ((embEquiv Λ ρV N v : ↥(emb Λ ρV N)) : RE d), by
            have := emb_invariant A Λ ρV hρ N g _ (embEquiv Λ ρV N v).2
            exact this⟩ := by
        apply Subtype.ext
        show embMap Λ ρV ((MonoidAlgebra.single g (1 : ℚ) • v : ↥N) : ρV.asModule) = _
        rw [Submodule.coe_smul]
        exact embMap_single_smul A Λ ρV hρ g _
      rw [hy]
      have := hf g (embEquiv Λ ρV N v) ⟨orthAct A g ((embEquiv Λ ρV N v : ↥(emb Λ ρV N)) : RE d), by
            have := emb_invariant A Λ ρV hρ N g _ (embEquiv Λ ρV N v).2
            exact this⟩ rfl
      rw [← this]
      show _ = embMap Λ ρV ((MonoidAlgebra.single g (1 : ℚ) • (F v : ↥N') : ↥N') : ρV.asModule)
      rw [Submodule.coe_smul, embMap_single_smul A Λ ρV hρ, hFc]
    let FR : ↥N →ₗ[ℚ[G]] ↥N' := MonoidAlgebra.equivariantOfLinearOfComm F.toLinearMap hF
    refine ⟨LinearEquiv.ofBijective FR ⟨fun a b h => F.injective ?_, fun b => ?_⟩⟩
    · simpa [FR, MonoidAlgebra.equivariantOfLinearOfComm_apply] using h
    · obtain ⟨a, ha⟩ := F.surjective b
      exact ⟨a, by simpa [FR, MonoidAlgebra.equivariantOfLinearOfComm_apply] using ha⟩
  · rintro ⟨h⟩
    refine ⟨((embEquiv Λ ρV N).symm.trans (h.restrictScalars ℚ)).trans (embEquiv Λ ρV N'), ?_⟩
    intro g x y hxy
    set n := (embEquiv Λ ρV N).symm x with hn
    have hx : embEquiv Λ ρV N n = x := by simp [hn]
    have hy : embEquiv Λ ρV N (MonoidAlgebra.single g (1 : ℚ) • n) = y := by
      apply Subtype.ext
      show embMap Λ ρV ((MonoidAlgebra.single g (1 : ℚ) • n : ↥N) : ρV.asModule) = _
      rw [Submodule.coe_smul, embMap_single_smul A Λ ρV hρ, ← hxy, ← hx]
      rfl
    have hfx : (((embEquiv Λ ρV N).symm.trans (h.restrictScalars ℚ)).trans (embEquiv Λ ρV N')) x =
        embEquiv Λ ρV N' (h n) := by
      simp [hn]
    have hfy : (((embEquiv Λ ρV N).symm.trans (h.restrictScalars ℚ)).trans (embEquiv Λ ρV N')) y =
        embEquiv Λ ρV N' (h (MonoidAlgebra.single g (1 : ℚ) • n)) := by
      rw [← hy]
      simp
    rw [hfx, hfy, coe_embEquiv, coe_embEquiv, map_smul, Submodule.coe_smul,
      embMap_single_smul A Λ ρV hρ]

theorem isotypic_emb (N : Submodule ℚ[G] ρV.asModule) (hN : IsAtom N) :
    isotypic A Λ (emb Λ ρV N) = emb Λ ρV (isotypicComponent ℚ[G] ρV.asModule N) := by
  have hNs : IsSimpleModule ℚ[G] N := isSimpleModule_iff_isAtom.mpr hN
  apply le_antisymm
  · refine iSup₂_le fun N'' h => ?_
    obtain ⟨b, rfl, hb⟩ := exists_isConstituent A Λ ρV hρ h.1
    obtain ⟨e⟩ := (equivariantIso_emb_iff A Λ ρV hρ N b).mp h.2
    exact (emb_le_iff Λ ρV).mpr (le_sSup ⟨e.symm⟩)
  · intro x hx
    obtain ⟨m, hm, rfl⟩ := (mem_emb Λ ρV).mp hx
    rw [isotypicComponent, sSup_eq_iSup'] at hm
    refine Submodule.iSup_induction _ (motive := fun m => embMap Λ ρV m ∈ isotypic A Λ (emb Λ ρV N))
      hm ?_ ?_ ?_
    · rintro ⟨b, e⟩ m' hm'
      obtain ⟨e⟩ := e
      have hbs : IsSimpleModule ℚ[G] b := by
        have e' : ↥b ≃ₗ[ℚ[G]] ↥N := e
        exact e'.isSimpleModule_iff.mpr hNs
      have hba : IsAtom b := isSimpleModule_iff_isAtom.mp hbs
      have hle : emb Λ ρV b ≤ isotypic A Λ (emb Λ ρV N) :=
        le_iSup₂_of_le (emb Λ ρV b)
          ⟨(isConstituent_emb_iff A Λ ρV hρ b).mpr hba,
            (equivariantIso_emb_iff A Λ ρV hρ N b).mpr ⟨e.symm⟩⟩ le_rfl
      exact hle ((mem_emb Λ ρV).mpr ⟨m', hm', rfl⟩)
    · simp
    · intro u v hu hv
      rw [map_add]
      exact Submodule.add_mem _ hu hv

theorem components_eq :
    Components A Λ = emb Λ ρV '' isotypicComponents ℚ[G] ρV.asModule := by
  ext U
  constructor
  · rintro ⟨N', hN', rfl⟩
    obtain ⟨N, rfl, hatom⟩ := exists_isConstituent A Λ ρV hρ hN'
    exact ⟨isotypicComponent ℚ[G] ρV.asModule N,
      ⟨N, isSimpleModule_iff_isAtom.mpr hatom, rfl⟩, (isotypic_emb A Λ ρV hρ N hatom).symm⟩
  · rintro ⟨c, ⟨S, hS, rfl⟩, rfl⟩
    have hatom : IsAtom S := isSimpleModule_iff_isAtom.mp hS
    exact ⟨emb Λ ρV S, (isConstituent_emb_iff A Λ ρV hρ S).mpr hatom,
      (isotypic_emb A Λ ρV hρ S hatom).symm⟩

end Transl

end SpherePack
