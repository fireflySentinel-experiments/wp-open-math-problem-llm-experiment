module

public import SpherePack.Rational
public import SpherePack.RatDecompAux
public import SpherePack.RatDecompAuxEmb

@[expose] public section

open Module Matrix
open scoped MonoidAlgebra
noncomputable section
namespace SpherePack

variable {d : ℕ} {G : Type} [CommGroup G] [Fintype G]
  (A : G →* Matrix.orthogonalGroup (Fin d) ℝ) (Λ : Submodule ℤ (RE d))

omit [Fintype G] in
theorem orthAct_mem_ratSpan (hP : PreservesLattice A Λ) (g : G) {w : RE d} (hw : w ∈ ratSpan Λ) :
    orthAct A g w ∈ ratSpan Λ := by
  unfold ratSpan at hw ⊢
  induction hw using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (hP g x hx)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [(orthAct A g).map_smul_of_tower]
    exact Submodule.smul_mem _ c hx

omit [Fintype G] in
theorem orthAct_one : orthAct A 1 = LinearMap.id := by
  ext x : 1
  simp [orthAct]

omit [Fintype G] in
theorem orthAct_mul (g h : G) : orthAct A (g * h) = orthAct A g ∘ₗ orthAct A h := by
  ext x : 1
  simp [orthAct]

def ratAct (hP : PreservesLattice A Λ) (g : G) : ratSpan Λ →ₗ[ℚ] ratSpan Λ where
  toFun w := ⟨orthAct A g w, orthAct_mem_ratSpan A Λ hP g w.2⟩
  map_add' x y := by
    apply Subtype.ext
    exact map_add (orthAct A g) _ _
  map_smul' c x := by
    apply Subtype.ext
    exact (orthAct A g).map_smul_of_tower c _

def ratRep (hP : PreservesLattice A Λ) : Representation ℚ G (ratSpan Λ) where
  toFun g := ratAct A Λ hP g
  map_one' := by
    ext x : 1
    apply Subtype.ext
    show orthAct A 1 x = x
    rw [orthAct_one]
    rfl
  map_mul' g h := by
    ext x : 1
    apply Subtype.ext
    show orthAct A (g * h) x = orthAct A g (orthAct A h x)
    rw [orthAct_mul]
    rfl

structure RatDecomp (hP : PreservesLattice A Λ) where
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  comp : ι → Submodule ℚ (RE d)
  a : ι → ℕ
  r : ι → ℕ
  E : ratSpan Λ ≃ₗ[ℚ] ((i : ι) → Fin (r i) → Fin (a i) → ℚ)
  ρ : ∀ i, G →* Module.End ℚ (Fin (a i) → ℚ)
  comp_injective : Function.Injective comp
  range_comp : Set.range comp = Components A Λ
  comp_le : ∀ i, comp i ≤ ratSpan Λ
  apos : ∀ i, 0 < a i
  equivariant : ∀ (g : G) (w : ratSpan Λ) (i : ι) (k : Fin (r i)),
    E (ratAct A Λ hP g w) i k = ρ i g (E w i k)
  irreducible : ∀ (i : ι) (y : Fin (a i) → ℚ), y ≠ 0 →
    Submodule.span ℚ (Set.range fun g : G => ρ i g y) = ⊤
  block : ∀ (i : ι) (w : ratSpan Λ), (w : RE d) ∈ comp i ↔ ∀ j, j ≠ i → E w j = 0
  dim_comp : ∀ i, finrank ℚ (comp i) = r i * a i
  constituent_dim : ∀ N : Submodule ℚ (RE d), IsConstituent A Λ N →
    ∃ i, isotypic A Λ N = comp i ∧ finrank ℚ N = a i

attribute [instance] RatDecomp.fintype RatDecomp.decEq

theorem finiteDimensional_ratSpan [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    FiniteDimensional ℚ (ratSpan Λ) := by
  have hfg : Λ.FG := Module.Finite.iff_fg.mp inferInstance
  obtain ⟨s, hs⟩ := hfg
  have hle : ratSpan Λ ≤ Submodule.span ℚ (s : Set (RE d)) := by
    unfold ratSpan
    rw [Submodule.span_le]
    intro x hx
    rw [← hs] at hx
    exact Submodule.span_le_restrictScalars ℤ ℚ (s : Set (RE d)) hx
  have : FiniteDimensional ℚ (Submodule.span ℚ (s : Set (RE d))) :=
    FiniteDimensional.span_finset ℚ s
  exact Submodule.finiteDimensional_of_le hle

theorem RatDecomp.nonempty [DiscreteTopology Λ] [IsZLattice ℝ Λ] (hP : PreservesLattice A Λ) :
    Nonempty (RatDecomp A Λ hP) := by
  classical
  have hfd : FiniteDimensional ℚ (ratSpan Λ) := finiteDimensional_ratSpan Λ
  let ρV : Representation ℚ G (ratSpan Λ) := ratRep A Λ hP
  have hρ : ∀ g (v : ratSpan Λ), ((ρV g v : ratSpan Λ) : RE d) = orthAct A g v := fun _ _ => rfl
  have : NeZero (Nat.card G : ℚ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  have : FiniteDimensional ℚ ρV.asModule := inferInstance
  have : IsNoetherian ℚ[G] ρV.asModule := isNoetherian_of_tower ℚ inferInstance
  have : Fintype (isotypicComponents ℚ[G] ρV.asModule) := Fintype.ofFinite _
  obtain ⟨r, a, E, ρ, hE, hirr, hblk, hdim, hapos, hS⟩ :=
    abs_decomp (k := ℚ) (G := G) (M := ρV.asModule)
  refine ⟨{
    ι := isotypicComponents ℚ[G] ρV.asModule
    comp := fun c => emb Λ ρV c.1
    a := a
    r := r
    E := ρV.asModuleEquiv.symm.trans E
    ρ := ρ
    comp_injective := fun c c' h => Subtype.ext (emb_injective Λ ρV h)
    range_comp := by
      rw [components_eq A Λ ρV hρ]
      exact (Set.image_eq_range _ _).symm
    comp_le := fun c => emb_le Λ ρV c.1
    apos := hapos
    equivariant := ?_
    irreducible := hirr
    block := ?_
    dim_comp := ?_
    constituent_dim := ?_ }⟩
  · intro g w c j
    have h1 : ρV.asModuleEquiv.symm (ratAct A Λ hP g w) =
        gAct ℚ G ρV.asModule g (ρV.asModuleEquiv.symm w) := by
      show ρV.asModuleEquiv.symm (ρV g w) = _
      rw [Representation.asModuleEquiv_symm_map_rho]
      rfl
    show E (ρV.asModuleEquiv.symm (ratAct A Λ hP g w)) c j = _
    rw [h1, hE]
    rfl
  · intro c w
    have : (w : RE d) ∈ emb Λ ρV c.1 ↔ ρV.asModuleEquiv.symm w ∈ c.1 := by
      constructor
      · intro hw
        obtain ⟨m, hm, he⟩ := (mem_emb Λ ρV).mp hw
        have : ρV.asModuleEquiv m = w := Subtype.ext he
        rw [← this]
        simpa using hm
      · intro hw
        exact (mem_emb Λ ρV).mpr ⟨_, hw, by simp [embMap]⟩
    exact this.trans (hblk c (ρV.asModuleEquiv.symm w))
  · intro c
    show finrank ℚ (emb Λ ρV c.1) = r c * a c
    rw [← (embEquiv Λ ρV c.1).finrank_eq]
    exact hdim c
  · intro N hN
    obtain ⟨N₀, rfl, hatom⟩ := exists_isConstituent A Λ ρV hρ hN
    have hsimple : IsSimpleModule ℚ[G] N₀ := isSimpleModule_iff_isAtom.mpr hatom
    let c : isotypicComponents ℚ[G] ρV.asModule :=
      ⟨isotypicComponent ℚ[G] ρV.asModule N₀, N₀, hsimple, rfl⟩
    refine ⟨c, isotypic_emb A Λ ρV hρ N₀ hatom, ?_⟩
    rw [← (embEquiv Λ ρV N₀).finrank_eq]
    exact hS c N₀ hsimple rfl

omit [Fintype G] in
theorem RatDecomp.two_le_r {hP : PreservesLattice A Λ} (D : RatDecomp A Λ hP)
    (hm : MultiplicityAtLeastTwo A Λ) (i : D.ι) : 2 ≤ D.r i := by
  have hi : D.comp i ∈ Components A Λ := D.range_comp ▸ Set.mem_range_self i
  obtain ⟨N, hN, hiso⟩ := hi
  obtain ⟨j, hj, hdim⟩ := D.constituent_dim N hN
  have hji : j = i := D.comp_injective (hj.symm.trans hiso.symm)
  subst hji
  have h1 := hm N hN
  rw [← hiso, D.dim_comp, hdim] at h1
  have hpos := D.apos j
  by_contra hlt
  push Not at hlt
  interval_cases (D.r j)
  · simp at h1
    omega
  · omega

end SpherePack
