module

public import SpherePack.Rational

@[expose] public section

open Module Matrix
noncomputable section
namespace SpherePack

variable {d : ℕ} (Λ : Submodule ℤ (RE d))

theorem span_ratSpan_real [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    Submodule.span ℝ ((ratSpan Λ : Submodule ℚ (RE d)) : Set (RE d)) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← IsZLattice.span_top (K := ℝ) (L := Λ)]
  exact Submodule.span_mono fun x hx => Submodule.subset_span hx

private theorem exists_ext_aux [DiscreteTopology Λ] [IsZLattice ℝ Λ] {κ : Type} [Fintype κ]
    (φ : ratSpan Λ →ₗ[ℚ] (κ → ℝ)) :
    ∃ ψ : RE d →ₗ[ℝ] (κ → ℝ), ∀ w : ratSpan Λ, ψ w = φ w := by
  have : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  have : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  let b := Module.Free.chooseBasis ℤ Λ
  let B : Basis (Module.Free.ChooseBasisIndex ℤ Λ) ℝ (RE d) := Basis.ofZLatticeBasis ℝ Λ b
  have hbmem : ∀ i, (b i : RE d) ∈ ratSpan Λ := fun i => Submodule.subset_span (b i).2
  refine ⟨B.constr ℝ fun i => φ ⟨b i, hbmem i⟩, ?_⟩
  intro w
  obtain ⟨x, hx⟩ := w
  change (B.constr ℝ fun i => φ ⟨b i, hbmem i⟩) x = φ ⟨x, hx⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    have h1 : (⟨x, hx⟩ : Λ) = ∑ i, b.repr ⟨x, hx⟩ i • b i := (b.sum_repr ⟨x, hx⟩).symm
    have h2 : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : RE d) := by
      have := congrArg Subtype.val h1
      rw [Submodule.coe_sum] at this
      simpa using this
    have h3 : (⟨x, Submodule.subset_span hx⟩ : ratSpan Λ) =
        ∑ i, b.repr ⟨x, hx⟩ i • (⟨b i, hbmem i⟩ : ratSpan Λ) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simpa using h2
    have hψb : ∀ i, (B.constr ℝ fun i => φ ⟨b i, hbmem i⟩) (b i) = φ ⟨b i, hbmem i⟩ := by
      intro i
      have := B.constr_basis ℝ (fun i => φ ⟨b i, hbmem i⟩) i
      rwa [show B i = (b i : RE d) from Basis.ofZLatticeBasis_apply ℝ Λ b i] at this
    calc (B.constr ℝ fun i => φ ⟨b i, hbmem i⟩) x
        = (B.constr ℝ fun i => φ ⟨b i, hbmem i⟩) (∑ i, b.repr ⟨x, hx⟩ i • (b i : RE d)) :=
          congrArg _ h2
      _ = φ (∑ i, b.repr ⟨x, hx⟩ i • (⟨b i, hbmem i⟩ : ratSpan Λ)) := by
          simp only [map_sum, map_zsmul, hψb]
      _ = φ ⟨x, Submodule.subset_span hx⟩ := by rw [h3]
  | zero =>
    rw [map_zero]
    exact (map_zero φ).symm
  | add x y hx hy ihx ihy =>
    have : (⟨x + y, Submodule.add_mem _ hx hy⟩ : ratSpan Λ) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [this, map_add, map_add, ihx, ihy]
  | smul c x hx ih =>
    have : (⟨c • x, Submodule.smul_mem _ c hx⟩ : ratSpan Λ) = c • ⟨x, hx⟩ := rfl
    rw [this, map_smul φ, ← ih]
    exact map_rat_smul _ c x

theorem exists_realExtension [DiscreteTopology Λ] [IsZLattice ℝ Λ] {κ : Type} [Fintype κ]
    (F : ratSpan Λ ≃ₗ[ℚ] (κ → ℚ)) :
    ∃ e : RE d ≃ₗ[ℝ] (κ → ℝ), ∀ (w : ratSpan Λ) (k : κ), e w k = ((F w k : ℚ) : ℝ) := by
  classical
  let c : (κ → ℚ) →ₗ[ℚ] (κ → ℝ) :=
    { toFun := fun v k => ((v k : ℚ) : ℝ)
      map_add' := fun v u => by ext k; simp
      map_smul' := fun a v => by ext k; simp [Rat.smul_def] }
  obtain ⟨ψ, hψ⟩ := exists_ext_aux Λ (c ∘ₗ F.toLinearMap)
  let G : (κ → ℝ) →ₗ[ℝ] RE d :=
    (Pi.basisFun ℝ κ).constr ℝ fun k => ((F.symm (Pi.single k 1) : ratSpan Λ) : RE d)
  have hG : ∀ v : κ → ℚ, G (c v) = (F.symm v : RE d) := by
    intro v
    have hc : c v = ∑ k, ((v k : ℚ) : ℝ) • (Pi.single k 1 : κ → ℝ) := by
      ext k; simp [c, Pi.single_apply]
    have hv : v = ∑ k, v k • (Pi.single k 1 : κ → ℚ) := by
      ext k; simp [Pi.single_apply]
    rw [hc, map_sum]
    conv_rhs => rw [hv, map_sum]
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    have : G (Pi.single k 1) = ((F.symm (Pi.single k 1) : ratSpan Λ) : RE d) := by
      simp [G]
    rw [this, map_smul, Submodule.coe_smul, Rat.cast_smul_eq_qsmul]
  have h1 : G ∘ₗ ψ = LinearMap.id := by
    have : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
    have : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
    let b := Module.Free.chooseBasis ℤ Λ
    refine (Basis.ofZLatticeBasis ℝ Λ b).ext fun i => ?_
    rw [Basis.ofZLatticeBasis_apply]
    have hm : (b i : RE d) ∈ ratSpan Λ := Submodule.subset_span (b i).2
    have := hψ ⟨b i, hm⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [show ((b i : Λ) : RE d) = ((⟨b i, hm⟩ : ratSpan Λ) : RE d) from rfl, this]
    simp [hG]
  have h2 : ψ ∘ₗ G = LinearMap.id := by
    refine (Pi.basisFun ℝ κ).ext fun k => ?_
    have : G (Pi.single k 1) = ((F.symm (Pi.single k 1) : ratSpan Λ) : RE d) := by
      simp [G]
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Pi.basisFun_apply]
    rw [this, hψ]
    ext j
    simp only [c]
    by_cases h : j = k
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]
  refine ⟨LinearEquiv.ofLinearMap ψ G h2 h1, fun w k => ?_⟩
  simp [hψ, c]

private def nestedEquiv (R : Type) [CommSemiring R] {ι : Type} (r a : ι → ℕ) :
    ((i : ι) → Fin (r i) → Fin (a i) → R) ≃ₗ[R] ((Σ i, Fin (r i) × Fin (a i)) → R) where
  toFun x p := x p.1 p.2.1 p.2.2
  invFun y i k t := y ⟨i, k, t⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv y := by
    funext p
    rfl

theorem exists_realExtension_nested [DiscreteTopology Λ] [IsZLattice ℝ Λ] {ι : Type} [Fintype ι]
    (r a : ι → ℕ) (F : ratSpan Λ ≃ₗ[ℚ] ((i : ι) → Fin (r i) → Fin (a i) → ℚ)) :
    ∃ e : RE d ≃ₗ[ℝ] ((i : ι) → Fin (r i) → Fin (a i) → ℝ),
      ∀ (w : ratSpan Λ) (i : ι) (k : Fin (r i)) (t : Fin (a i)), e w i k t = ((F w i k t : ℚ) : ℝ) := by
  obtain ⟨e, he⟩ := exists_realExtension Λ (F.trans (nestedEquiv ℚ r a))
  exact ⟨e.trans (nestedEquiv ℝ r a).symm, fun w i k t => he w ⟨i, k, t⟩⟩

end SpherePack
