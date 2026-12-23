module

public import SpherePack.Isotypic
public import SpherePack.RationalBlocks

@[expose] public section

open Module Matrix Submodule
noncomputable section
namespace SpherePack.RationalDecomposition

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Type} [CommGroup G] {ι : Type}
  {act : G →* (V ≃ₗᵢ[ℝ] V)} {Γ : Submodule ℤ V} (b : RationalDecomposition act Γ ι)

attribute [local instance 10] rationalScalars

private lemma denominator (x : V) (hx : x ∈ Submodule.span ℚ (Γ : Set V)) :
    ∃ n : ℕ, 0 < n ∧ n • x ∈ Γ := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_pos, by simpa using hx⟩
  | zero => exact ⟨1, one_pos, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn, hnx⟩ := hx
    obtain ⟨m, hm, hmy⟩ := hy
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    rw [smul_add, mul_smul, mul_comm m n, mul_smul]
    exact Γ.add_mem (Γ.toAddSubgroup.nsmul_mem hnx m) (Γ.toAddSubgroup.nsmul_mem hmy n)
  | smul a x _ h =>
    obtain ⟨n, hn, hnx⟩ := h
    refine ⟨a.den * n, Nat.mul_pos a.den_pos hn, ?_⟩
    rw [mul_smul, smul_comm n, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Rat.den_mul_eq_num,
      Int.cast_smul_eq_zsmul]
    exact Γ.smul_mem _ hnx

private lemma single_expansion {a r : ι → ℕ} [Fintype ι] [DecidableEq ι]
    (x : (i : ι) → Fin (r i) → Fin (a i) → ℝ) :
    x = ∑ i, ∑ k, ∑ j, x i k j • Pi.single i (Pi.single k (Pi.single j (1 : ℝ))) := by
  funext i k j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single k]
    · simp [Pi.single_apply]
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl.symm]
    · simp
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl.symm]
  · simp

variable [FiniteDimensional ℝ V] [Fintype ι] [DiscreteTopology Γ] [IsZLattice ℝ Γ]

lemma real_coordinates :
    ∃ f : V ≃ₗ[ℝ] ((i : ι) → Fin (b.r i) → Fin (b.a i) → ℝ),
      ∀ x : Submodule.span ℚ (Γ : Set V), ∀ i k j, f x i k j = (b.e x i k j : ℝ) := by
  classical
  have : IsScalarTower ℚ ℝ V := IsScalarTower.of_compHom ℚ ℝ V
  let B := Module.Free.chooseBasis ℤ Γ
  let R := B.ofZLatticeBasis ℝ Γ
  have hspan : Submodule.span ℚ (Set.range R) = Submodule.span ℚ (Γ : Set V) := by
    rw [← Submodule.span_span_of_tower ℤ ℚ (Set.range R), B.ofZLatticeBasis_span ℝ Γ]
  let Q := (R.restrictScalars ℚ).map (LinearEquiv.ofEq _ _ hspan)
  have hQ (l) : (Q l : V) = R l := R.restrictScalars_apply ℚ l
  let W := (i : ι) → Fin (b.r i) → Fin (b.a i) → ℝ
  let E : Submodule.span ℚ (Γ : Set V) →ₗ[ℚ] W :=
    { toFun := fun x i k j => (b.e x i k j : ℝ)
      map_add' := by intros; ext; simp [W]
      map_smul' := by intros; ext; simp [W, Rat.smul_def] }
  let f := R.constr ℝ (fun l => E (Q l))
  have he : (f.restrictScalars ℚ).comp (Submodule.span ℚ (Γ : Set V)).subtype = E := by
    apply Q.ext
    intro l
    change f (Q l) = E (Q l)
    rw [hQ]; exact R.constr_basis ℝ _ l
  have hd : finrank ℝ V = finrank ℝ W := by
    rw [finrank_eq_card_basis R, ← finrank_eq_card_basis Q, b.e.finrank_eq]
    simp [W, Module.finrank_pi_fintype]
  have hs : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Submodule.eq_top_iff']
    intro x
    rw [single_expansion x]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    let y : (i : ι) → Fin (b.r i) → Fin (b.a i) → ℚ := Pi.single i (Pi.single k (Pi.single j 1))
    refine ⟨b.e.symm y, ?_⟩
    change ((f.restrictScalars ℚ).comp (Submodule.span ℚ (Γ : Set V)).subtype) (b.e.symm y) = _
    rw [he]
    funext i' k' j'
    change (b.e (b.e.symm y) i' k' j' : ℝ) = _
    rw [LinearEquiv.apply_symm_apply]
    by_cases hi : i' = i
    · subst i'
      by_cases hk : k' = k
      · subst k'
        by_cases hj : j' = j <;> simp [y, hj]
      · simp [y, hk]
    · simp [y,hi]
  let e := LinearEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs, hs⟩
  exact ⟨e, fun x i k j => congrFun (congrFun (congrFun (DFunLike.congr_fun he x) i) k) j⟩

omit [CommGroup G] in
private lemma span_base_change {a : ℕ} (f : G → Fin a → ℚ)
    (hf : Submodule.span ℚ (Set.range f) = ⊤) :
    Submodule.span ℝ (Set.range fun g j => (f g j : ℝ)) = ⊤ := by
  let P := Submodule.span ℝ (Set.range fun g j => (f g j : ℝ))
  have hs (y : Fin a → ℚ) : (fun j => (y j : ℝ)) ∈ P := by
    have hy : y ∈ Submodule.span ℚ (Set.range f) := by rw [hf]; trivial
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      exact Submodule.subset_span ⟨g, rfl⟩
    | zero => simp only [Pi.zero_apply, Rat.cast_zero]; exact P.zero_mem
    | add x y _ _ hx hy =>
      convert P.add_mem hx hy using 1
      ext
      simp
    | smul q x _ hx =>
      convert P.smul_mem (q : ℝ) hx using 1
      ext
      simp
  rw [Submodule.eq_top_iff']
  intro x
  rw [← Finset.univ_sum_single x]
  apply P.sum_mem
  intro j _
  have h : Pi.single j (1 : ℝ) ∈ P := by
    convert hs (Pi.single j 1) using 1
    ext l
    by_cases h : l = j <;> simp [h]
  simpa [← Pi.single_smul] using P.smul_mem (x j) h

set_option maxHeartbeats 800000 in
theorem extend [DecidableEq ι] :
    ∃ R : RationalBlocks act Γ ι, ∀ S : Finset ι, R.part S = b.part S := by
  obtain ⟨f, hf⟩ := b.real_coordinates
  let ρ (i : ι) : G →* Module.End ℝ (Fin (b.a i) → ℝ) :=
    Matrix.toLinAlgEquiv'.toMonoidHom.comp
      ((algebraMap ℚ ℝ).mapMatrix.toMonoidHom.comp (b.ρ i))
  have hr (i : ι) (g : G) (x : Fin (b.a i) → ℚ) :
      ρ i g (fun j => (x j : ℝ)) = fun j => ((b.ρ i g *ᵥ x) j : ℝ) := by
    funext j
    exact (RingHom.map_mulVec (algebraMap ℚ ℝ) (b.ρ i g) x j).symm
  have he (g : G) (x : V) (i : ι) (k : Fin (b.r i)) :
      f (act g x) i k = ρ i g (f x i k) := by
    have hx : x ∈ Submodule.span ℝ (Γ : Set V) := by rw [IsZLattice.span_top]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      let y : Submodule.span ℚ (Γ : Set V) := ⟨x, Submodule.subset_span hx⟩
      let z : Submodule.span ℚ (Γ : Set V) :=
        ⟨act g x, Submodule.subset_span (b.invariant g x hx)⟩
      change f z i k = ρ i g (f y i k)
      rw [funext (hf z i k), funext (hf y i k), hr]
      exact congrArg (fun v : Fin (b.a i) → ℚ => fun j => (v j : ℝ)) (b.equivariant g x hx i k)
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]
  have hsingle (i : ι) (k : Fin (b.r i)) (y : Fin (b.a i) → ℚ) :
      f (b.e.symm (Pi.single i (Pi.single k y))) =
      Pi.single i (Pi.single k (fun j => (y j : ℝ))) := by
    funext l m j
    rw [hf, LinearEquiv.apply_symm_apply]
    by_cases hl : l = i
    · subst l
      by_cases hm : m = k <;> simp [hm]
    · simp [hl]
  let R : RationalBlocks act Γ ι :=
    { a := b.a
      r := b.r
      apos := b.apos
      mult := b.mult
      e := f
      ρ := ρ
      invariant := b.invariant
      equivariant := he
      rational := by
        intro x hx i k l
        let y : Submodule.span ℚ (Γ : Set V) := ⟨x, Submodule.subset_span hx⟩
        change ∃ n : ℕ, 0 < n ∧ n • f.symm (Pi.single i (Pi.single l (f y i k))) ∈ Γ
        rw [funext (hf y i k), ← hsingle, LinearEquiv.symm_apply_apply]
        exact denominator _ (Subtype.property _)
      irreducible := by
        rintro i y hy ⟨k, hk⟩
        let x : Submodule.span ℚ (Γ : Set V) :=
          ⟨f.symm (Pi.single i (Pi.single k y)), Submodule.subset_span hk⟩
        have heq : y = fun j => (b.e x i k j : ℝ) := by
          rw [← funext (hf x i k)]
          simp [x]
        have hx : b.e x i k ≠ 0 := by
          intro h
          apply hy
          funext j
          rw [congrFun heq j, h]
          simp
        rw [heq]
        simp_rw [hr]
        exact span_base_change _ (b.irreducible i _ hx) }
  refine ⟨R, fun S => le_antisymm ?_ ?_⟩
  · intro x hx
    have heq : x = f.symm (f x) := (f.symm_apply_apply _).symm
    rw [heq, single_expansion (f x), map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_sum]
    apply Submodule.sum_mem
    intro k _
    rw [map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    by_cases hi : i ∈ S
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      refine ⟨b.e.symm (Pi.single i (Pi.single k (Pi.single j 1))), ?_, ?_⟩
      · intro l hl
        simp [show l ≠ i by rintro rfl; exact hl hi]
      · apply f.injective
        rw [hsingle, LinearEquiv.apply_symm_apply]
        have ht : (fun m => (((Pi.single j (1 : ℚ) : Fin (b.a i) → ℚ) m) : ℝ)) = Pi.single j 1 := by
          funext m
          by_cases h : m = j <;> simp [h]
        rw [ht]
    · have hz : f x i = 0 := hx i hi
      rw [hz]
      simp
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩ i hi
    change f x i = 0
    funext k j
    rw [hf, hx i hi]
    simp

end SpherePack.RationalDecomposition
