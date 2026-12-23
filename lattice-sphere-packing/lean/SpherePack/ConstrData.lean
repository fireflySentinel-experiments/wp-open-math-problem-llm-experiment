module

public import Mathlib
public import SpherePack.Rational
public import SpherePack.RationalBlocks
public import SpherePack.ConstrTransport
public import SpherePack.ConstrBridge
public import SpherePack.BlockDilation

@[expose] public section

open Module MeasureTheory
noncomputable section
namespace SpherePack
namespace Bridge

def subIso {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (φ : V ≃ₗᵢ[ℝ] W) (P : Submodule ℝ V) (Q : Submodule ℝ W)
    (h : ∀ x, x ∈ Q ↔ φ.symm x ∈ P) : Q ≃ₗᵢ[ℝ] P where
  toFun x := ⟨φ.symm x, (h x).1 x.2⟩
  invFun y := ⟨φ y, (h _).2 (by simp)⟩
  map_add' x y := Subtype.ext (map_add φ.symm _ _)
  map_smul' c x := Subtype.ext (map_smul φ.symm _ _)
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)
  norm_map' x := by simp

lemma subIso_symm_coe {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (φ : V ≃ₗᵢ[ℝ] W) (P : Submodule ℝ V)
    (Q : Submodule ℝ W) (h : ∀ x, x ∈ Q ↔ φ.symm x ∈ P) (y : P) :
    (((subIso φ P Q h).symm y : Q) : W) = φ y := rfl

lemma covol_section_iso {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (φ : V ≃ₗᵢ[ℝ] W) (Γ : Submodule ℤ V) (Γ' : Submodule ℤ W)
    (hΓ : ∀ x, x ∈ Γ' ↔ φ.symm x ∈ Γ) (P : Submodule ℝ V) (Q : Submodule ℝ W)
    (h : ∀ x, x ∈ Q ↔ φ.symm x ∈ P)
    [DiscreteTopology (Γ'.comap (Q.subtype.restrictScalars ℤ))]
    [IsZLattice ℝ (Γ'.comap (Q.subtype.restrictScalars ℤ))] :
    ZLattice.covolume (Γ.comap (P.subtype.restrictScalars ℤ)) =
      ZLattice.covolume (Γ'.comap (Q.subtype.restrictScalars ℤ)) := by
  let T := subIso φ P Q h
  have hcomap : Γ.comap (P.subtype.restrictScalars ℤ) =
      ZLattice.comap ℝ (Γ'.comap (Q.subtype.restrictScalars ℤ)) T.symm.toContinuousLinearEquiv.toLinearMap := by
    ext y
    simp [ZLattice.comap, Submodule.mem_comap, T, subIso_symm_coe, hΓ]
  rw [hcomap]
  exact ZLattice.covolume_comap (Γ'.comap (Q.subtype.restrictScalars ℤ)) volume volume
    T.symm.measurePreserving

section RE
variable {d : ℕ} {G : Type} [CommGroup G] {ι : Type} [Fintype ι] [DecidableEq ι]
  {act : G →* (RE d ≃ₗᵢ[ℝ] RE d)} {Γ : Submodule ℤ (RE d)} (b : RationalBlocks act Γ ι)

omit [Fintype ι] in
instance sectionDiscrete [DiscreteTopology Γ] (S : Finset ι) :
    DiscreteTopology (Γ.comap ((b.part S).subtype.restrictScalars ℤ)) :=
  ZLattice.comap_discreteTopology ℝ Γ (e := (b.part S).subtype) continuous_subtype_val
    (b.part S).injective_subtype

lemma section_isZLattice [DiscreteTopology Γ] [IsZLattice ℝ Γ] (S : Finset ι) :
    IsZLattice ℝ (Γ.comap ((b.part S).subtype.restrictScalars ℤ)) := by
  refine ⟨?_⟩
  apply Submodule.map_injective_of_injective (b.part S).injective_subtype
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  · intro x hx
    have h1 := part_le_span b S hx
    refine Submodule.span_le.2 ?_ h1
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨i, hi, hzi⟩ := hz
    obtain ⟨n, hn, hnz⟩ := mem_ratSpan_iff.1 (blockQ_le b i hzi)
    have hzP : z ∈ b.part S := span_le_part b S (Submodule.subset_span (by
      simp only [Set.mem_iUnion]; exact ⟨i, hi, hzi⟩))
    have hnP : n • z ∈ b.part S := Submodule.smul_of_tower_mem _ n hzP
    have hmem : n • z ∈ (SetLike.coe (Submodule.span ℝ ((b.part S).subtype '' (Γ.comap ((b.part S).subtype.restrictScalars ℤ) : Set (b.part S))))) := by
      refine Submodule.subset_span ⟨⟨n • z, hnP⟩, hnz, rfl⟩
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have : z = (n : ℝ)⁻¹ • (n • z) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn', one_smul]
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ hmem

theorem dilate_step [DiscreteTopology Γ] [IsZLattice ℝ Γ] (c : ℝ) (hc : 0 < c) :
    ∃ (Λ : Submodule ℤ (RE d)) (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ)
      (b' : RationalBlocks act Λ ι),
      ZLattice.covolume Λ = c ^ d * ZLattice.covolume Γ ∧
      ∀ S : Finset ι, b'.part S = b.part S ∧
        sectionCovol Λ (b.part S) = c ^ finrank ℝ (b.part S) * sectionCovol Γ (b.part S) := by
  let e := (LinearEquiv.smulOfNeZero ℝ (RE d) c hc.ne').symm.toContinuousLinearEquiv
  let Λ := ZLattice.comap ℝ Γ e.toLinearMap
  have hΛ : ∀ x, x ∈ Λ ↔ (LinearEquiv.smulOfNeZero ℝ (RE d) c hc.ne').symm x ∈ Γ := fun x => Iff.rfl
  let b' := b.transport act Λ (LinearEquiv.smulOfNeZero ℝ (RE d) c hc.ne')
    (fun g x => by simp) hΛ
  have hp : ∀ S, b'.part S = b.part S := by
    intro S
    ext x
    show (LinearEquiv.smulOfNeZero ℝ (RE d) c hc.ne').symm x ∈ b.part S ↔ x ∈ b.part S
    rw [LinearEquiv.smulOfNeZero_symm_apply]
    exact Submodule.smul_mem_iff _ (inv_ne_zero hc.ne')
  refine ⟨Λ, inferInstance, inferInstance, b', ?_, fun S => ⟨hp S, ?_⟩⟩
  · have := Blocks.covolume_dilation Γ c hc
    rw [finrank_euclideanSpace_fin] at this
    exact this
  · have : IsZLattice ℝ (Γ.comap ((b.part S).subtype.restrictScalars ℤ)) := section_isZLattice b S
    have := Blocks.covolume_dilation (Γ.comap ((b.part S).subtype.restrictScalars ℤ)) c hc
    exact this
end RE

def conjAct {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {G : Type} [CommGroup G] (φ : V ≃ₗᵢ[ℝ] W)
    (act : G →* (V ≃ₗᵢ[ℝ] V)) : G →* (W ≃ₗᵢ[ℝ] W) where
  toFun g := (φ.symm.trans (act g)).trans φ
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp

lemma conjAct_apply {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {G : Type} [CommGroup G] (φ : V ≃ₗᵢ[ℝ] W)
    (act : G →* (V ≃ₗᵢ[ℝ] V)) (g : G) (x : W) : conjAct φ act g x = φ (act g (φ.symm x)) := rfl

theorem iso_step {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {d : ℕ} {G : Type} [CommGroup G] {ι : Type} [Fintype ι]
    [DecidableEq ι] (φ : V ≃ₗᵢ[ℝ] RE d) (act : G →* (V ≃ₗᵢ[ℝ] V)) (Γ : Submodule ℤ V)
    [DiscreteTopology Γ] [IsZLattice ℝ Γ] (b : RationalBlocks act Γ ι) :
    ∃ (Γ' : Submodule ℤ (RE d)) (_ : DiscreteTopology Γ') (_ : IsZLattice ℝ Γ')
      (b' : RationalBlocks (conjAct φ act) Γ' ι),
      (∀ x, x ∈ Γ' ↔ φ.symm x ∈ Γ) ∧ ZLattice.covolume Γ' = ZLattice.covolume Γ ∧
      (∀ S x, x ∈ b'.part S ↔ φ.symm x ∈ b.part S) := by
  let Γ' := ZLattice.comap ℝ Γ φ.symm.toContinuousLinearEquiv.toLinearMap
  have hΓ : ∀ x, x ∈ Γ' ↔ φ.symm x ∈ Γ := fun x => Iff.rfl
  refine ⟨Γ', inferInstance, inferInstance,
    b.transport (conjAct φ act) Γ' φ.toLinearEquiv
      (fun g x => by simp [conjAct_apply]) hΓ, hΓ, ?_, fun S x => Iff.rfl⟩
  exact ZLattice.covolume_comap Γ volume volume φ.symm.measurePreserving

def toOrth {d : ℕ} {G : Type} [Group G] (act : G →* (RE d ≃ₗᵢ[ℝ] RE d)) :
    G →* Matrix.orthogonalGroup (Fin d) ℝ where
  toFun g := ⟨LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (act g).toLinearEquiv.toLinearMap,
    (act g).toMatrix_mem_unitaryGroup (EuclideanSpace.basisFun (Fin d) ℝ)
      (EuclideanSpace.basisFun (Fin d) ℝ)⟩
  map_one' := by
    apply Subtype.ext
    have : (1 : RE d ≃ₗᵢ[ℝ] RE d).toLinearEquiv.toLinearMap = LinearMap.id := rfl
    simp only [map_one, this]
    exact LinearMap.toMatrix_id _
  map_mul' g h := by
    apply Subtype.ext
    have : (act (g * h)).toLinearEquiv.toLinearMap =
        (act g).toLinearEquiv.toLinearMap ∘ₗ (act h).toLinearEquiv.toLinearMap := by
      rw [map_mul]; rfl
    simp only [this]
    exact LinearMap.toMatrix_comp _ _ _ _ _

lemma orthAct_toOrth {d : ℕ} {G : Type} [Group G] (act : G →* (RE d ≃ₗᵢ[ℝ] RE d)) (g : G)
    (x : RE d) : orthAct (toOrth act) g x = act g x := by
  unfold orthAct toOrth
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
  rfl

lemma toOrth_injective {d : ℕ} {G : Type} [Group G] (act : G →* (RE d ≃ₗᵢ[ℝ] RE d))
    (hinj : Function.Injective act) : Function.Injective (toOrth act) := by
  intro g h hgh
  apply hinj
  refine LinearIsometryEquiv.ext fun x => ?_
  rw [← orthAct_toOrth act g x, ← orthAct_toOrth act h x]
  simp only [orthAct, hgh]

def NIg {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {G : Type} [CommGroup G]
    {ι : Type} [DecidableEq ι] {act : G →* (V ≃ₗᵢ[ℝ] V)} {Γ : Submodule ℤ V}
    (b : RationalBlocks act Γ ι) : Prop :=
  ∀ i j : ι, i ≠ j → ∃ g : G,
    ((∀ x ∈ b.part {i}, act g x = x) ∧ ∃ x ∈ b.part {j}, act g x ≠ x) ∨
    ((∀ x ∈ b.part {j}, act g x = x) ∧ ∃ x ∈ b.part {i}, act g x ≠ x)

theorem bridge_main {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {G : Type} [CommGroup G] {ι : Type} [Fintype ι]
    [DecidableEq ι] {d : ℕ} (hd : 0 < d) (hdim : finrank ℝ V = d) (act : G →* (V ≃ₗᵢ[ℝ] V))
    (Γ : Submodule ℤ V) [DiscreteTopology Γ] [IsZLattice ℝ Γ] (b : RationalBlocks act Γ ι)
    (hNI : NIg b) (hinj : Function.Injective act) (K : ℝ) (hK : 0 < K)
    (hcov : ZLattice.covolume Γ = K) (τ : ℝ) (i₀ : ι)
    (htriv : ∀ g, ∀ x ∈ b.part {i₀}, act g x = x)
    (hcrit : ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ →
      (finrank ℝ (b.part S) : ℝ) * Real.log ((d : ℝ) / finrank ℝ (b.part S)) +
        τ * min (S.card : ℝ) ((Sᶜ.card : ℕ) : ℝ) ≤
        2 * Real.log (b.vol S) - 2 * (finrank ℝ (b.part S) / d : ℝ) * Real.log K) :
    ∃ (A : G →* Matrix.orthogonalGroup (Fin d) ℝ) (Λ : Submodule ℤ (RE d)),
      (∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ ∧ ZLattice.covolume Λ = 1) ∧
      Function.Injective A ∧ PreservesLattice A Λ ∧ MultiplicityAtLeastTwo A Λ ∧
      SectionCriterion A Λ τ ∧ finrank ℝ (b.part {i₀}) ≤ finrank ℝ (fixedSpace A) := by
  classical
  let φ : V ≃ₗᵢ[ℝ] RE d := ((stdOrthonormalBasis ℝ V).reindex (finCongr hdim)).repr
  obtain ⟨Γ', h1, h2, b', hΓ', hcov', hpart'⟩ := iso_step φ act Γ b
  have := h1
  have := h2
  let c : ℝ := K ^ (-(1 / (d : ℝ)))
  have hc : 0 < c := Real.rpow_pos_of_pos hK _
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hcd : c ^ d * K = 1 := by
    calc c ^ d * K = K ^ (-(1 / (d : ℝ)) * d) * K := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hK.le]
      _ = 1 := by
          rw [neg_mul, one_div, inv_mul_cancel₀ hd0, Real.rpow_neg_one, inv_mul_cancel₀ hK.ne']
  obtain ⟨Λ, h3, h4, b'', hcovΛ, hsec⟩ := dilate_step b' c hc
  have := h3
  have := h4
  have hcovΛ' : ZLattice.covolume Λ = 1 := by rw [hcovΛ, hcov', hcov, hcd]
  have hA := orthAct_toOrth (conjAct φ act)
  have hpartΛ : ∀ S x, x ∈ b''.part S ↔ φ.symm x ∈ b.part S := fun S x => by
    rw [(hsec S).1]
    exact hpart' S x
  have hNI'' : NI b'' := by
    intro i j hij
    obtain ⟨g, hg⟩ := hNI i j hij
    refine ⟨g, ?_⟩
    rcases hg with ⟨h1, x0, hx0, h2⟩ | ⟨h1, x0, hx0, h2⟩
    · left
      refine ⟨fun x hx => ?_, φ x0, ?_, ?_⟩
      · have := h1 _ ((hpartΛ {i} x).1 hx)
        rw [conjAct_apply, this]
        simp
      · rw [hpartΛ]
        simpa using hx0
      · rw [conjAct_apply]
        simpa using h2
    · right
      refine ⟨fun x hx => ?_, φ x0, ?_, ?_⟩
      · have := h1 _ ((hpartΛ {j} x).1 hx)
        rw [conjAct_apply, this]
        simp
      · rw [hpartΛ]
        simpa using hx0
      · rw [conjAct_apply]
        simpa using h2
  have hfr : ∀ S, finrank ℝ (b''.part S) = finrank ℝ (b.part S) := by
    intro S
    rw [(hsec S).1]
    exact (subIso φ (b.part S) (b'.part S) (hpart' S)).toLinearEquiv.finrank_eq
  have hvol : ∀ S, sectionCovol Γ' (b'.part S) = b.vol S := by
    intro S
    have := section_isZLattice b' S
    exact (covol_section_iso φ Γ Γ' hΓ' (b.part S) (b'.part S) (hpart' S)).symm
  have hvolpos : ∀ S, 0 < b.vol S := by
    intro S
    rw [← hvol S]
    have := section_isZLattice b' S
    exact ZLattice.covolume_pos _ _
  have hΛsec : ∀ S, sectionCovol Λ (b''.part S) = c ^ finrank ℝ (b.part S) * b.vol S := by
    intro S
    rw [(hsec S).1, (hsec S).2, hvol S]
    rw [← hfr S, (hsec S).1]
  refine ⟨toOrth (conjAct φ act), Λ, ⟨inferInstance, inferInstance, hcovΛ'⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine toOrth_injective _ ?_
    intro g h hgh
    apply hinj
    refine LinearIsometryEquiv.ext fun x => ?_
    have := congrArg (fun f => f (φ x)) hgh
    simpa [conjAct_apply] using this
  · intro g x hx
    rw [hA]
    exact b''.invariant g x hx
  · exact multiplicity_two b'' _ hA hNI''
  · refine sectionCriterion_of b'' _ hA hNI'' τ ?_
    intro S hne hproper
    have h := hcrit S hne hproper
    rw [hfr S, hΛsec S, Real.log_mul (pow_pos hc _).ne' (hvolpos S).ne', Real.log_pow]
    have hlogc : Real.log c = -(1 / (d : ℝ)) * Real.log K := Real.log_rpow hK _
    rw [hlogc, ← Finset.compl_eq_univ_sdiff]
    have e : (finrank ℝ (b.part S) : ℝ) * (-(1 / (d : ℝ)) * Real.log K) =
        - ((finrank ℝ (b.part S) : ℝ) / d * Real.log K) := by ring
    linarith [h, e]
  · have hle : b''.part {i₀} ≤ fixedSpace (toOrth (conjAct φ act)) := by
      intro x hx
      unfold fixedSpace
      rw [Submodule.mem_iInf]
      intro g
      rw [LinearMap.mem_ker, LinearMap.sub_apply, hA, sub_eq_zero]
      have := htriv g _ ((hpartΛ {i₀} x).1 hx)
      rw [conjAct_apply, this]
      simp
    calc finrank ℝ (b.part {i₀}) = finrank ℝ (b''.part {i₀}) := (hfr _).symm
      _ ≤ _ := Submodule.finrank_mono hle

end Bridge
end SpherePack
