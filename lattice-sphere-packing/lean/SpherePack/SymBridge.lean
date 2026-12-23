module

public import SpherePack.Rational
public import SpherePack.Deformations

@[expose] public section

open Module Matrix
noncomputable section
namespace SpherePack

variable {d : ℕ} {G : Type} [CommGroup G] [Fintype G]

theorem orthLin_norm (M : Matrix.orthogonalGroup (Fin d) ℝ) (x : RE d) :
    ‖Matrix.toEuclideanLin (M : Matrix (Fin d) (Fin d) ℝ) x‖ = ‖x‖ := by
  have hM : (M : Matrix (Fin d) (Fin d) ℝ)ᵀ * (M : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp M.2
    simpa [Matrix.star_eq_conjTranspose] using this
  have h : ‖Matrix.toEuclideanLin (M : Matrix (Fin d) (Fin d) ℝ) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have e : ∀ y : RE d, ∑ i, y i ^ 2 = (y.ofLp) ⬝ᵥ (y.ofLp) := by
      intro y
      simp [dotProduct, sq]
    rw [e, e]
    rw [Matrix.toLpLin_apply]
    show (M.1 *ᵥ x.ofLp) ⬝ᵥ (M.1 *ᵥ x.ofLp) = _
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hM,
      Matrix.one_mulVec]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def orthIso (M : Matrix.orthogonalGroup (Fin d) ℝ) : RE d ≃ₗᵢ[ℝ] RE d :=
  { toLinearEquiv := LinearEquiv.ofLinearMap
      (Matrix.toEuclideanLin (M : Matrix (Fin d) (Fin d) ℝ))
      (Matrix.toEuclideanLin ((M⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ))
      (by
        rw [← Matrix.toLpLin_mul_same, ← Submonoid.coe_mul, mul_inv_cancel]
        simp)
      (by
        rw [← Matrix.toLpLin_mul_same, ← Submonoid.coe_mul, inv_mul_cancel]
        simp)
    norm_map' := orthLin_norm M }

def actOf (A : G →* Matrix.orthogonalGroup (Fin d) ℝ) : G →* (RE d ≃ₗᵢ[ℝ] RE d) where
  toFun g := orthIso (A g)
  map_one' := by
    ext x
    simp [orthIso]
  map_mul' g h := by
    ext x
    simp [orthIso]

omit [Fintype G] in
theorem actOf_apply (A : G →* Matrix.orthogonalGroup (Fin d) ℝ) (g : G) (x : RE d) :
    actOf A g x = orthAct A g x := by
  rfl

omit [Fintype G] in
theorem actOf_injective (A : G →* Matrix.orthogonalGroup (Fin d) ℝ) (h : Function.Injective A) :
    Function.Injective (actOf A) := by
  intro g h' e
  apply h
  apply Subtype.ext
  apply Matrix.toEuclideanLin.injective
  ext x : 1
  have := congrArg (fun f : RE d ≃ₗᵢ[ℝ] RE d => f x) e
  simpa [actOf_apply, orthAct] using this

theorem trace_toEuclideanLin (X : Matrix (Fin d) (Fin d) ℝ) :
    LinearMap.trace ℝ (RE d) (Matrix.toEuclideanLin X) = X.trace := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis,
    LinearMap.toMatrix_toLin]

omit [Fintype G] in
theorem mem_Q0_iff (A : G →* Matrix.orthogonalGroup (Fin d) ℝ) (X : Matrix (Fin d) (Fin d) ℝ) :
    X ∈ Q0 A ↔ Matrix.toEuclideanLin X ∈ Blocks.commutingForms (actOf A) := by
  show (Xᵀ = X ∧ X.trace = 0 ∧ ∀ g, X * (A g : Matrix (Fin d) (Fin d) ℝ) =
    (A g : Matrix (Fin d) (Fin d) ℝ) * X) ↔ _
  show _ ↔ (Matrix.toEuclideanLin X).IsSymmetric ∧
    LinearMap.trace ℝ (RE d) (Matrix.toEuclideanLin X) = 0 ∧
    ∀ g x, Matrix.toEuclideanLin X (actOf A g x) = actOf A g (Matrix.toEuclideanLin X x)
  rw [trace_toEuclideanLin, Matrix.isSymmetric_toEuclideanLin_iff]
  have h1 : Xᵀ = X ↔ X.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  have h2 : ∀ g, X * (A g : Matrix (Fin d) (Fin d) ℝ) = (A g : Matrix (Fin d) (Fin d) ℝ) * X ↔
      ∀ x, Matrix.toEuclideanLin X (actOf A g x) = actOf A g (Matrix.toEuclideanLin X x) := by
    intro g
    rw [← Matrix.toEuclideanLin.injective.eq_iff, Matrix.toLpLin_mul_same,
      Matrix.toLpLin_mul_same, LinearMap.ext_iff]
    simp [actOf_apply, orthAct]
  rw [h1]
  simp only [h2]

omit [Fintype G] in
theorem finrank_Q0_eq (A : G →* Matrix.orthogonalGroup (Fin d) ℝ) :
    finrank ℝ (Q0 A) = finrank ℝ (Blocks.commutingForms (actOf A)) := by
  have hmap : (Q0 A).map (Matrix.toEuclideanLin : Matrix (Fin d) (Fin d) ℝ ≃ₗ[ℝ] _).toLinearMap =
      Blocks.commutingForms (actOf A) := by
    ext T
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact (mem_Q0_iff A X).mp hX
    · intro hT
      refine ⟨Matrix.toEuclideanLin.symm T, (mem_Q0_iff A _).mpr (by simpa using hT), by simp⟩
  rw [← hmap]
  exact (LinearEquiv.finrank_map_eq _ _).symm

end SpherePack
