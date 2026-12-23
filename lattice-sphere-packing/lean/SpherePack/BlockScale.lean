module

public import SpherePack.Blocks

@[expose] public section

open Module Filter Topology
noncomputable section
namespace SpherePack.Blocks

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Type} [CommGroup G] {ι : Type} {act : G →* (V ≃ₗᵢ[ℝ] V)} {Γ : Submodule ℤ V}
  (b : Blocks act Γ ι)

private def partCoord (S : Finset ι) :
    b.part S ≃ₗ[ℝ] ((i : S) → Fin (b.r i) → Fin (b.a i) → ℝ) := by
  classical
  refine
    { toFun := fun x i => b.e x i
      invFun := fun y =>
        ⟨b.e.symm (fun i => if h : i ∈ S then y ⟨i, h⟩ else 0), by
          intro i hi
          simp [hi]⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_
      map_smul' := ?_ }
  · intro x y
    funext i
    simp
  · intro c x
    funext i
    simp
  · intro x
    apply Subtype.ext
    apply b.e.injective
    rw [LinearEquiv.apply_symm_apply]
    funext i
    split_ifs with hi
    · rfl
    · exact (x.property i hi).symm
  · intro y
    funext i
    simp [i.property]

variable {κ W : Type} [AddCommGroup W] [Module ℝ W]
  (j : κ → ι) (e : W ≃ₗ[ℝ] ((i : κ) → Fin (b.r (j i)) → Fin (b.a (j i)) → ℝ))

private def scaleIn (p : ℕ) : W ≃ₗ[ℝ] W :=
  e.trans ((LinearEquiv.piCongrRight fun i =>
    LinearEquiv.smulOfUnit (Units.mk0 (b.lam (max p 1) (j i))
      (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < max p 1 by omega)) _).ne')).trans e.symm)

private theorem scaleIn_apply (p : ℕ) (x : W) (i : κ) :
    e (b.scaleIn j e p x) i = b.lam (max p 1) (j i) • e x i := by
  simp only [scaleIn, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.piCongrRight_apply]
  rfl

private theorem scaleIn_det [Fintype κ] (p : ℕ) (hp : 0 < p) :
    |LinearMap.det (b.scaleIn j e p).toLinearMap| = (p : ℝ)⁻¹ ^ Fintype.card κ := by
  let I := Σ i : κ, Fin (b.r (j i)) × Fin (b.a (j i))
  let L : W ≃ₗ[ℝ] (I → ℝ) := e.trans
    { toFun := fun y t => y t.1 t.2.1 t.2.2
      invFun := fun y i k a => y ⟨i, k, a⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let d : I → ℝ →ₗ[ℝ] ℝ := fun t => LinearMap.mulLeft ℝ (b.lam p (j t.1))
  have hdiag : L.toLinearMap ∘ₗ (b.scaleIn j e p).toLinearMap ∘ₗ L.symm.toLinearMap =
      LinearMap.pi (fun t => (d t).comp (LinearMap.proj t)) := by
    apply LinearMap.ext
    intro x
    funext t
    change e (b.scaleIn j e p (L.symm x)) t.1 t.2.1 t.2.2 = b.lam p (j t.1) * x t
    rw [scaleIn_apply, Nat.max_eq_left hp]
    change b.lam p (j t.1) * L (L.symm x) t = _
    rw [LinearEquiv.apply_symm_apply]
  rw [← LinearMap.det_conj _ L, hdiag, LinearMap.det_pi]
  simp only [d, LinearMap.det_mulLeft]
  rw [Fintype.prod_sigma]
  have hpow (i : ι) : b.lam p i ^ (b.r i * b.a i) = (p : ℝ)⁻¹ := by
    have ha : 0 < b.a i := b.apos i
    have hr : 0 < b.r i := lt_of_lt_of_le (by decide) (b.mult i)
    rw [lam, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), Nat.cast_mul, mul_comm (b.r i : ℝ),
      div_mul_cancel₀ _ (by positivity), Real.rpow_neg_one]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hpow]
  exact abs_of_nonneg (by positivity)

theorem scaling [Fintype ι] [FiniteDimensional ℝ V] :
    ∃ f : ℕ → V ≃ₗ[ℝ] V, ∃ F : (S : Finset ι) → ℕ → b.part S ≃ₗ[ℝ] b.part S,
    (∀ p : ℕ, 0 < p → ∀ x i, b.e (f p x) i = b.lam p i • b.e x i) ∧
    (∀ S p, ∀ x : b.part S, (F S p x : V) = f p x) ∧
    (∀ p : ℕ, 0 < p → |LinearMap.det (f p).toLinearMap| = (p : ℝ)⁻¹ ^ Fintype.card ι) ∧
    (∀ S (p : ℕ), 0 < p → |LinearMap.det (F S p).toLinearMap| = (p : ℝ)⁻¹ ^ S.card) ∧
    (∀ x, Tendsto (fun p => f p x) atTop (𝓝 0)) := by
  let f := b.scaleIn id b.e
  let F := fun S : Finset ι => b.scaleIn (fun i : S => i.val) (b.partCoord S)
  have hf (p : ℕ) (x : V) (i : ι) : b.e (f p x) i = b.lam (max p 1) i • b.e x i :=
    b.scaleIn_apply id b.e p x i
  refine ⟨f, F, ?_, ?_, b.scaleIn_det id b.e, ?_, ?_⟩
  · intro p hp x i
    rw [hf, Nat.max_eq_left hp]
  · intro S p x
    apply b.e.injective
    funext i
    rw [hf]
    by_cases hi : i ∈ S
    · exact b.scaleIn_apply (fun i : S => i.val) (b.partCoord S) p x ⟨i, hi⟩
    · rw [(F S p x).property i hi, x.property i hi, smul_zero]
  · intro S p hp
    simpa only [Fintype.card_coe] using
      b.scaleIn_det (fun i : S => i.val) (b.partCoord S) p hp
  · intro x
    have h : Tendsto (fun p => b.e (f p x)) atTop (𝓝 0) := by
      apply tendsto_pi_nhds.mpr
      intro i
      have ha : 0 < b.a i := b.apos i
      have hr : 0 < b.r i := lt_of_lt_of_le (by decide) (b.mult i)
      have ht : Tendsto (fun p : ℕ => b.lam p i) atTop (𝓝 0) := by
        simp only [lam, neg_div]
        exact (tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
      have h' := ht.smul_const (b.e x i)
      rw [zero_smul] at h'
      refine h'.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with p hp
      rw [hf, Nat.max_eq_left hp]
    simpa only [Function.comp_def, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, map_zero] using
      (b.e.symm.toLinearMap.continuous_of_finiteDimensional.tendsto 0).comp h

end SpherePack.Blocks
