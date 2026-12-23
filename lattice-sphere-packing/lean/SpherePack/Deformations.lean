module

public import SpherePack.Blocks

@[expose] public section

open Module
noncomputable section
namespace SpherePack.Blocks

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {G : Type} [CommGroup G]

def commutingForms (act : G →* (V ≃ₗᵢ[ℝ] V)) : Submodule ℝ (V →ₗ[ℝ] V) where
  carrier := {T | T.IsSymmetric ∧ LinearMap.trace ℝ V T = 0 ∧ ∀ g x, T (act g x) = act g (T x)}
  add_mem' := by
    rintro S T ⟨hS, hs, hsc⟩ ⟨hT, ht, htc⟩
    exact ⟨hS.add hT, by simp [hs, ht], fun g x => by simp [hsc, htc]⟩
  zero_mem' := ⟨LinearMap.IsSymmetric.zero, by simp, fun g x => by simp⟩
  smul_mem' := by
    rintro c T ⟨hT, ht, htc⟩
    exact ⟨hT.smul (by simp), by simp [ht], fun g x => by simp [htc]⟩

theorem orthonormal_deformations [FiniteDimensional ℝ V] (act : G →* (V ≃ₗᵢ[ℝ] V)) :
    ∃ H : Fin (finrank ℝ (commutingForms act)) → V →ₗ[ℝ] V, IsDeformFamily H ∧
      ∀ k (g : G) v, H k (act g v) = act g (H k v) := by
  let u := stdOrthonormalBasis ℝ V
  let F : commutingForms act →ₗ[ℝ] PiLp 2 (fun _ : Fin (finrank ℝ V) => V) :=
    { toFun := fun T => WithLp.toLp 2 fun i => T.val (u i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective F := by
    intro S T h
    apply Subtype.ext
    apply u.toBasis.ext
    intro i
    exact congrArg (fun y => y.ofLp i) h
  let e := LinearEquiv.ofInjective F hinj
  let w := (stdOrthonormalBasis ℝ F.range).reindex (finCongr e.finrank_eq.symm)
  let H := fun i => e.symm (w i)
  refine ⟨fun i => (H i).val, ⟨fun i => (H i).property.1, fun i => (H i).property.2.1, ?_⟩,
    fun i => (H i).property.2.2⟩
  intro k l
  have hw (i) : F (H i) = (w i).val := LinearEquiv.ofInjective_symm_apply F (w i)
  rw [← w.inner_eq_ite, Submodule.coe_inner, ← hw, ← hw, PiLp.inner_apply,
    LinearMap.trace_eq_sum_inner _ u]
  exact Finset.sum_congr rfl fun i _ => ((H k).property.1 (u i) ((H l).val (u i))).symm

end SpherePack.Blocks
