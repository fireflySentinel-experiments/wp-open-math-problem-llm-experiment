module

public import SpherePack.Blocks

@[expose] public section

open Module Matrix
noncomputable section
namespace SpherePack.Blocks

variable {G : Type} [CommGroup G] [Fintype G]

private theorem common_eigenvector {p : ℕ} [Fact p.Prime] (hp : Fintype.card G ∣ p - 1)
    {E : Type} [AddCommGroup E] [Module (ZMod p) E] [FiniteDimensional (ZMod p) E]
    [Nontrivial E] (T : G →* Module.End (ZMod p) E) (s : Finset G) :
    ∃ w : E, w ≠ 0 ∧ ∀ g ∈ s, ∃ c : ZMod p, T g w = c • w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    exact ⟨w, hw, by simp⟩
  | @insert g s _ ih =>
    obtain ⟨v, hv, hs⟩ := ih
    choose χ hχ using fun h : s => hs h h.property
    let W := ⨅ h : s, Module.End.eigenspace (T h) (χ h)
    have mem (x : E) : x ∈ W ↔ ∀ h : s, T h x = χ h • x := by
      simp only [W, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
    let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr
      ((Submodule.ne_bot_iff W).mpr ⟨v, (mem v).mpr hχ, hv⟩)
    have inv : ∀ x ∈ W, T g x ∈ W := by
      intro x hx
      refine (mem _).mpr fun h => ?_
      rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply,
        (mem x).mp hx h, map_smul]
    let f : Module.End (ZMod p) W := (T g).restrict inv
    have hpow : T g ^ p = T g := by
      obtain ⟨k, hk⟩ := hp
      have h : p = Fintype.card G * k + 1 := by
        rw [← hk, Nat.sub_add_cancel (Fact.out : p.Prime).pos]
      rw [← map_pow]
      exact congrArg T (show g ^ p = g by rw [h, pow_succ, pow_mul, pow_card_eq_one, one_pow, one_mul])
    have hf : f ^ p = f := by
      dsimp only [f]
      rw [Module.End.pow_restrict]
      exact LinearMap.ext fun x => Subtype.ext (congrArg (fun t : Module.End (ZMod p) E => t x) hpow)
    have split : (minpoly (ZMod p) f).Splits := by
      apply (GaloisField.splits_zmod_X_pow_sub_X p).of_dvd
        (FiniteField.X_pow_card_sub_X_ne_zero (ZMod p) (Fact.out : p.Prime).one_lt)
      apply minpoly.dvd
      simp [hf]
    obtain ⟨c, hc⟩ := split.exists_eval_eq_zero
      (minpoly.degree_pos (Algebra.IsIntegral.isIntegral f)).ne'
    obtain ⟨w, hw⟩ := (Module.End.hasEigenvalue_of_isRoot (f := f) (μ := c) hc).exists_hasEigenvector
    refine ⟨w, fun h => hw.2 (Submodule.coe_eq_zero.mp h), fun h hh => ?_⟩
    rcases Finset.mem_insert.mp hh with rfl | hh
    · exact ⟨c, congrArg Subtype.val hw.apply_eq_smul⟩
    · exact ⟨χ ⟨h, hh⟩, (mem w).mp w.property ⟨h, hh⟩⟩

theorem eigen_mod {a : ℕ} (ha : 0 < a) (A : G →* Matrix (Fin a) (Fin a) ℤ)
    (p : ℕ) [Fact p.Prime] (hp : Fintype.card G ∣ p - 1) :
    ∃ w : Fin a → ZMod p, w ≠ 0 ∧ ∀ g : G, ∃ c : ZMod p, ∀ x : Fin a → ℤ,
      (∑ j, w j * (((A g *ᵥ x) j : ℤ) : ZMod p)) = c * ∑ j, w j * (x j : ZMod p) := by
  let : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  let ι := Int.castRingHom (ZMod p)
  let B : G →* Matrix (Fin a) (Fin a) (ZMod p) := ι.mapMatrix.toMonoidHom.comp A
  let T : G →* Module.End (ZMod p) (Fin a → ZMod p) :=
    { toFun := fun g => (B g).vecMulLinear
      map_one' := by
        refine LinearMap.ext fun w => ?_
        change w ᵥ* B 1 = w
        rw [map_one, vecMul_one]
      map_mul' := by
        intro g h
        refine LinearMap.ext fun w => ?_
        change w ᵥ* B (g * h) = w ᵥ* B h ᵥ* B g
        rw [mul_comm g h, map_mul, vecMul_vecMul] }
  obtain ⟨w, hw, he⟩ := common_eigenvector hp T Finset.univ
  refine ⟨w, hw, fun g => ?_⟩
  obtain ⟨c, hc⟩ := he g (Finset.mem_univ _)
  change w ᵥ* (A g).map ι = c • w at hc
  refine ⟨c, fun x => ?_⟩
  change w ⬝ᵥ (ι ∘ (A g *ᵥ x)) = c * (w ⬝ᵥ (ι ∘ x))
  have hx : ι ∘ (A g *ᵥ x) = (A g).map ι *ᵥ (ι ∘ x) := funext (ι.map_mulVec (A g) x)
  rw [hx, dotProduct_mulVec, hc, smul_dotProduct, smul_eq_mul]

end SpherePack.Blocks
