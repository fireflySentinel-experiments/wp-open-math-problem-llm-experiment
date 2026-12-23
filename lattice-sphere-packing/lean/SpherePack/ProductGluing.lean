module

public import SpherePack.ProductFiber
public import SpherePack.LatXAuxY

@[expose] public section

open Module MeasureTheory Real Submodule ZSpan
noncomputable section
namespace SpherePack.X.ProductData

open LatGen LatXAux.Y LatXAux.Fib Config SPX

variable {c : Config} {u : Finset (Fin c.n) → ℕ} (D : ProductData c u)

theorem triv_update (i : c.Comp) (j : Fin c.n) (ℓ : Line (c.p j) (c.k j)) :
    c.trivSet (Function.update i j (some ℓ)) = (c.trivSet i).erase j := by
  ext j'
  by_cases h : j' = j
  · subst h
    simp [Config.trivSet]
  · simp [Config.trivSet, h]

theorem cast_eq (i : c.Comp) (j : Fin c.n) (ℓ : Line (c.p j) (c.k j)) :
    u ((c.trivSet i).erase j) = D.mult (Function.update i j (some ℓ)) := by
  rw [mult, triv_update]

def piece (j : Fin c.n) (i : c.Comp) (hi : i j = none) :
    LocalLattice (c.p j) (c.k j) (u ((c.trivSet i).erase j)) (D.mult i) :=
  D.pieces j (c.trivSet i) (by simp [Config.trivSet, hi])

def sliceF (j : Fin c.n) (i : c.Comp) (σ : c.Pt) (x : c.E D.mult) :
    FibX (c.p j) (c.k j) (u ((c.trivSet i).erase j)) (D.mult i) → ℝ
  | Sum.inl y => x ⟨Function.update i j (some y.1),
      Fin.cast (D.cast_eq i j y.1) y.2.1, Function.update σ j y.2.2⟩
  | Sum.inr m => x ⟨i, m, σ⟩

def slice (j : Fin c.n) (i : c.Comp) (σ : c.Pt) :
    c.E D.mult →ₗ[ℝ] FibE (c.p j) (c.k j) (u ((c.trivSet i).erase j)) (D.mult i) where
  toFun x := WithLp.toLp 2 (D.sliceF j i σ x)
  map_add' x x' := by ext y; cases y <;> rfl
  map_smul' r x := by ext y; cases y <;> rfl

theorem slice_inl (j : Fin c.n) (i : c.Comp) (σ : c.Pt) (x : c.E D.mult)
    (ℓ : Line (c.p j) (c.k j)) (κ : Fin (u ((c.trivSet i).erase j))) (t : ZMod (c.p j)) :
    D.slice j i σ x (Sum.inl (ℓ, κ, t)) =
      x ⟨Function.update i j (some ℓ), Fin.cast (D.cast_eq i j ℓ) κ,
        Function.update σ j t⟩ := rfl

theorem slice_inr (j : Fin c.n) (i : c.Comp) (σ : c.Pt) (x : c.E D.mult)
    (m : Fin (D.mult i)) :
    D.slice j i σ x (Sum.inr m) = x ⟨i, m, σ⟩ := rfl

def Lj (j : Fin c.n) : Submodule ℤ (c.V D.mult) where
  carrier := {x | ∀ (i : c.Comp) (σ : c.Pt) (hi : i j = none),
    D.slice j i σ (x : c.E D.mult) ∈ (D.piece j i hi).lattice}
  add_mem' := by
    intro x y hx hy i σ hi
    simp only [Submodule.coe_add, map_add]
    exact add_mem (hx i σ hi) (hy i σ hi)
  zero_mem' := fun i σ hi => by simp only [Submodule.coe_zero, map_zero]; exact (D.piece j i hi).lattice.zero_mem
  smul_mem' := by
    intro n x hx i σ hi
    have : ((n • x : c.V D.mult) : c.E D.mult) = (n : ℝ) • (x : c.E D.mult) := by
      rw [Submodule.coe_smul_of_tower, Int.cast_smul_eq_zsmul]
    rw [this, map_smul]
    exact intsmul_mem _ (hx i σ hi) n

theorem slice_fibR (j : Fin c.n) (i : c.Comp) (σ : c.Pt)
    (x : c.V D.mult) (hx : x ∈ c.Zint D.mult) :
    D.slice j i σ x ∈ fibR (c.p j) (c.k j) (u ((c.trivSet i).erase j)) (D.mult i) := by
  refine ⟨fun ℓ κ => ?_, fun y => ?_⟩
  · simp only [slice_inl]
    exact ((mem_V c D.mult _).1 x.2 _ _ σ j).1 (by simp)
  · cases y <;> exact hx _

theorem Zint_le_Lj (j : Fin c.n) (x : c.V D.mult) (hx : x ∈ c.Zint D.mult) :
    ((c.p j ^ c.k j : ℕ) : ℝ) • x ∈ D.Lj j := by
  intro i σ hi
  rw [Submodule.coe_smul, map_smul, Nat.cast_pow]
  exact (D.piece j i hi).lower _ (D.slice_fibR j i σ x hx)

theorem Lj_le (j : Fin c.n) (x : c.V D.mult) (hx : x ∈ D.Lj j) :
    ((c.p j ^ c.k j : ℕ) : ℝ) • x ∈ c.Zint D.mult := by
  rintro ⟨i, κ, t⟩
  show ∃ m : ℤ, ((c.p j ^ c.k j : ℕ) : ℝ) * (x : c.E D.mult) ⟨i, κ, t⟩ = m
  rw [Nat.cast_pow]
  cases hij : i j with
  | none => exact ((D.piece j i hij).upper _ (hx i t hij)).2 (Sum.inr κ)
  | some ℓ =>
    let i' := Function.update i j none
    have hi' : i' j = none := by simp [i']
    have he : Function.update i' j (some ℓ) = i := by
      unfold i'
      rw [Function.update_idem]
      exact Function.update_eq_self_iff.2 hij.symm
    let κ' := Fin.cast ((D.cast_eq i' j ℓ).trans (congrArg D.mult he)).symm κ
    have h : D.slice j i' t x (Sum.inl (ℓ, κ', t j)) = (x : c.E D.mult) ⟨i, κ, t⟩ := by
      rw [slice_inl]
      refine congrArg (fun w : c.Index D.mult => (x : c.E D.mult) w) ?_
      rw [X_eq_iff]
      exact ⟨he, rfl, Function.update_eq_self j t⟩
    rw [← h]
    exact ((D.piece j i' hi').upper _ (hx i' t hi')).2 (Sum.inl (ℓ, κ', t j))

theorem slice_actE (j : Fin c.n) (i : c.Comp) (σ : c.Pt)
    (a : c.Grp)
    (x : c.E D.mult) :
    D.slice j i σ (c.actE D.mult a x) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (fibTransl (c.p j) (c.k j) _ _ (a j))
        (D.slice j i (σ - c.shift i a) x) := by
  ext y
  rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
  cases y with
  | inl y =>
    obtain ⟨ℓ, κ, s⟩ := y
    show D.slice j i σ (c.actE D.mult a x) (Sum.inl (ℓ, κ, s)) =
      D.slice j i (σ - c.shift i a) x (Sum.inl (ℓ, κ, s - lin ℓ (a j)))
    rw [slice_inl, slice_inl, actE_eval]
    refine congrArg (fun w : c.Index D.mult => x w) ?_
    dsimp only
    rw [X_eq_iff]
    refine ⟨rfl, rfl, ?_⟩
    funext j'
    by_cases h : j' = j
    · subst h
      simp [Config.shift]
    · simp [Function.update_of_ne h, Config.shift]
  | inr m =>
    show D.slice j i σ (c.actE D.mult a x) (Sum.inr m) =
      D.slice j i (σ - c.shift i a) x (Sum.inr m)
    rw [slice_inr, slice_inr, actE_eval]


theorem Lj_actV (j : Fin c.n) (a : Multiplicative c.Grp) (x : c.V D.mult) (hx : x ∈ D.Lj j) :
    c.actV D.mult a x ∈ D.Lj j := by
  intro i σ hi
  rw [actV_apply, slice_actE]
  exact (D.piece j i hi).invariant _ _ (hx i _ hi)

variable {D}

theorem Zint_actV (a : Multiplicative c.Grp) (x : c.V D.mult)
    (hx : x ∈ c.Zint D.mult) : c.actV D.mult a x ∈ c.Zint D.mult := by
  intro z
  rw [actV_apply, actE_eval]
  exact hx _

def qj (c : Config) (j : Fin c.n) : ℕ := c.p j ^ c.k j

variable (D)

def Λtot : Submodule ℤ (c.V D.mult) where
  carrier := {x | ((∏ j, qj c j : ℕ) : ℝ) • x ∈ c.Zint D.mult ∧
    ∀ j, ((∏ j' ∈ Finset.univ.erase j, qj c j' : ℕ) : ℝ) • x ∈ D.Lj j}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨by rw [smul_add]; exact add_mem hx1 hy1,
      fun j => by rw [smul_add]; exact add_mem (hx2 j) (hy2 j)⟩
  zero_mem' := ⟨by simp, fun j => by simp⟩
  smul_mem' := by
    rintro n x ⟨hx1, hx2⟩
    refine ⟨?_, fun j => ?_⟩
    · rw [smul_comm]; exact Submodule.smul_mem _ n hx1
    · rw [smul_comm]; exact Submodule.smul_mem _ n (hx2 j)

variable {D}

theorem qj_pos (c : Config) (j : Fin c.n) : 0 < qj c j := pow_pos (c.prime j).pos _

theorem Λtot_sandwich :
    (∀ x ∈ c.Zint D.mult, ((∏ j, qj c j : ℕ) : ℝ) • x ∈ Λtot D) ∧
      (∀ x ∈ Λtot D, ((∏ j, qj c j : ℕ) : ℝ) • x ∈ c.Zint D.mult) := by
  refine ⟨fun x hx => ⟨?_, fun j => ?_⟩, fun x hx => hx.1⟩
  · rw [smul_smul, ← Nat.cast_mul]; exact natsmul_mem _ hx _
  · have hQ : (∏ j', qj c j') = qj c j * ∏ j' ∈ Finset.univ.erase j, qj c j' :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    have : ((∏ j' ∈ Finset.univ.erase j, qj c j' : ℕ) : ℝ) • ((∏ j', qj c j' : ℕ) : ℝ) • x =
        (((∏ j' ∈ Finset.univ.erase j, qj c j') * (∏ j' ∈ Finset.univ.erase j, qj c j') : ℕ) : ℝ) •
          (((c.p j ^ c.k j : ℕ) : ℝ) • x) := by
      rw [hQ, smul_smul, smul_smul]; congr 1; unfold qj; push_cast; ring
    rw [this]
    exact natsmul_mem _ (D.Zint_le_Lj j x hx) _

theorem Λtot_lat : ∃ _ : DiscreteTopology (Λtot D), IsZLattice ℝ (Λtot D) := by
  obtain ⟨_, _⟩ := Zint_lat c D.mult
  exact sandwich _ _ _ (Finset.prod_pos fun j _ => qj_pos c j) Λtot_sandwich.1 Λtot_sandwich.2

theorem Λtot_actV (a : Multiplicative c.Grp) (x : c.V D.mult) (hx : x ∈ Λtot D) :
    c.actV D.mult a x ∈ Λtot D := by
  have hs : ∀ r : ℝ, r • c.actV D.mult a x = c.actV D.mult a (r • x) :=
    fun r => (map_smul (c.actV D.mult a) r x).symm
  refine ⟨?_, fun j => ?_⟩
  · rw [hs]; exact Zint_actV a _ hx.1
  · rw [hs]; exact D.Lj_actV j a _ (hx.2 j)

def scaleE (τ : (i : c.Comp) → Fin (D.mult i) → ℝ) : c.E D.mult →ₗ[ℝ] c.E D.mult where
  toFun F := WithLp.toLp 2 (fun z => τ z.1 z.2.1 * F z)
  map_add' F G := by ext z; simp [mul_add]
  map_smul' r F := by ext z; simp; ring

theorem scaleE_apply (τ : (i : c.Comp) → Fin (D.mult i) → ℝ) (F : c.E D.mult)
    (z : c.Index D.mult) : scaleE τ F z = τ z.1 z.2.1 * F z := rfl

theorem scaleE_mem (τ : (i : c.Comp) → Fin (D.mult i) → ℝ) (F : c.E D.mult)
    (hF : F ∈ c.V D.mult) : scaleE τ F ∈ c.V D.mult := by
  rw [mem_V] at hF ⊢
  intro i κ t j
  refine ⟨fun hj => ?_, fun hj s => ?_⟩
  · simp only [scaleE_apply]
    rw [← Finset.mul_sum, (hF i κ t j).1 hj, mul_zero]
  · simp only [scaleE_apply]
    rw [(hF i κ t j).2 hj s]

def scaleV (τ : (i : c.Comp) → Fin (D.mult i) → ℝ) (hτ : ∀ i κ, τ i κ ≠ 0) :
    c.V D.mult ≃ₗ[ℝ] c.V D.mult :=
  LinearEquiv.ofLinearMap ((scaleE τ).restrict fun F hF => scaleE_mem τ F hF)
    ((scaleE (fun i κ => (τ i κ)⁻¹)).restrict fun F hF => scaleE_mem _ F hF)
    (by ext x z; simp [LinearMap.restrict_apply, scaleE_apply, ← mul_assoc, mul_inv_cancel₀ (hτ _ _)])
    (by ext x z; simp [LinearMap.restrict_apply, scaleE_apply, ← mul_assoc, inv_mul_cancel₀ (hτ _ _)])

theorem scaleV_apply (τ : (i : c.Comp) → Fin (D.mult i) → ℝ) (hτ : ∀ i κ, τ i κ ≠ 0)
    (x : c.V D.mult) : ((scaleV τ hτ x : c.V D.mult) : c.E D.mult) = scaleE τ x := rfl

theorem scaleV_symm_apply (τ : (i : c.Comp) → Fin (D.mult i) → ℝ) (hτ : ∀ i κ, τ i κ ≠ 0)
    (x : c.V D.mult) : (((scaleV τ hτ).symm x : c.V D.mult) : c.E D.mult) =
      scaleE (fun i κ => (τ i κ)⁻¹) x := rfl

theorem scaleV_actV (τ : (i : c.Comp) → Fin (D.mult i) → ℝ) (hτ : ∀ i κ, τ i κ ≠ 0)
    (a : Multiplicative c.Grp) (x : c.V D.mult) :
    scaleV τ hτ (c.actV D.mult a x) = c.actV D.mult a (scaleV τ hτ x) := by
  apply Subtype.ext
  ext z
  rw [scaleV_apply, actV_apply, actV_apply, scaleE_apply, actE_eval, actE_eval, scaleV_apply,
    scaleE_apply]


theorem scaleV_mem_VS (τ : (i : c.Comp) → Fin (D.mult i) → ℝ) (hτ : ∀ i κ, τ i κ ≠ 0)
    (S : Finset c.Comp) (x : c.V D.mult) :
    scaleV τ hτ x ∈ c.VS D.mult S ↔ x ∈ c.VS D.mult S := by
  simp only [mem_VS, scaleV_apply, scaleE_apply, mul_eq_zero, hτ, false_or]

variable (D)

def GammaT (τ : (i : c.Comp) → Fin (D.mult i) → ℝ) (hτ : ∀ i κ, τ i κ ≠ 0) :
    Submodule ℤ (c.V D.mult) :=
  (Λtot D).map ((scaleV τ hτ).toLinearMap.restrictScalars ℤ)

variable {D}

theorem GammaT_eq (τ : (i : c.Comp) → Fin (D.mult i) → ℝ) (hτ : ∀ i κ, τ i κ ≠ 0) :
    GammaT D τ hτ = ZLattice.comap ℝ (Λtot D)
      (scaleV τ hτ).symm.toContinuousLinearEquiv.toLinearMap := by
  ext x
  rw [GammaT, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    show (scaleV τ hτ).symm (scaleV τ hτ y) ∈ Λtot D
    rwa [LinearEquiv.symm_apply_apply]
  · intro hx
    exact ⟨(scaleV τ hτ).symm x, hx, (scaleV τ hτ).apply_symm_apply x⟩

theorem GammaT_lat (τ : (i : c.Comp) → Fin (D.mult i) → ℝ) (hτ : ∀ i κ, τ i κ ≠ 0) :
    ∃ _ : DiscreteTopology (GammaT D τ hτ), IsZLattice ℝ (GammaT D τ hτ) := by
  obtain ⟨_, _⟩ := Λtot_lat (D := D)
  have := instIsZLatticeComap ℝ (Λtot D) (scaleV τ hτ).symm.toContinuousLinearEquiv
  exact zlat_of_eq (GammaT_eq τ hτ)

theorem GammaT_actV (τ : (i : c.Comp) → Fin (D.mult i) → ℝ) (hτ : ∀ i κ, τ i κ ≠ 0)
    (a : Multiplicative c.Grp) (x : c.V D.mult) (hx : x ∈ GammaT D τ hτ) :
    c.actV D.mult a x ∈ GammaT D τ hτ := by
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
  exact Submodule.mem_map.2 ⟨_, Λtot_actV a y hy, scaleV_actV τ hτ a y⟩

end SpherePack.X.ProductData
