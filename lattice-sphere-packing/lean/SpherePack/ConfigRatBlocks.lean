module

public import SpherePack.AvgScaleX
public import SpherePack.CommX
public import SpherePack.RationalBlocks

@[expose] public section

open Module
noncomputable section
namespace SpherePack.X.Config
open AvgAux

private lemma real_independent {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
    (f : ι → τ → ℤ) (z : τ → ℂ)
    (h : LinearIndependent ℚ (fun i => ∑ t, (f i t : ℂ) * z t)) :
    LinearIndependent ℝ (fun i t => (f i t : ℝ)) := by
  obtain ⟨L, hL⟩ := h.repr.exists_extend
  have hδ (i j : ι) : ∑ t, (f i t : ℝ) * (L (z t) j : ℝ) = if i = j then 1 else 0 := by
    have h1 : L (∑ t, (f i t : ℂ) * z t) = Finsupp.single i 1 := by
      let v : Submodule.span ℚ (Set.range fun k => ∑ t, (f k t : ℂ) * z t) :=
        ⟨_, Submodule.subset_span (Set.mem_range_self i)⟩
      exact (LinearMap.congr_fun hL v).trans (h.repr_eq_single i v rfl)
    simp_rw [← zsmul_eq_mul, map_sum, map_zsmul] at h1
    have h2 := congrArg (fun v : ι →₀ ℚ => v j) h1
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, zsmul_eq_mul, Finsupp.single_apply] at h2
    by_cases he : i = j <;> simpa [he] using congrArg (fun x : ℚ => (x : ℝ)) h2
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hz (t : τ) : ∑ i, g i * (f i t : ℝ) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hg t
  calc g j
      = ∑ i, g i * (∑ t, (f i t : ℝ) * (L (z t) j : ℝ)) := by simp [hδ]
    _ = ∑ t, (∑ i, g i * (f i t : ℝ)) * (L (z t) j : ℝ) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = 0 := by simp [hz]

variable (c : Config)

private lemma shift_one (i : c.Comp) :
    ∃ a : c.Grp, ∀ j ∈ ntr c i, c.shift i a j = 1 := by
  have H (j : Fin c.n) : ∃ v : Fin (c.k j) → ZMod (c.p j),
      ∀ ℓ, i j = some ℓ → lin ℓ v = 1 := by
    cases h : i j with
    | none => exact ⟨0, fun ℓ hℓ => by contradiction⟩
    | some ℓ =>
      obtain ⟨k, hk, _⟩ := ℓ.2
      refine ⟨Pi.single k 1, ?_⟩
      intro ℓ' hℓ'
      cases hℓ'
      simp [lin, Pi.single_apply, hk]
  choose a ha using H
  refine ⟨a, fun j hj => ?_⟩
  unfold shift
  cases h : i j with
  | none => exact False.elim (((mem_ntr c i j).1 hj) h)
  | some ℓ => exact ha j ℓ h

private lemma iota_coprime (J : Finset (Fin c.n)) (u : c.Pt) (hu : ∀ j ∈ J, u j = 1) :
    (AvgNT.iota c.p J u).Coprime (AvgNT.mJ c.p J) := by
  unfold AvgNT.mJ
  rw [Nat.coprime_prod_right_iff]
  intro j hj
  apply Nat.Coprime.symm
  rw [(c.prime j).coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff]
  unfold AvgNT.iota
  rw [Nat.cast_sum, ← Finset.add_sum_erase J _ hj]
  rw [Finset.sum_eq_zero (fun j' hj' => ?_), add_zero]
  · rw [Nat.cast_mul, ZMod.natCast_zmod_val, hu j hj, mul_one, AvgNT.mJ_div c.p J hj,
      Nat.cast_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j' hj' h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := (Nat.prime_dvd_prime_iff_eq (c.prime j) (c.prime j')).1 h0
    exact Finset.ne_of_mem_erase hj' (c.inj this).symm
  · have : c.p j ∣ AvgNT.mJ c.p J / c.p j' := by
      rw [AvgNT.mJ_div c.p J (Finset.mem_of_mem_erase hj')]
      exact Finset.dvd_prod_of_mem c.p (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hj').symm, hj⟩)
    rw [Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).2 this, zero_mul]

private lemma integral_orbit (i : c.Comp) (f : c.Pt → ℤ)
    (hf : (fun t => (f t : ℝ)) ∈ c.Wc i) (h0 : f ≠ 0) :
    ∃ a : Fin (c.adim i) → Multiplicative c.Grp, LinearIndependent ℝ
      (fun k t => (f (t - c.shift i (a k).toAdd) : ℝ)) := by
  let J := ntr c i
  let m := AvgNT.mJ c.p J
  have hm : 0 < m := AvgNT.mJ_pos c.p J
  let μ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hμ : IsPrimitiveRoot μ m := Complex.isPrimitiveRoot_exp m hm.ne'
  let α := ∑ t, (f t : ℂ) * μ ^ AvgNT.iota c.p J t
  have hα : α ≠ 0 := by
    intro hα
    apply h0
    refine AvgNT.eq_zero_of_sum_eq_zero c.p c.inj J f ?_ ?_ hμ hα
    · intro t j hj
      have h := (hf t j).1 ((mem_ntr c i j).1 hj)
      change ∑ s, (f (Function.update t j s) : ℝ) = 0 at h
      exact_mod_cast h
    · intro t j hj s
      have h := (hf t j).2 (by by_contra h; exact hj ((mem_ntr c i j).2 h)) s
      change (f (Function.update t j s) : ℝ) = (f t : ℝ) at h
      exact_mod_cast h
  obtain ⟨g, hg⟩ := c.shift_one i
  let ζ := μ ^ AvgNT.iota c.p J (c.shift i g)
  have hζ : IsPrimitiveRoot ζ m := hμ.pow_of_coprime _ (c.iota_coprime J _ hg)
  have hdeg : (minpoly ℚ ζ).natDegree = c.adim i := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ hm, Polynomial.natDegree_cyclotomic,
      AvgNT.totient_mJ c.p c.inj]
    rfl
  have hpow : LinearIndependent ℚ (fun k : Fin (c.adim i) => ζ ^ k.val) := by
    rw [← hdeg]
    exact linearIndependent_pow ζ
  have hζk (k : ℕ) : μ ^ AvgNT.iota c.p J (c.shift i (k • g)) = ζ ^ k := by
    induction k with
    | zero => simp [AvgNT.iota, shift_zero]
    | succ k ih =>
      rw [succ_nsmul, shift_add, AvgNT.pow_iota_add c.p J hμ.pow_eq_one, ih, pow_succ]
  let a := fun k : Fin (c.adim i) => Multiplicative.ofAdd (k.val • g)
  refine ⟨a, real_independent (fun k t => f (t - c.shift i (a k).toAdd))
    (fun t => μ ^ AvgNT.iota c.p J t / α) ?_⟩
  have hfourier (k : Fin (c.adim i)) :
      (∑ t, (f (t - c.shift i (a k).toAdd) : ℂ) * (μ ^ AvgNT.iota c.p J t / α)) = ζ ^ k.val := by
    rw [← Equiv.sum_comp (Equiv.addRight (c.shift i (a k).toAdd))]
    simp only [Equiv.coe_addRight, add_sub_cancel_right, AvgNT.pow_iota_add c.p J hμ.pow_eq_one,
      ← mul_div_assoc, ← mul_assoc, ← Finset.sum_div, ← Finset.sum_mul]
    change α * μ ^ AvgNT.iota c.p J (c.shift i (k.val • g)) / α = _
    rw [hζk, mul_div_cancel_left₀ _ hα]
  simp_rw [hfourier]
  exact hpow

private def coordW (i : c.Comp) : c.Wc i ≃ₗ[ℝ] (Fin (c.adim i) → ℝ) :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [Dim.finrank_W, finrank_pi, Fintype.card_fin, adim, Finset.prod_filter]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h : i j = none <;> simp [h])

private def translateW (i : c.Comp) (a : c.Grp) : Module.End ℝ (c.Wc i) where
  toFun f := ⟨fun t => f.1 (t - c.shift i a), by
    intro t j
    have key (s : ZMod (c.p j)) : Function.update t j s - c.shift i a =
        Function.update (t - c.shift i a) j (s - c.shift i a j) := by
      funext j'
      by_cases h : j' = j
      · subst h; simp
      · simp [Function.update_of_ne h]
    simp only [key]
    refine ⟨fun h => ?_, fun h s => ?_⟩
    · rw [← (f.2 (t - c.shift i a) j).1 h]
      exact Fintype.sum_equiv (Equiv.subRight (c.shift i a j)) _ _ (fun s => rfl)
    · exact (f.2 (t - c.shift i a) j).2 h _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def blockAction (i : c.Comp) :
    Multiplicative c.Grp →* Module.End ℝ (Fin (c.adim i) → ℝ) where
  toFun g := (c.coordW i).toLinearMap ∘ₗ c.translateW i g.toAdd ∘ₗ (c.coordW i).symm.toLinearMap
  map_one' := by
    apply LinearMap.ext; intro y
    change c.coordW i (c.translateW i 0 ((c.coordW i).symm y)) = y
    apply (c.coordW i).symm.injective; rw [LinearEquiv.symm_apply_apply]
    ext t
    change ((c.coordW i).symm y).1 (t - c.shift i 0) = _
    rw [shift_zero, sub_zero]
  map_mul' := by
    intro g h
    apply LinearMap.ext; intro y
    change c.coordW i (c.translateW i (g.toAdd + h.toAdd) ((c.coordW i).symm y)) =
      c.coordW i (c.translateW i g.toAdd ((c.coordW i).symm
        (c.coordW i (c.translateW i h.toAdd ((c.coordW i).symm y)))))
    rw [LinearEquiv.symm_apply_apply]
    apply congrArg (c.coordW i)
    ext t
    change ((c.coordW i).symm y).1 (t - c.shift i (g.toAdd + h.toAdd)) =
      ((c.coordW i).symm y).1 (t - c.shift i g.toAdd - c.shift i h.toAdd)
    rw [shift_add, sub_sub]

private lemma coord_irreducible (i : c.Comp) (y : Fin (c.adim i) → ℝ) (hy : y ≠ 0)
    (N : ℕ) (hN : 0 < N)
    (hint : ∀ t, ∃ z : ℤ, (N : ℝ) * ((c.coordW i).symm y).1 t = z) :
    Submodule.span ℝ (Set.range fun g => c.blockAction i g y) = ⊤ := by
  choose f hf using hint
  have hf' : (fun t => (f t : ℝ)) = (N : ℝ) • ((c.coordW i).symm y).1 :=
    funext fun t => (hf t).symm
  have hm : (fun t => (f t : ℝ)) ∈ c.Wc i := hf'.symm ▸
    (c.Wc i).smul_mem (N : ℝ) ((c.coordW i).symm y).2
  have h0 : f ≠ 0 := by
    intro he
    have hn : (N : ℝ) ≠ 0 := by positivity
    apply hy
    apply (c.coordW i).symm.injective
    rw [map_zero]
    ext t
    exact (mul_eq_zero.mp ((hf t).trans (by simp [he]))).resolve_left hn
  obtain ⟨a, hlin⟩ := c.integral_orbit i f hm h0
  let L : (Fin (c.adim i) → ℝ) →ₗ[ℝ] (c.Pt → ℝ) :=
    (N : ℝ) • ((c.Wc i).subtype ∘ₗ (c.coordW i).symm.toLinearMap)
  have hli : LinearIndependent ℝ (fun k => c.blockAction i (a k) y) := by
    apply LinearIndependent.of_comp L
    have he : L ∘ (fun k => c.blockAction i (a k) y) =
        (fun k t => (f (t - c.shift i (a k).toAdd) : ℝ)) := by
      funext k t
      change (N : ℝ) * ((c.coordW i).symm (c.coordW i
        (c.translateW i (a k).toAdd ((c.coordW i).symm y)))).1 t = _
      rw [LinearEquiv.symm_apply_apply]
      exact hf _
    rwa [he]
  have : Nonempty (Fin (c.adim i)) := ⟨⟨0, adim_pos c i⟩⟩
  apply top_unique
  rw [← hli.span_eq_top_of_card_eq_finrank (by simp)]
  exact Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨a k, rfl⟩)

variable (mult : c.Comp → ℕ)

private def blockCoord :
    c.V mult ≃ₗ[ℝ] ((i : c.Comp) → Fin (mult i) → Fin (c.adim i) → ℝ) :=
  ((c.Vequiv mult).trans (LinearEquiv.piCurry ℝ
    (fun i (_ : Fin (mult i)) => c.Wc i))).trans (LinearEquiv.piCongrRight
      fun i => LinearEquiv.piCongrRight fun _ => c.coordW i)

private lemma blockCoord_apply (x : c.V mult) (i : c.Comp) (k : Fin (mult i)) :
    (c.blockCoord mult) x i k = c.coordW i ((c.Vequiv mult) x ⟨i, k⟩) := rfl

private lemma blockCoord_symm (x : (i : c.Comp) → Fin (mult i) → Fin (c.adim i) → ℝ)
    (i : c.Comp) (k : Fin (mult i)) (t : c.Pt) :
    (((c.blockCoord mult).symm x : c.V mult) : c.E mult) ⟨i, k, t⟩ =
      ((c.coordW i).symm (x i k)).1 t := rfl

private lemma coord_cproj (x : c.V mult) (i : c.Comp) :
    c.blockCoord mult x i = 0 ↔ c.cproj mult i (x : c.E mult) = 0 := by
  rw [cproj_eq_zero_iff]
  constructor
  · intro h k t
    have h1 := congrFun h k
    rw [blockCoord_apply, Pi.zero_apply, map_eq_zero_iff _ (c.coordW i).injective] at h1
    exact congrArg (fun z : c.Wc i => z.1 t) h1
  · intro h
    funext k
    rw [blockCoord_apply, Pi.zero_apply, map_eq_zero_iff _ (c.coordW i).injective]
    exact Subtype.ext (funext fun t => h k t)

private lemma copy_integral (x : c.V mult) (N : ℕ) (hx : (N : ℝ) • x ∈ c.Zint mult)
    (i : c.Comp) (k l : Fin (mult i)) :
    (N : ℝ) • (c.blockCoord mult).symm
      (Pi.single i (Pi.single l (c.blockCoord mult x i k))) ∈ c.Zint mult := by
  rintro ⟨j, p, t⟩
  rw [Submodule.coe_smul_of_tower, PiLp.smul_apply, smul_eq_mul, blockCoord_symm]
  by_cases hj : j = i
  · subst j
    rw [Pi.single_eq_same]
    by_cases hp : p = l
    · subst hp
      rw [Pi.single_eq_same, blockCoord_apply, LinearEquiv.symm_apply_apply]
      exact hx ⟨i, k, t⟩
    · exact ⟨0, by simp [Pi.single_eq_of_ne hp]⟩
  · exact ⟨0, by simp [Pi.single_eq_of_ne hj]⟩

theorem actV_injective (hmult : ∀ i, 2 ≤ mult i) : Function.Injective (c.actV mult) := by
  let x := (c.blockCoord mult).symm (fun _ _ _ => 1)
  have hx : x ∈ c.full mult := by
    intro i h0
    have h := (c.coord_cproj mult x i).2 h0
    simp only [x, LinearEquiv.apply_symm_apply] at h
    let k : Fin (mult i) := ⟨0, by have := hmult i; omega⟩
    let j : Fin (c.adim i) := ⟨0, adim_pos c i⟩
    exact one_ne_zero (congrFun (congrFun h k) j)
  intro g h heq
  have hh := (c.full_props mult).2.2 x hx (a₁ := (g, false)) (a₂ := (h, false)) (by simp [heq])
  exact congrArg Prod.fst hh

theorem rationalBlocks (Γ : Submodule ℤ (c.V mult)) (hrat : c.IsRatLattice mult Γ)
    (hmult : ∀ i, 2 ≤ mult i) :
    ∃ b : RationalBlocks (c.actV mult) Γ c.Comp, ∀ S, b.part S = c.VS mult S := by
  obtain ⟨Γr, N, T, hN, hz, hi, ha, he, hc, hΓ⟩ := hrat
  let e := T.symm.trans (c.blockCoord mult)
  have hmem (x : c.V mult) : x ∈ Γ ↔ T.symm x ∈ Γr := by
    rw [hΓ]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change T.symm (T y) ∈ Γr
      rwa [LinearEquiv.symm_apply_apply]
    · exact fun h => ⟨T.symm x, h, T.apply_symm_apply x⟩
  have hsymm (a : Multiplicative c.Grp) (x : c.V mult) :
      T.symm (c.actV mult a x) = c.actV mult a (T.symm x) := by
    apply T.injective
    rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply]
  have hzero (x : c.V mult) (i : c.Comp) :
      e x i = 0 ↔ c.cproj mult i (x : c.E mult) = 0 := by
    change c.blockCoord mult (T.symm x) i = 0 ↔ _
    rw [coord_cproj]
    have hpc (z : c.V mult) : c.cproj mult i (z : c.E mult) = 0 ↔ Pc c mult i z = 0 :=
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [hpc, hpc, Pc_comm_symm c mult T hc, map_eq_zero_iff _ T.symm.injective]
  have hproj (u : (i : c.Comp) → Fin (mult i) → Fin (c.adim i) → ℝ) :
      T.symm (e.symm u) = (c.blockCoord mult).symm u :=
    T.symm_apply_apply _
  refine ⟨{a := c.adim
           r := mult
           apos := adim_pos c
           mult := hmult
           e := e
           ρ := c.blockAction
           invariant := ?_
           equivariant := ?_
           rational := ?_
           irreducible := ?_}, ?_⟩
  · intro a x hx
    rw [hmem, hsymm]
    exact ha _ _ ((hmem x).1 hx)
  · intro a x i k
    change c.blockCoord mult (T.symm (c.actV mult a x)) i k =
      c.coordW i (c.translateW i a.toAdd ((c.coordW i).symm (c.blockCoord mult (T.symm x) i k)))
    rw [hsymm, blockCoord_apply, blockCoord_apply, LinearEquiv.symm_apply_apply]
    rfl
  · intro x hx i k l
    refine ⟨N * N, Nat.mul_pos hN hN, ?_⟩
    rw [hmem, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, hproj, Nat.cast_mul, mul_smul]
    exact hz _ (c.copy_integral mult _ N (hi _ ((hmem x).1 hx)) i k l)
  · rintro i y hy ⟨k, hk⟩
    rw [hmem, hproj] at hk
    apply c.coord_irreducible i y hy N hN
    intro t
    have h := hi _ hk ⟨i, k, t⟩
    rwa [Submodule.coe_smul_of_tower, PiLp.smul_apply, smul_eq_mul, blockCoord_symm,
      Pi.single_eq_same, Pi.single_eq_same] at h
  · intro S
    ext x
    change (∀ i ∉ S, e x i = 0) ↔ ∀ i ∉ S, c.cproj mult i (x : c.E mult) = 0
    simp only [hzero]

end SpherePack.X.Config
