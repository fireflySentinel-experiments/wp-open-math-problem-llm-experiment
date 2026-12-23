module

public import SpherePack.AvgScaleX
public import SpherePack.AvgLat
public import SpherePack.Averaging

@[expose] public section

open Module Real Finset MeasureTheory
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace SpherePack
namespace X
namespace AvgAux
variable (c : Config) (mult : c.Comp → ℕ)

instance instNSVS (S : Finset c.Comp) : @NormedSpace ℝ (c.VS mult S) _
    (@NormedAddCommGroup.toSeminormedAddCommGroup _ (@Submodule.normedAddCommGroup ℝ (c.V mult) _
      (AddSubgroupClass.normedAddCommGroup (c.V mult)) _ (c.VS mult S))) := by
  exact (c.VS mult S).normedSpace
instance instIPSVS (S : Finset c.Comp) : @InnerProductSpace ℝ (c.VS mult S) _
    (@NormedAddCommGroup.toSeminormedAddCommGroup _ (@Submodule.normedAddCommGroup ℝ (c.V mult) _
      (AddSubgroupClass.normedAddCommGroup (c.V mult)) _ (c.VS mult S))) := by
  exact (c.VS mult S).innerProductSpace

structure RatData (Γ : Submodule ℤ (c.V mult)) where
  Γr : Submodule ℤ (c.V mult)
  N : ℕ
  T : c.V mult ≃ₗ[ℝ] c.V mult
  hN : 0 < N
  hZ : ∀ x ∈ c.Zint mult, (N : ℝ) • x ∈ Γr
  hZ' : ∀ x ∈ Γr, (N : ℝ) • x ∈ c.Zint mult
  hG : ∀ a x, x ∈ Γr → c.actV mult a x ∈ Γr
  hTG : ∀ a x, T (c.actV mult a x) = c.actV mult a (T x)
  hTc : ∀ i x, x ∈ c.compSub mult i → T x ∈ c.compSub mult i
  hΓ : Γ = Γr.map (T.toLinearMap.restrictScalars ℤ)

variable {c mult}
variable {Γ : Submodule ℤ (c.V mult)} (R : RatData c mult Γ)

lemma RatData.mem (w : c.V mult) (hw : w ∈ R.Γr) : R.T w ∈ Γ :=
  (SetLike.ext_iff.1 R.hΓ _).2 (Submodule.mem_map_of_mem hw)

lemma RatData.symm_mem (u : c.V mult) (hu : u ∈ Γ) : R.T.symm u ∈ R.Γr := by
  obtain ⟨w, hw, hwu⟩ := (SetLike.ext_iff.1 R.hΓ u).1 hu
  rw [← hwu]
  simpa using hw

lemma RatData.intOn (u : c.V mult) (hu : u ∈ Γ) : IntOn c mult R.N ((R.T.symm u : c.V mult) : c.E mult) := by
  intro y
  obtain ⟨m, hm⟩ := R.hZ' _ (R.symm_mem u hu) y
  exact ⟨m, by rw [← hm]; rfl⟩

include R in
lemma RatData.act_mem (u : c.V mult) (hu : u ∈ Γ) (a : Multiplicative c.Grp) : c.actV mult a u ∈ Γ := by
  have h1 := R.symm_mem u hu
  have h2 := R.mem _ (R.hG a _ h1)
  rw [R.hTG, LinearEquiv.apply_symm_apply] at h2
  exact h2

lemma RatData.symm_act (u : c.V mult) (a : Multiplicative c.Grp) :
    R.T.symm (c.actV mult a u) = c.actV mult a (R.T.symm u) := by
  apply R.T.injective
  rw [R.hTG, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

lemma RatData.T_mem_VS (S : Finset c.Comp) (x : c.V mult) (hx : x ∈ c.VS mult S) : R.T x ∈ c.VS mult S := by
  intro i hi
  have h0 : Pc c mult i x = 0 := Subtype.ext (by rw [Pc_coe]; exact hx i hi)
  have := Pc_comm c mult (R.T : c.V mult →ₗ[ℝ] c.V mult) R.hTc i x
  rw [h0, map_zero] at this
  rw [← Pc_coe]
  exact congrArg Subtype.val this

lemma RatData.cproj_symm (u : c.V mult) (i : c.Comp) :
    c.cproj mult i ((R.T.symm u : c.V mult) : c.E mult) = ((R.T.symm (Pc c mult i u) : c.V mult) : c.E mult) := by
  rw [← Pc_coe, Pc_comm_symm c mult R.T R.hTc]

variable (c mult) in

abbrev secLat (Γ : Submodule ℤ (c.V mult)) (S : Finset c.Comp) : Submodule ℤ (c.VS mult S) :=
  Γ.comap ((c.VS mult S).subtype.restrictScalars ℤ)

lemma secLat_discrete [DiscreteTopology Γ] (S : Finset c.Comp) : DiscreteTopology (secLat c mult Γ S) :=
  DiscreteTopology.preimage_of_continuous_injective (Γ : Set (c.V mult)) continuous_subtype_val
    Subtype.val_injective

include R in
lemma RatData.secLat_span (S : Finset c.Comp) :
    Submodule.span ℝ (secLat c mult Γ S : Set (c.VS mult S)) = ⊤ := by
  let f : c.VS mult S →ₗ[ℝ] c.VS mult S :=
    ((R.T : c.V mult →ₗ[ℝ] c.V mult) ∘ₗ ((R.N : ℝ) • LinearMap.id)).restrict
      (fun x hx => R.T_mem_VS S _ (Submodule.smul_mem _ _ hx))
  have hNr : (R.N : ℝ) ≠ 0 := by have := R.hN; positivity
  have hinj : Function.Injective f := by
    intro x y hxy
    have h1 := congrArg (fun z : c.VS mult S => (z : c.V mult)) hxy
    simp only [f, LinearMap.coe_restrict_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.smul_apply, LinearMap.id_coe, id_eq, LinearEquiv.coe_coe] at h1
    have h2 := R.T.injective h1
    exact Subtype.ext (smul_right_injective _ hNr h2)
  have hli := (bS c mult S).linearIndependent.map' f (LinearMap.ker_eq_bot.2 hinj)
  have hcard : Fintype.card (Ix c mult S) = finrank ℝ (c.VS mult S) := by
    rw [card_Ix, finrank_VS]
  have htop := hli.span_eq_top_of_card_eq_finrank' hcard
  rw [eq_top_iff, ← htop]
  apply Submodule.span_mono
  rintro _ ⟨qs, rfl⟩
  change ((f (bS c mult S qs) : c.V mult)) ∈ Γ
  simp only [f, LinearMap.coe_restrict_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.smul_apply, LinearMap.id_coe, id_eq, LinearEquiv.coe_coe, bS_apply]
  exact R.mem _ (R.hZ _ (bvec_mem_Zint c mult _ _))

include R in
lemma RatData.secLat_isZLattice [DiscreteTopology Γ] (S : Finset c.Comp) :
    @IsZLattice ℝ _ _ _ _ (secLat c mult Γ S) (secLat_discrete S) :=
  @IsZLattice.mk ℝ _ _ _ _ _ (secLat_discrete S) (R.secLat_span S)

include R in
lemma RatData.secCovol_pos [DiscreteTopology Γ] (S : Finset c.Comp) : 0 < c.secCovol mult Γ S := by
  have := secLat_discrete (c := c) (mult := mult) (Γ := Γ) S
  have := R.secLat_isZLattice S
  exact ZLattice.covolume_pos _ _

variable (c mult) in
lemma dS_pos (hmult : ∀ i, 2 ≤ mult i) (S : Finset c.Comp) (hS : S.Nonempty) : 0 < c.dS mult S := by
  obtain ⟨i, hi⟩ := hS
  have := adim_pos c i
  have h2 := hmult i
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun i => c.adim i * mult i)
    (fun _ _ => Nat.zero_le _) hi)

lemma exists_prim (ℓ m : ℕ) [Fact ℓ.Prime] (hm : m ∣ ℓ - 1) : ∃ ω : ZMod ℓ, IsPrimitiveRoot ω m := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)
  have hord : orderOf g = ℓ - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hprim : IsPrimitiveRoot (g : ZMod ℓ) (ℓ - 1) := by
    rw [IsPrimitiveRoot.coe_units_iff, ← hord]; exact IsPrimitiveRoot.orderOf g
  obtain ⟨k, hk⟩ := hm
  have hl : 0 < ℓ - 1 := by have := (Fact.out : ℓ.Prime).two_le; omega
  exact ⟨(g : ZMod ℓ) ^ k, hprim.pow hl (by rw [hk, mul_comm])⟩

variable (c mult) in

def lamL (ℓ : ℕ) (i : c.Comp) : ℝ := (ℓ : ℝ) ^ (-(1 : ℝ) / ((c.adim i * mult i : ℕ) : ℝ))

lemma lamL_pos {ℓ : ℕ} (hℓ : 0 < ℓ) (i : c.Comp) : 0 < lamL c mult ℓ i :=
  Real.rpow_pos_of_pos (by exact_mod_cast hℓ) _

lemma dpos (hmult : ∀ i, 2 ≤ mult i) (i : c.Comp) : 0 < c.adim i * mult i := by
  have := adim_pos c i; have := hmult i; positivity

lemma lamL_pow (hmult : ∀ i, 2 ≤ mult i) {ℓ : ℕ} (hℓ : 0 < ℓ) (i : c.Comp) :
    lamL c mult ℓ i ^ (c.adim i * mult i) = (ℓ : ℝ)⁻¹ := by
  have hd : (0 : ℝ) < ((c.adim i * mult i : ℕ) : ℝ) := by exact_mod_cast dpos hmult i
  unfold lamL
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hd.ne', Real.rpow_neg_one]

lemma lamL_le (hmult : ∀ i, 2 ≤ mult i) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (i : c.Comp) {D : ℕ}
    (hD : c.adim i * mult i ≤ D) : lamL c mult ℓ i ≤ (ℓ : ℝ) ^ (-(1 : ℝ) / D) := by
  have hd : (0 : ℝ) < ((c.adim i * mult i : ℕ) : ℝ) := by exact_mod_cast dpos hmult i
  have hD' : ((c.adim i * mult i : ℕ) : ℝ) ≤ D := by exact_mod_cast hD
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hℓ)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact one_div_le_one_div_of_le hd hD'

structure Choice where
  ℓ : ℕ
  hℓ : ℓ.Prime
  θ : c.Comp → ZMod ℓ
  hθ : ∀ i, IsPrimitiveRoot (θ i) (AvgNT.mJ c.p (ntr c i))
  hN : R.N < ℓ
  hp : ∀ j, c.p j < ℓ

instance Choice.fact (C : Choice R) : Fact C.ℓ.Prime := ⟨C.hℓ⟩
instance Choice.neZero (C : Choice R) : NeZero C.ℓ := ⟨C.hℓ.ne_zero⟩

variable {R} (C : Choice R)

def Sc : c.V mult ≃ₗ[ℝ] c.V mult :=
  scVe c mult (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne')

abbrev Om := (i : c.Comp) → {f : Fin (mult i) → ZMod C.ℓ // f ≠ 0}

lemma Om_nonempty (hmult : ∀ i, 2 ≤ mult i) : Nonempty (Om C) := by
  have : Fact C.ℓ.Prime := ⟨C.hℓ⟩
  refine ⟨fun i => ⟨fun _ => 1, fun h => ?_⟩⟩
  have := congrFun h ⟨0, by have := hmult i; omega⟩
  exact one_ne_zero this

def phiFun (ω : Om C) (u : c.V mult) : c.Comp → ZMod C.ℓ :=
  fun i => ∑ κ, (ω i).1 κ * red c mult C.ℓ R.N C.θ ((R.T.symm u : c.V mult) : c.E mult) ⟨i, κ⟩

def phiHom (ω : Om C) : Γ.toAddSubgroup →+ (c.Comp → ZMod C.ℓ) where
  toFun y := phiFun C ω y
  map_zero' := by
    funext i
    simp [phiFun, red_zero]
  map_add' y y' := by
    funext i
    simp only [phiFun, Pi.add_apply, AddSubgroup.coe_add, map_add, Submodule.coe_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun κ _ => ?_)
    rw [red_add c mult _ _ _ _ _ (R.intOn y y.2) (R.intOn y' y'.2), mul_add]

lemma phiHom_apply (ω : Om C) (y : Γ.toAddSubgroup) : phiHom C ω y = phiFun C ω y := rfl

def keptG (ω : Om C) : AddSubgroup (c.V mult) := (phiHom C ω).ker.map Γ.toAddSubgroup.subtype

def kept (ω : Om C) : Submodule ℤ (c.V mult) := (keptG C ω).toIntSubmodule

lemma mem_kept (ω : Om C) (u : c.V mult) : u ∈ kept C ω ↔ u ∈ Γ ∧ phiFun C ω u = 0 := by
  change u ∈ keptG C ω ↔ _
  simp only [keptG, AddSubgroup.mem_map, AddMonoidHom.mem_ker, AddSubgroup.coe_subtype]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
  · rintro ⟨hu, h⟩; exact ⟨⟨u, hu⟩, h, rfl⟩

lemma kept_le (ω : Om C) : kept C ω ≤ Γ := fun u hu => ((mem_kept C ω u).1 hu).1

def LG (ω : Om C) : Submodule ℤ (c.V mult) :=
  (kept C ω).map ((Sc C : c.V mult →ₗ[ℝ] c.V mult).restrictScalars ℤ)

lemma smul_mem_kept (ω : Om C) (u : c.V mult) (hu : u ∈ Γ) : ((C.ℓ : ℤ) • u) ∈ kept C ω := by
  rw [mem_kept]
  refine ⟨Submodule.smul_mem _ _ hu, ?_⟩
  have := map_zsmul (phiHom C ω) (C.ℓ : ℤ) ⟨u, hu⟩
  rw [phiHom_apply] at this
  change phiFun C ω ((C.ℓ : ℤ) • u) = _ at this
  rw [this]
  funext i
  simp

lemma kept_act (ω : Om C) (u : c.V mult) (hu : u ∈ kept C ω) (g : Multiplicative c.Grp) :
    c.actV mult g u ∈ kept C ω := by
  have : Fact C.ℓ.Prime := ⟨C.hℓ⟩
  rw [mem_kept] at hu ⊢
  refine ⟨R.act_mem u hu.1 g, ?_⟩
  funext i
  have h0 := congrFun hu.2 i
  simp only [phiFun, Pi.zero_apply] at h0 ⊢
  rw [R.symm_act, Config.actV_apply]
  have hθ1 : ∀ i, C.θ i ^ AvgNT.mJ c.p (ntr c i) = 1 := fun i => (C.hθ i).pow_eq_one
  simp_rw [red_actE c mult C.ℓ R.N C.θ hθ1]
  rw [show ∀ (a : ZMod C.ℓ) (f g : Fin (mult i) → ZMod C.ℓ), ∑ κ, f κ * (a * g κ) = a * ∑ κ, f κ * g κ from
    fun a f g => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun κ _ => by ring)]
  rw [h0, mul_zero]

lemma Sc_coe (x : c.V mult) : ((Sc C x : c.V mult) : c.E mult) = scE c mult (lamL c mult C.ℓ) x := rfl

lemma LG_act (ω : Om C) (g : Multiplicative c.Grp) (v : c.V mult) (hv : v ∈ LG C ω) :
    c.actV mult g v ∈ LG C ω := by
  obtain ⟨u, hu, rfl⟩ := hv
  refine ⟨c.actV mult g u, kept_act C ω u hu g, ?_⟩
  simp only [LinearMap.coe_restrictScalars, LinearEquiv.coe_coe]
  exact (actV_scVe c mult g _ _ u).symm

lemma kept_discrete [DiscreteTopology Γ] (ω : Om C) : DiscreteTopology (kept C ω) :=
  DiscreteTopology.of_subset (s := (Γ : Set (c.V mult))) (inferInstanceAs (DiscreteTopology Γ))
    (kept_le C ω)

lemma kept_span [DiscreteTopology Γ] [IsZLattice ℝ Γ] (ω : Om C) :
    Submodule.span ℝ (kept C ω : Set (c.V mult)) = ⊤ := by
  rw [eq_top_iff, ← IsZLattice.span_top (K := ℝ) (L := Γ)]
  apply Submodule.span_le.2
  intro u hu
  have hℓ0 : (C.ℓ : ℝ) ≠ 0 := by exact_mod_cast C.hℓ.ne_zero
  have h1 : u = (C.ℓ : ℝ)⁻¹ • ((C.ℓ : ℤ) • u) := by
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul]; push_cast; rw [inv_mul_cancel₀ hℓ0, one_smul]
  rw [SetLike.mem_coe, h1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (smul_mem_kept C ω u hu))

variable (c) in

def s0 (i : c.Comp) : c.Pt := fun j => if j ∈ ntr c i then 1 else 0

lemma red_smul_bvE (ℓ N : ℕ) (θ : c.Comp → ZMod ℓ) (q q' : Cpy c mult) (s : c.Pt) :
    red c mult ℓ N θ ((N : ℝ) • bvE c mult q s) q' =
      if q' = q then ((N : ZMod ℓ) ^ 2 * ∑ t, (AvgNT.pfZ c.p (ntr c q.1) s t : ZMod ℓ) *
        θ q.1 ^ AvgNT.iota c.p (ntr c q.1) t) else 0 := by
  unfold red
  by_cases h : q' = q
  · subst h
    rw [ite_eq_left rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [PiLp.smul_apply, smul_eq_mul, bvE_apply, ite_eq_left rfl]
    rw [show (N : ℝ) * ((N : ℝ) * (AvgNT.pfZ c.p (ntr c q'.1) s t : ℝ)) =
      ((N * N * AvgNT.pfZ c.p (ntr c q'.1) s t : ℤ) : ℝ) by push_cast; ring, round_intCast]
    push_cast; ring
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero (fun t _ => ?_)
    rw [PiLp.smul_apply, smul_eq_mul, bvE_apply, ite_eq_right h]
    simp

lemma pr_ne_zero (i : c.Comp) :
    ∑ t, (AvgNT.pfZ c.p (ntr c i) (s0 c i) t : ZMod C.ℓ) * C.θ i ^ AvgNT.iota c.p (ntr c i) t ≠ 0 := by
  have : Fact C.ℓ.Prime := ⟨C.hℓ⟩
  rw [AvgNT.sum_pfZ_mul_pow, Finset.prod_ne_zero_iff]
  intro j _
  by_cases hj : j ∈ ntr c i
  · rw [ite_eq_left hj]
    have : Fact (1 < c.p j) := ⟨(c.prime j).one_lt⟩
    have hs : (s0 c i j).val = 1 := by simp [s0, hj, ZMod.val_one]
    rw [hs, mul_one]
    have hm := AvgNT.mJ_pos c.p (ntr c i)
    have hdvd := AvgNT.dvd_mJ c.p (ntr c i) hj
    have hpos : 0 < AvgNT.mJ c.p (ntr c i) / c.p j :=
      Nat.div_pos (Nat.le_of_dvd hm hdvd) (c.prime j).pos
    have hlt : AvgNT.mJ c.p (ntr c i) / c.p j < AvgNT.mJ c.p (ntr c i) :=
      Nat.div_lt_self hm (c.prime j).one_lt
    exact sub_ne_zero.2 ((C.hθ i).pow_ne_one_of_pos_of_lt hpos.ne' hlt)
  · rw [ite_eq_right hj, Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact absurd (Nat.le_of_dvd (c.prime j).pos h) (not_le.2 (C.hp j))

lemma phi_yv (ω : Om C) (i : c.Comp) (κ0 : Fin (mult i)) :
    phiFun C ω (R.T ((R.N : ℝ) • bvec c mult ⟨i, κ0⟩ (s0 c i))) =
      Pi.single i ((ω i).1 κ0 * ((R.N : ZMod C.ℓ) ^ 2 * ∑ t, (AvgNT.pfZ c.p (ntr c i) (s0 c i) t : ZMod C.ℓ) *
        C.θ i ^ AvgNT.iota c.p (ntr c i) t)) := by
  funext i'
  simp only [phiFun, LinearEquiv.symm_apply_apply, Submodule.coe_smul]
  change ∑ κ, (ω i').1 κ * red c mult C.ℓ R.N C.θ ((R.N : ℝ) • bvE c mult ⟨i, κ0⟩ (s0 c i)) ⟨i', κ⟩ = _
  simp_rw [red_smul_bvE]
  by_cases hi : i' = i
  · subst hi
    rw [Pi.single_eq_same, Finset.sum_eq_single κ0]
    · rw [ite_eq_left rfl]
    · intro κ _ hκ
      simp [hκ]
    · simp
  · rw [Pi.single_eq_of_ne hi]
    refine Finset.sum_eq_zero (fun κ _ => ?_)
    simp [hi]

lemma phi_surj (ω : Om C) : Function.Surjective (phiHom C ω) := by
  have : Fact C.ℓ.Prime := ⟨C.hℓ⟩
  intro v
  have hκ : ∀ i, ∃ κ0, (ω i).1 κ0 ≠ 0 := fun i => Function.ne_iff.1 (ω i).2
  choose κ0 hκ0 using hκ
  set cst : c.Comp → ZMod C.ℓ := fun i => (ω i).1 (κ0 i) * ((R.N : ZMod C.ℓ) ^ 2 *
    ∑ t, (AvgNT.pfZ c.p (ntr c i) (s0 c i) t : ZMod C.ℓ) * C.θ i ^ AvgNT.iota c.p (ntr c i) t) with hcst
  have hN0 : (R.N : ZMod C.ℓ) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; exact absurd (Nat.le_of_dvd R.hN h) (not_le.2 C.hN)
  have hc0 : ∀ i, cst i ≠ 0 := fun i =>
    mul_ne_zero (hκ0 i) (mul_ne_zero (pow_ne_zero _ hN0) (pr_ne_zero C i))
  let y : c.Comp → Γ.toAddSubgroup := fun i =>
    ⟨R.T ((R.N : ℝ) • bvec c mult ⟨i, κ0 i⟩ (s0 c i)), R.mem _ (R.hZ _ (bvec_mem_Zint c mult _ _))⟩
  have hy : ∀ i, phiHom C ω (y i) = Pi.single i (cst i) := fun i => phi_yv C ω i (κ0 i)
  refine ⟨∑ i, (((cst i)⁻¹ * v i).val : ℤ) • y i, ?_⟩
  rw [map_sum]
  simp_rw [map_zsmul, hy]
  funext i'
  rw [Finset.sum_apply, Finset.sum_eq_single i']
  · rw [Pi.smul_apply, Pi.single_eq_same, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
      mul_comm ((cst i')⁻¹), mul_assoc, inv_mul_cancel₀ (hc0 i'), mul_one]
  · intro i _ hi; rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hi), smul_zero]
  · simp

lemma relIndex_kept (ω : Om C) :
    (kept C ω).toAddSubgroup.relIndex Γ.toAddSubgroup = C.ℓ ^ Fintype.card c.Comp := by
  rw [kept, AddSubgroup.toIntSubmodule_toAddSubgroup, AddSubgroup.relIndex, keptG]
  change (AddSubgroup.comap Γ.toAddSubgroup.subtype
    (AddSubgroup.map Γ.toAddSubgroup.subtype (phiHom C ω).ker)).index = _
  rw [AddSubgroup.comap_map_eq_self_of_injective Subtype.val_injective, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top_of_surjective _ (phi_surj C ω), AddSubgroup.card_top, Nat.card_fun,
    Nat.card_zmod, Nat.card_eq_fintype_card]

lemma det_Sc (hmult : ∀ i, 2 ≤ mult i) :
    |LinearMap.det (Sc C : c.V mult →ₗ[ℝ] c.V mult)| = ((C.ℓ : ℝ)⁻¹) ^ Fintype.card c.Comp := by
  rw [Sc, det_scVe]
  simp_rw [lamL_pow hmult C.hℓ.pos]
  rw [Finset.prod_const, Finset.card_univ, abs_of_pos (by have := C.hℓ.pos; positivity)]

lemma LG_props [DiscreteTopology Γ] [IsZLattice ℝ Γ] (hmult : ∀ i, 2 ≤ mult i) (ω : Om C) :
    (∃ _ : DiscreteTopology (LG C ω), IsZLattice ℝ (LG C ω)) ∧
      ZLattice.covolume (LG C ω) = ZLattice.covolume Γ := by
  have := kept_discrete C ω
  have : IsZLattice ℝ (kept C ω) := ⟨kept_span C ω⟩
  set b := (Module.Free.chooseBasis ℤ (kept C ω)).ofZLatticeBasis ℝ (kept C ω) with hbdef
  have hb : Submodule.span ℤ (Set.range b) = kept C ω :=
    (Module.Free.chooseBasis ℤ (kept C ω)).ofZLatticeBasis_span ℝ (kept C ω)
  have hL : LG C ω = Submodule.span ℤ (Set.range (b.map (Sc C))) := by
    have h2 := AvgLat.map_span b (Sc C)
    rw [hb] at h2
    rw [LG]; exact h2
  have hrel := ZLattice.covolume_div_covolume_eq_relIndex' (kept C ω) Γ (kept_le C ω)
  rw [relIndex_kept] at hrel
  have hΓpos := ZLattice.covolume_pos Γ volume
  have hk : ZLattice.covolume (kept C ω) = (C.ℓ : ℝ) ^ Fintype.card c.Comp * ZLattice.covolume Γ := by
    rw [div_eq_iff hΓpos.ne'] at hrel; rw [hrel]; push_cast; ring
  refine ⟨by rw [hL]; exact ⟨inferInstance, inferInstance⟩, ?_⟩
  rw [hL, AvgLat.covolume_span, AvgLat.vol_fd_map_toReal, ← AvgLat.covolume_span, hb, hk, det_Sc C hmult]
  have hℓ0 : (C.ℓ : ℝ) ≠ 0 := by exact_mod_cast C.hℓ.ne_zero
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hℓ0, one_pow, one_mul]

lemma hyper_count (ℓ : ℕ) [Fact ℓ.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ZMod ℓ)
    (hr : r ≠ 0) :
    ((Finset.univ.filter (fun f : {f : ι → ZMod ℓ // f ≠ 0} => ∑ κ, f.1 κ * r κ = 0)).card : ℝ) * ℓ ≤
      Fintype.card {f : ι → ZMod ℓ // f ≠ 0} := by
  obtain ⟨κ0, hκ0'⟩ := Function.ne_iff.1 hr
  have hκ0 : r κ0 ≠ 0 := hκ0'
  let Lr : (ι → ZMod ℓ) →+ ZMod ℓ :=
    { toFun := fun f => ∑ κ, f κ * r κ
      map_zero' := by simp
      map_add' := fun f g => by simp [add_mul, Finset.sum_add_distrib] }
  have hsurj : Function.Surjective Lr := by
    intro x
    refine ⟨(Pi.single κ0 (x / r κ0) : ι → ZMod ℓ), ?_⟩
    change ∑ κ, (Pi.single κ0 (x / r κ0) : ι → ZMod ℓ) κ * r κ = x
    rw [Finset.sum_eq_single κ0]
    · rw [Pi.single_eq_same, div_mul_cancel₀ _ hκ0]
    · intro κ _ hκ; rw [Pi.single_eq_of_ne hκ, zero_mul]
    · simp
  have hcard := AddSubgroup.card_mul_index Lr.ker
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective _ hsurj, AddSubgroup.card_top,
    Nat.card_zmod] at hcard
  set K := Finset.univ.filter (fun f : ι → ZMod ℓ => Lr f = 0) with hK
  have hKcard : Nat.card Lr.ker = K.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun f => by simp [K, AddMonoidHom.mem_ker]))
  have h0K : (0 : ι → ZMod ℓ) ∈ K := by simp [K]
  have hsub : ((Finset.univ.filter (fun f : {f : ι → ZMod ℓ // f ≠ 0} => ∑ κ, f.1 κ * r κ = 0)).map
      (Function.Embedding.subtype _)) = K.erase 0 := by
    ext f
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, Finset.mem_erase, K]
    constructor
    · rintro ⟨g, hg, rfl⟩; exact ⟨g.2, hg⟩
    · rintro ⟨hf, hf'⟩; exact ⟨⟨f, hf⟩, hf', rfl⟩
  have hall : (Finset.univ.map (Function.Embedding.subtype (fun f : ι → ZMod ℓ => f ≠ 0))) =
      Finset.univ.erase 0 := by
    ext f; simp
  have e1 : (Finset.univ.filter (fun f : {f : ι → ZMod ℓ // f ≠ 0} => ∑ κ, f.1 κ * r κ = 0)).card =
      K.card - 1 := by
    rw [← Finset.card_map, hsub, Finset.card_erase_of_mem h0K]
  have e2 : Fintype.card {f : ι → ZMod ℓ // f ≠ 0} = Fintype.card (ι → ZMod ℓ) - 1 := by
    rw [← Finset.card_univ, ← Finset.card_map, hall, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
  have hK1 : 1 ≤ K.card := Finset.card_pos.2 ⟨0, h0K⟩
  have hF : Fintype.card (ι → ZMod ℓ) = K.card * ℓ := by
    rw [← hKcard, hcard, Nat.card_eq_fintype_card]
  have hℓ1 : 1 ≤ ℓ := (Fact.out : ℓ.Prime).one_lt.le
  rw [e1, e2, hF]
  have : 1 ≤ K.card * ℓ := Nat.one_le_iff_ne_zero.2 (by positivity)
  push_cast [hK1, this]
  have h1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
  nlinarith

def supp (u : c.V mult) : Finset c.Comp :=
  haveI := Classical.decPred (fun i => c.cproj mult i (u : c.E mult) ≠ 0)
  Finset.univ.filter (fun i => c.cproj mult i (u : c.E mult) ≠ 0)

lemma mem_supp (u : c.V mult) (i : c.Comp) : i ∈ supp u ↔ c.cproj mult i (u : c.E mult) ≠ 0 := by
  simp [supp]

open Classical in

lemma card_kept_le (u : c.V mult) (hu : u ∈ Γ)
    (hbad : ∀ i, c.cproj mult i (u : c.E mult) ≠ 0 →
      ∃ κ, red c mult C.ℓ R.N C.θ ((R.T.symm u : c.V mult) : c.E mult) ⟨i, κ⟩ ≠ 0) :
    ((Finset.univ.filter (fun ω : Om C => u ∈ kept C ω)).card : ℝ) * (C.ℓ : ℝ) ^ (supp u).card ≤
      Fintype.card (Om C) := by
  have : Fact C.ℓ.Prime := ⟨C.hℓ⟩
  set r : (i : c.Comp) → Fin (mult i) → ZMod C.ℓ :=
    fun i κ => red c mult C.ℓ R.N C.θ ((R.T.symm u : c.V mult) : c.E mult) ⟨i, κ⟩ with hr
  have hfilt : Finset.univ.filter (fun ω : Om C => u ∈ kept C ω) =
      Fintype.piFinset (fun i => Finset.univ.filter
        (fun f : {f : Fin (mult i) → ZMod C.ℓ // f ≠ 0} => ∑ κ, f.1 κ * r i κ = 0)) := by
    ext ω
    rw [Finset.mem_filter, Fintype.mem_piFinset, mem_kept]
    simp only [Finset.mem_univ, true_and, Finset.mem_filter, hu]
    constructor
    · intro h i; exact congrFun h i
    · intro h; funext i; exact h i
  rw [hfilt, Fintype.card_piFinset, Fintype.card_pi]
  push_cast
  rw [show ((C.ℓ : ℝ) ^ (supp u).card) = ∏ i, (if i ∈ supp u then (C.ℓ : ℝ) else 1) by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const], ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
  by_cases hi : i ∈ supp u
  · rw [ite_eq_left hi]
    have hri : r i ≠ 0 := by
      obtain ⟨κ, hκ⟩ := hbad i ((mem_supp u i).1 hi)
      exact fun h => hκ (congrFun h κ)
    exact hyper_count C.ℓ (r i) hri
  · rw [ite_eq_right hi, mul_one]
    exact_mod_cast Finset.card_le_univ _

lemma red_short (hmult : ∀ i, 2 ≤ mult i) (κT : ℝ) (hκT0 : 0 ≤ κT)
    (hκT : ∀ y : c.V mult, ‖R.T.symm y‖ ≤ κT * ‖y‖) (ρ : ℝ) (_hρ0 : 0 ≤ ρ)
    (hbig : ∀ i, ((R.N : ℝ) * Fintype.card c.Pt * (κT * (ρ * (C.ℓ : ℝ) ^ ((1 : ℝ) /
      ((c.adim i * mult i : ℕ) : ℝ))))) ^ c.adim i < C.ℓ)
    (u : c.V mult) (hu : u ∈ Γ) (hρ : ‖Sc C u‖ ≤ ρ) (i : c.Comp) (hi : c.cproj mult i (u : c.E mult) ≠ 0) :
    ∃ κ, red c mult C.ℓ R.N C.θ ((R.T.symm u : c.V mult) : c.E mult) ⟨i, κ⟩ ≠ 0 := by
  have hPc : Pc c mult i u ≠ 0 := fun h => hi (by rw [← Pc_coe, h]; rfl)
  have hc : c.cproj mult i ((R.T.symm u : c.V mult) : c.E mult) ≠ 0 := by
    rw [R.cproj_symm]
    intro h
    apply hPc
    have : R.T.symm (Pc c mult i u) = 0 := Subtype.ext h
    exact (LinearEquiv.map_eq_zero_iff _).1 this
  refine red_ne_zero c mult C.ℓ R.N C.θ i (C.hθ i) _ (R.T.symm u).2 (R.intOn u hu) R.hN hc
    (lt_of_le_of_lt ?_ (hbig i))
  have hlam := lamL_pos (mult := mult) C.hℓ.pos i
  have hd : (0 : ℝ) < ((c.adim i * mult i : ℕ) : ℝ) := by exact_mod_cast dpos hmult i
  have h1 : ‖c.cproj mult i ((R.T.symm u : c.V mult) : c.E mult)‖ ≤ κT * ‖c.cproj mult i (u : c.E mult)‖ := by
    rw [R.cproj_symm]
    exact hκT _
  have h2 : lamL c mult C.ℓ i * ‖c.cproj mult i (u : c.E mult)‖ ≤ ρ := by
    have := norm_cproj_le c mult i (scE c mult (lamL c mult C.ℓ) (u : c.E mult))
    rw [cproj_scE, norm_smul, Real.norm_eq_abs, abs_of_pos hlam] at this
    exact this.trans hρ
  have hinv : (C.ℓ : ℝ) ^ ((1 : ℝ) / ((c.adim i * mult i : ℕ) : ℝ)) * lamL c mult C.ℓ i = 1 := by
    unfold lamL
    rw [← Real.rpow_add (by exact_mod_cast C.hℓ.pos), neg_div, add_neg_cancel, Real.rpow_zero]
  have h3 : ‖c.cproj mult i (u : c.E mult)‖ ≤ ρ * (C.ℓ : ℝ) ^ ((1 : ℝ) / ((c.adim i * mult i : ℕ) : ℝ)) := by
    have hpos : 0 < (C.ℓ : ℝ) ^ ((1 : ℝ) / ((c.adim i * mult i : ℕ) : ℝ)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast C.hℓ.pos) _
    calc ‖c.cproj mult i (u : c.E mult)‖
        = (C.ℓ : ℝ) ^ ((1 : ℝ) / ((c.adim i * mult i : ℕ) : ℝ)) *
            (lamL c mult C.ℓ i * ‖c.cproj mult i (u : c.E mult)‖) := by rw [← mul_assoc, hinv, one_mul]
      _ ≤ (C.ℓ : ℝ) ^ ((1 : ℝ) / ((c.adim i * mult i : ℕ) : ℝ)) * ρ := by gcongr
      _ = _ := by ring
  apply pow_le_pow_left₀ (by positivity)
  have hN0 : (0 : ℝ) ≤ R.N := Nat.cast_nonneg _
  gcongr
  exact h1.trans (by gcongr)

end AvgAux
end X
end SpherePack
