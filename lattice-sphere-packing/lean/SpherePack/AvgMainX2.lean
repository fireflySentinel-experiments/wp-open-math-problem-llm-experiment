module

public import SpherePack.AvgMainX

@[expose] public section

open Module Real Finset MeasureTheory
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace SpherePack
namespace X
namespace AvgAux
variable {c : Config} {mult : c.Comp → ℕ}
variable {Γ : Submodule ℤ (c.V mult)} {R : RatData c mult Γ} (C : Choice R)

lemma riemann_S (hmult : ∀ i, 2 ≤ mult i) (S : Finset c.Comp) {ι : Type*} [Fintype ι]
    (b0 : Basis ι ℝ (c.VS mult S)) (hb0 : Submodule.span ℤ (Set.range b0) = secLat c mult Γ S)
    (A : Finset (c.V mult)) (hA : ∀ u ∈ A, u ∈ Γ ∧ u ∈ c.VS mult S)
    {φ : c.V mult → ℝ} {K : NNReal} {ρ : ℝ} (hφ0 : ∀ v, 0 ≤ φ v) (hφK : LipschitzWith K φ)
    (hφρ : ∀ v, ρ < ‖v‖ → φ v = 0) :
    (∑ u ∈ A, φ (Sc C u)) * (((C.ℓ : ℝ)⁻¹) ^ S.card * c.secCovol mult Γ S) ≤
      (∫ x : c.VS mult S, φ x) +
        K * (∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 k)‖) *
          (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ +
            ∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 k)‖))).toReal := by
  classical
  set f := scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') with hf
  have hspan1 : Submodule.span ℤ (Set.range (b0.map f)) =
      (secLat c mult Γ S).map (f.toLinearMap.restrictScalars ℤ) := by
    rw [← AvgLat.map_span, hb0]
  let A' : Finset (c.VS mult S) := (A.subtype (fun u => u ∈ c.VS mult S)).map f.toEquiv.toEmbedding
  have hA'mem : ∀ w ∈ A', w ∈ Submodule.span ℤ (Set.range (b0.map f)) := by
    intro w hw
    rw [hspan1]
    simp only [A', Finset.mem_map, Finset.mem_subtype, Equiv.toEmbedding_apply] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    exact ⟨x, (hA x.1 hx).1, rfl⟩
  have hsum : ∑ w ∈ A', φ w = ∑ u ∈ A, φ (Sc C u) := by
    rw [Finset.sum_map]
    calc ∑ x ∈ A.subtype (fun u => u ∈ c.VS mult S), φ ((f.toEquiv.toEmbedding x : c.VS mult S) : c.V mult)
        = ∑ x ∈ A.subtype (fun u => u ∈ c.VS mult S), φ (Sc C (x : c.V mult)) :=
          Finset.sum_congr rfl (fun x _ => rfl)
      _ = ∑ u ∈ A.filter (fun u => u ∈ c.VS mult S), φ (Sc C u) :=
          Finset.sum_subtype_eq_sum_filter (fun u => φ (Sc C u))
      _ = _ := by rw [Finset.filter_true_of_mem (fun u hu => (hA u hu).2)]
  have hφ0' : ∀ v : c.VS mult S, 0 ≤ φ v := fun v => hφ0 v
  have hφK' : LipschitzWith K (fun v : c.VS mult S => φ v) := by
    have := hφK.comp (LipschitzWith.subtype_val (c.VS mult S : Set (c.V mult)))
    rw [mul_one] at this
    exact this
  have hφρ' : ∀ v : c.VS mult S, ρ < ‖v‖ → φ v = 0 := fun v hv => hφρ v hv
  have key := AvgLat.sum_mul_vol_le (b0.map f) A' hA'mem hφ0' hφK' hφρ'
  rw [hsum] at key
  have hdet : |LinearMap.det (f : c.VS mult S →ₗ[ℝ] c.VS mult S)| = ((C.ℓ : ℝ)⁻¹) ^ S.card := by
    rw [hf, det_scS]
    simp_rw [lamL_pow hmult C.hℓ.pos]
    rw [Finset.prod_const, abs_of_pos (by have := C.hℓ.pos; positivity)]
  have h1 := AvgLat.vol_fd_map_toReal b0 f
  have h2 := AvgLat.covolume_span b0
  rw [hb0] at h2
  have h4 : c.secCovol mult Γ S = (MeasureTheory.volume (ZSpan.fundamentalDomain b0)).toReal := h2
  rw [h1, hdet] at key
  rw [h4]
  simp only [Basis.map_apply] at key
  exact key

open Classical in
lemma sum_omega_le (A : Finset (c.V mult)) (S : Finset c.Comp)
    (hA : ∀ u ∈ A, u ∈ Γ ∧ supp u = S ∧ ∀ i, c.cproj mult i (u : c.E mult) ≠ 0 →
      ∃ κ, red c mult C.ℓ R.N C.θ ((R.T.symm u : c.V mult) : c.E mult) ⟨i, κ⟩ ≠ 0)
    (g : c.V mult → ℝ) (hg : ∀ u, 0 ≤ g u) :
    ∑ ω : Om C, ∑ u ∈ A.filter (fun u => u ∈ kept C ω), g u ≤
      Fintype.card (Om C) * ((C.ℓ : ℝ)⁻¹) ^ S.card * ∑ u ∈ A, g u := by
  have hswap : ∑ ω : Om C, ∑ u ∈ A.filter (fun u => u ∈ kept C ω), g u =
      ∑ u ∈ A, g u * ((Finset.univ.filter (fun ω : Om C => u ∈ kept C ω)).card : ℝ) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    split_ifs <;> simp
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum (fun u hu => ?_)
  obtain ⟨hΓ, hS, hbad⟩ := hA u hu
  have hk := card_kept_le C u hΓ hbad
  rw [hS] at hk
  have hℓpos : (0 : ℝ) < (C.ℓ : ℝ) ^ S.card := by have := C.hℓ.pos; positivity
  have : ((Finset.univ.filter (fun ω : Om C => u ∈ kept C ω)).card : ℝ) ≤
      Fintype.card (Om C) * ((C.ℓ : ℝ)⁻¹) ^ S.card := by
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hℓpos]; exact hk
  calc g u * _ ≤ g u * (Fintype.card (Om C) * ((C.ℓ : ℝ)⁻¹) ^ S.card) :=
        mul_le_mul_of_nonneg_left this (hg u)
    _ = _ := by ring

lemma cproj_Sc_ne (u : c.V mult) (i : c.Comp) :
    c.cproj mult i ((Sc C u : c.V mult) : c.E mult) ≠ 0 ↔ c.cproj mult i (u : c.E mult) ≠ 0 := by
  rw [Sc_coe, cproj_scE, Ne, smul_eq_zero, not_or]
  exact ⟨fun h => h.2, fun h => ⟨(lamL_pos C.hℓ.pos i).ne', h⟩⟩

lemma supp_Sc (u : c.V mult) : supp (Sc C u) = supp u := by
  ext i; rw [mem_supp, mem_supp, cproj_Sc_ne]

lemma full_iff (v : c.V mult) : v ∈ c.full mult ↔ supp v = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  simp only [mem_supp]
  rfl

lemma ne_zero_iff (v : c.V mult) : v ≠ 0 ↔ (supp v).Nonempty := by
  constructor
  · intro hv
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hv
    rw [← sum_Pc c mult v]
    refine Finset.sum_eq_zero (fun i _ => Subtype.ext ?_)
    rw [Pc_coe]
    by_contra hi
    have : i ∈ supp v := (mem_supp v i).2 hi
    rw [h] at this; simp at this
  · rintro ⟨i, hi⟩ rfl
    rw [mem_supp] at hi
    exact hi (by simp)

lemma mem_VS_of_supp (u : c.V mult) (S : Finset c.Comp) (h : supp u ⊆ S) : u ∈ c.VS mult S := by
  intro i hi
  by_contra h'
  exact hi (h ((mem_supp u i).2 h'))

lemma finsum_LG (ω : Om C) {ρ : ℝ} (F : Finset (c.V mult)) (hF : ∀ u, u ∈ F ↔ u ∈ Γ ∧ ‖Sc C u‖ ≤ ρ)
    {φ : c.V mult → ℝ} (hφρ : ∀ v, ρ < ‖v‖ → φ v = 0) (P : c.V mult → Prop) [DecidablePred P]
    [DecidablePred (fun u => u ∈ kept C ω)] :
    ∑ᶠ v ∈ (LG C ω : Set (c.V mult)) ∩ {v | P v}, φ v =
      ∑ u ∈ F.filter (fun u => u ∈ kept C ω ∧ P (Sc C u)), φ (Sc C u) := by
  classical
  rw [finsum_mem_eq_sum_of_inter_support_eq φ (t := (F.filter (fun u => u ∈ kept C ω ∧ P (Sc C u))).image (Sc C))]
  · exact Finset.sum_image (fun x _ y _ h => (Sc C).injective h)
  · ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, Finset.coe_image,
      Finset.coe_filter, Set.mem_image]
    constructor
    · rintro ⟨⟨⟨u, hu, rfl⟩, hP⟩, hφ⟩
      refine ⟨⟨u, ?_, rfl⟩, hφ⟩
      refine ⟨(hF u).2 ⟨kept_le C ω hu, ?_⟩, hu, hP⟩
      by_contra h; exact hφ (hφρ _ (lt_of_not_ge h))
    · rintro ⟨⟨u, ⟨_, hu, hP⟩, rfl⟩, hφ⟩
      exact ⟨⟨⟨u, hu, rfl⟩, hP⟩, hφ⟩

lemma riemann_full [DiscreteTopology Γ] [IsZLattice ℝ Γ] (hmult : ∀ i, 2 ≤ mult i) {ι : Type*} [Fintype ι]
    (b0 : Basis ι ℝ (c.V mult)) (hb0 : Submodule.span ℤ (Set.range b0) = Γ)
    (A : Finset (c.V mult)) (hA : ∀ u ∈ A, u ∈ Γ)
    {φ : c.V mult → ℝ} {K : NNReal} {ρ : ℝ} (hφ0 : ∀ v, 0 ≤ φ v) (hφK : LipschitzWith K φ)
    (hφρ : ∀ v, ρ < ‖v‖ → φ v = 0) :
    (∑ u ∈ A, φ (Sc C u)) * (((C.ℓ : ℝ)⁻¹) ^ Fintype.card c.Comp * ZLattice.covolume Γ) ≤
      (∫ x, φ x) + K * (∑ k, ‖Sc C (b0 k)‖) *
        (MeasureTheory.volume (Metric.closedBall (0 : c.V mult) (ρ + ∑ k, ‖Sc C (b0 k)‖))).toReal := by
  classical
  have hspan1 : Submodule.span ℤ (Set.range (b0.map (Sc C))) =
      Γ.map ((Sc C).toLinearMap.restrictScalars ℤ) := by
    rw [← AvgLat.map_span, hb0]
  let A' : Finset (c.V mult) := A.map (Sc C).toEquiv.toEmbedding
  have hA'mem : ∀ w ∈ A', w ∈ Submodule.span ℤ (Set.range (b0.map (Sc C))) := by
    intro w hw
    rw [hspan1]
    simp only [A', Finset.mem_map, Equiv.toEmbedding_apply] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    exact ⟨x, hA x hx, rfl⟩
  have hsum : ∑ w ∈ A', φ w = ∑ u ∈ A, φ (Sc C u) := by
    rw [Finset.sum_map]; rfl
  have key := AvgLat.sum_mul_vol_le (b0.map (Sc C)) A' hA'mem hφ0 hφK hφρ
  rw [hsum] at key
  have h1 := AvgLat.vol_fd_map_toReal b0 (Sc C)
  have h2 := AvgLat.covolume_span b0
  rw [hb0] at h2
  rw [h1, det_Sc C hmult, ← h2] at key
  simp only [Basis.map_apply] at key
  exact key

lemma hbig_of {N P κ ρ ℓ : ℝ} (hN : 0 ≤ N) (hP : 0 ≤ P) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hℓ : 1 ≤ ℓ)
    {a m A : ℕ} (ha0 : 1 ≤ a) (haA : a ≤ A) (hm : 2 ≤ m)
    (h1 : 1 ≤ N * P * (κ + 1) * (ρ + 1)) (hQ : ((N * P * (κ + 1) * (ρ + 1)) ^ A) ^ 2 < ℓ) :
    (N * P * (κ * (ρ * ℓ ^ ((1 : ℝ) / ((a * m : ℕ) : ℝ))))) ^ a < ℓ := by
  set B := N * P * (κ + 1) * (ρ + 1) with hB
  have hℓ0 : 0 < ℓ := by linarith
  have hB0 : N * P * κ * ρ ≤ B := by
    rw [hB]
    have : N * P * κ * ρ ≤ N * P * (κ + 1) * ρ := by
      apply mul_le_mul_of_nonneg_right _ hρ
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hN hP)
    exact this.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have ha : (0 : ℝ) < a := by exact_mod_cast ha0
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have e : (N * P * (κ * (ρ * ℓ ^ ((1 : ℝ) / ((a * m : ℕ) : ℝ))))) ^ a =
      (N * P * κ * ρ) ^ a * ℓ ^ ((1 : ℝ) / m) := by
    rw [show N * P * (κ * (ρ * ℓ ^ ((1 : ℝ) / ((a * m : ℕ) : ℝ)))) =
      (N * P * κ * ρ) * ℓ ^ ((1 : ℝ) / ((a * m : ℕ) : ℝ)) by ring, mul_pow, ← Real.rpow_natCast
      (ℓ ^ ((1 : ℝ) / ((a * m : ℕ) : ℝ))) a, ← Real.rpow_mul hℓ0.le]
    congr 2
    push_cast
    field_simp
  rw [e]
  have h2 : (N * P * κ * ρ) ^ a ≤ B ^ A :=
    (pow_le_pow_left₀ (by positivity) hB0 a).trans (pow_le_pow_right₀ h1 haA)
  have h3 : ℓ ^ ((1 : ℝ) / m) ≤ ℓ ^ ((1 : ℝ) / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le hℓ
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast hm
  have h4 : B ^ A < ℓ ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.lt_sqrt (pow_nonneg (by positivity) _)).2 hQ
  calc (N * P * κ * ρ) ^ a * ℓ ^ ((1 : ℝ) / m) ≤ B ^ A * ℓ ^ ((1 : ℝ) / 2) :=
        mul_le_mul h2 h3 (Real.rpow_nonneg hℓ0.le _) (pow_nonneg (by positivity) _)
    _ < ℓ ^ ((1 : ℝ) / 2) * ℓ ^ ((1 : ℝ) / 2) := mul_lt_mul_of_pos_right h4 (Real.rpow_pos_of_pos hℓ0 _)
    _ = ℓ := by rw [← Real.rpow_add hℓ0, add_halves, Real.rpow_one]

variable (c mult) in
lemma finrank_V_eq : finrank ℝ (c.V mult) = c.dS mult Finset.univ := by
  rw [← finrank_VS c mult Finset.univ]
  exact (LinearEquiv.ofTop _ (VS_univ c mult)).finrank_eq.symm

variable (c mult) in
lemma d_i_le (i : c.Comp) : c.adim i * mult i ≤ finrank ℝ (c.V mult) := by
  rw [finrank_V_eq]
  exact Finset.single_le_sum (f := fun i => c.adim i * mult i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

variable (c) in
lemma adim_le_prod (i : c.Comp) : c.adim i ≤ ∏ j, c.p j := by
  rw [adim_eq]
  calc ∏ j ∈ ntr c i, (c.p j - 1) ≤ ∏ j ∈ ntr c i, c.p j :=
        Finset.prod_le_prod (fun j _ => Nat.sub_le _ _)
    _ ≤ ∏ j, c.p j := Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
        (fun j _ _ => (c.prime j).one_lt.le)

lemma norm_Sc_le (hmult : ∀ i, 2 ≤ mult i) (x : c.V mult) :
    ‖Sc C x‖ ≤ (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) * ‖x‖ := by
  have := norm_scE_le c mult (lamL c mult C.ℓ) ((C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun i => by
      rw [abs_of_pos (lamL_pos C.hℓ.pos i)]
      exact lamL_le hmult C.hℓ.one_lt.le i (d_i_le c mult i)) (x : c.E mult)
  exact this

lemma norm_scS_le (hmult : ∀ i, 2 ≤ mult i) (S : Finset c.Comp) (x : c.VS mult S) :
    ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') x‖ ≤
      (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) * ‖x‖ := by
  have := norm_scE_le c mult (lamL c mult C.ℓ) ((C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun i => by
      rw [abs_of_pos (lamL_pos C.hℓ.pos i)]
      exact lamL_le hmult C.hℓ.one_lt.le i (d_i_le c mult i)) ((x : c.V mult) : c.E mult)
  exact this

lemma finite_short [DiscreteTopology Γ] (ρ : ℝ) :
    Set.Finite {u : c.V mult | u ∈ Γ ∧ ‖Sc C u‖ ≤ ρ} := by
  set κS := ‖LinearMap.toContinuousLinearMap ((Sc C).symm : c.V mult →ₗ[ℝ] c.V mult)‖
  have hclosed : IsClosed (Γ : Set (c.V mult)) := by
    have : DiscreteTopology Γ.toAddSubgroup := inferInstanceAs (DiscreteTopology Γ)
    show IsClosed (Γ.toAddSubgroup : Set (c.V mult))
    exact AddSubgroup.isClosed_of_discreteTopology
  refine (Metric.finite_isBounded_inter_isClosed (K := Metric.closedBall (0 : c.V mult) (κS * ρ))
    (s := (Γ : Set (c.V mult))) DiscreteTopology.isDiscrete Metric.isBounded_closedBall hclosed).subset ?_
  rintro u ⟨hu, hρu⟩
  refine ⟨?_, hu⟩
  rw [mem_closedBall_zero_iff]
  have h1 := (LinearMap.toContinuousLinearMap ((Sc C).symm : c.V mult →ₗ[ℝ] c.V mult)).le_opNorm (Sc C u)
  simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hρu (ContinuousLinearMap.opNorm_nonneg _))

lemma family_bounds [DiscreteTopology Γ] [IsZLattice ℝ Γ] (hmult : ∀ i, 2 ≤ mult i) {ρ ε : ℝ}
    {K : NNReal}
    (hbad : ∀ u ∈ Γ, ‖Sc C u‖ ≤ ρ → ∀ i, c.cproj mult i (u : c.E mult) ≠ 0 →
      ∃ κ, red c mult C.ℓ R.N C.θ ((R.T.symm u : c.V mult) : c.E mult) ⟨i, κ⟩ ≠ 0)
    (b0 : ∀ S : Finset c.Comp, Basis (Fin (finrank ℝ (c.VS mult S))) ℝ (c.VS mult S))
    (hb0 : ∀ S, Submodule.span ℤ (Set.range (b0 S)) = secLat c mult Γ S)
    {ιΓ : Type*} [Fintype ιΓ] (bΓ : Basis ιΓ ℝ (c.V mult)) (hbΓ : Submodule.span ℤ (Set.range bΓ) = Γ)
    (hsmallS : ∑ S ∈ Finset.univ.filter (fun S : Finset c.Comp => S.Nonempty ∧ S ≠ Finset.univ),
      K * (∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 S k)‖) *
        (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ +
          ∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 S k)‖))).toReal /
        c.secCovol mult Γ S ≤ ε)
    (hsmallF : K * (∑ k, ‖Sc C (bΓ k)‖) *
        (MeasureTheory.volume (Metric.closedBall (0 : c.V mult) (ρ + ∑ k, ‖Sc C (bΓ k)‖))).toReal /
        ZLattice.covolume Γ ≤ ε)
    (φ : c.V mult → ℝ) (hφ0 : ∀ v, 0 ≤ φ v) (hφK : LipschitzWith K φ) (hφρ : ∀ v, ρ < ‖v‖ → φ v = 0) :
    (∑ ω : Om C, ∑ᶠ v ∈ (LG C ω : Set (c.V mult)) ∩ c.full mult, φ v) ≤
        Fintype.card (Om C) * ((∫ x, φ x) / ZLattice.covolume Γ + ε) ∧
      (∑ ω : Om C, ∑ᶠ v ∈ (LG C ω : Set (c.V mult)) ∩ {v | v ≠ 0 ∧ v ∉ c.full mult}, φ v) ≤
        Fintype.card (Om C) * ((∑ S ∈ Finset.univ.filter (fun S : Finset c.Comp => S.Nonempty ∧ S ≠ Finset.univ),
          (∫ x : c.VS mult S, φ x) / c.secCovol mult Γ S) + ε) := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Finset (c.V mult), ∀ u, u ∈ F ↔ u ∈ Γ ∧ ‖Sc C u‖ ≤ ρ :=
    ⟨(finite_short C ρ).toFinset, fun u => by simp⟩
  have hΩ0 : (0 : ℝ) ≤ Fintype.card (Om C) := Nat.cast_nonneg _
  have hΓpos := ZLattice.covolume_pos Γ MeasureTheory.volume
  have hφS0 : ∀ u, 0 ≤ φ (Sc C u) := fun u => hφ0 _
  constructor
  · have h1 : ∀ ω : Om C, ∑ᶠ v ∈ (LG C ω : Set (c.V mult)) ∩ c.full mult, φ v =
        ∑ u ∈ (F.filter (fun u => supp u = Finset.univ)).filter (fun u => u ∈ kept C ω), φ (Sc C u) := by
      intro ω
      have := finsum_LG C ω F hF hφρ (fun v => v ∈ c.full mult)
      rw [Set.ofPred_mem_eq] at this
      rw [this, Finset.filter_filter]
      refine Finset.sum_congr (Finset.filter_congr (fun u _ => ?_)) (fun _ _ => rfl)
      rw [full_iff, supp_Sc]; tauto
    simp_rw [h1]
    have hA : ∀ u ∈ F.filter (fun u => supp u = Finset.univ), u ∈ Γ ∧ supp u = Finset.univ ∧
        ∀ i, c.cproj mult i (u : c.E mult) ≠ 0 →
          ∃ κ, red c mult C.ℓ R.N C.θ ((R.T.symm u : c.V mult) : c.E mult) ⟨i, κ⟩ ≠ 0 := by
      intro u hu
      rw [Finset.mem_filter, hF] at hu
      exact ⟨hu.1.1, hu.2, hbad u hu.1.1 hu.1.2⟩
    have h2 := sum_omega_le C _ _ hA (fun u => φ (Sc C u)) hφS0
    have h3 := riemann_full C hmult bΓ hbΓ (F.filter (fun u => supp u = Finset.univ))
      (fun u hu => (hA u hu).1) hφ0 hφK hφρ
    rw [Finset.card_univ] at h2
    set s := ∑ u ∈ F.filter (fun u => supp u = Finset.univ), φ (Sc C u)
    set x := ((C.ℓ : ℝ)⁻¹) ^ Fintype.card c.Comp
    have hx : 0 < x := by have := C.hℓ.pos; positivity
    set e := K * (∑ k, ‖Sc C (bΓ k)‖) *
        (MeasureTheory.volume (Metric.closedBall (0 : c.V mult) (ρ + ∑ k, ‖Sc C (bΓ k)‖))).toReal
    have h4 : x * s ≤ (∫ x, φ x) / ZLattice.covolume Γ + ε := by
      have : x * s ≤ ((∫ x, φ x) + e) / ZLattice.covolume Γ := by
        rw [le_div_iff₀ hΓpos]; nlinarith
      rw [add_div] at this
      linarith
    calc _ ≤ Fintype.card (Om C) * x * s := h2
      _ = Fintype.card (Om C) * (x * s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hΩ0
  · set Aset := Finset.univ.filter (fun S : Finset c.Comp => S.Nonempty ∧ S ≠ Finset.univ) with hAset
    have h1 : ∀ ω : Om C, ∑ᶠ v ∈ (LG C ω : Set (c.V mult)) ∩ {v | v ≠ 0 ∧ v ∉ c.full mult}, φ v =
        ∑ S ∈ Aset, ∑ u ∈ (F.filter (fun u => supp u = S)).filter (fun u => u ∈ kept C ω), φ (Sc C u) := by
      intro ω
      rw [finsum_LG C ω F hF hφρ (fun v => v ≠ 0 ∧ v ∉ c.full mult)]
      rw [← Finset.sum_fiberwise_of_maps_to (t := Aset) (g := supp)]
      · refine Finset.sum_congr rfl (fun S hS => Finset.sum_congr ?_ (fun _ _ => rfl))
        ext u
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hF', hk, _⟩, hS'⟩; exact ⟨⟨hF', hS'⟩, hk⟩
        · rintro ⟨⟨hF', hS'⟩, hk⟩
          refine ⟨⟨hF', hk, ?_⟩, hS'⟩
          rw [ne_zero_iff, full_iff, supp_Sc, hS']
          exact (Finset.mem_filter.1 hS).2
      · intro u hu
        rw [Finset.mem_filter] at hu
        obtain ⟨_, _, hne, hnf⟩ := hu
        rw [ne_zero_iff, supp_Sc] at hne
        rw [full_iff, supp_Sc] at hnf
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hne, hnf⟩
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hS : ∀ S ∈ Aset, ∑ ω : Om C, ∑ u ∈ (F.filter (fun u => supp u = S)).filter
        (fun u => u ∈ kept C ω), φ (Sc C u) ≤
        Fintype.card (Om C) * (((∫ x : c.VS mult S, φ x) +
          K * (∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 S k)‖) *
          (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ +
            ∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 S k)‖))).toReal) /
          c.secCovol mult Γ S) := by
      intro S _
      have hA : ∀ u ∈ F.filter (fun u => supp u = S), u ∈ Γ ∧ supp u = S ∧
          ∀ i, c.cproj mult i (u : c.E mult) ≠ 0 →
            ∃ κ, red c mult C.ℓ R.N C.θ ((R.T.symm u : c.V mult) : c.E mult) ⟨i, κ⟩ ≠ 0 := by
        intro u hu
        rw [Finset.mem_filter, hF] at hu
        exact ⟨hu.1.1, hu.2, hbad u hu.1.1 hu.1.2⟩
      have h2 := sum_omega_le C _ _ hA (fun u => φ (Sc C u)) hφS0
      have h3 := riemann_S C hmult S (b0 S) (hb0 S) (F.filter (fun u => supp u = S))
        (fun u hu => ⟨(hA u hu).1, mem_VS_of_supp u S (hA u hu).2.1.le⟩) hφ0 hφK hφρ
      have hsec := R.secCovol_pos S
      have hx : 0 < ((C.ℓ : ℝ)⁻¹) ^ S.card := by have := C.hℓ.pos; positivity
      calc _ ≤ Fintype.card (Om C) * ((C.ℓ : ℝ)⁻¹) ^ S.card *
            ∑ u ∈ F.filter (fun u => supp u = S), φ (Sc C u) := h2
        _ = Fintype.card (Om C) * (((C.ℓ : ℝ)⁻¹) ^ S.card *
            ∑ u ∈ F.filter (fun u => supp u = S), φ (Sc C u)) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hΩ0
          rw [le_div_iff₀ hsec]
          nlinarith
    refine (Finset.sum_le_sum hS).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hΩ0
    simp_rw [add_div]
    rw [Finset.sum_add_distrib]
    linarith

end AvgAux
end X
end SpherePack
