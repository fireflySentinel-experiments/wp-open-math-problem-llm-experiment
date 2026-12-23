module

public import SpherePack.AvgMainX2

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

lemma small_errs [DiscreteTopology Γ] [IsZLattice ℝ Γ] (hmult : ∀ i, 2 ≤ mult i)
    (b0 : ∀ S : Finset c.Comp, Basis (Fin (finrank ℝ (c.VS mult S))) ℝ (c.VS mult S))
    {ιΓ : Type*} [Fintype ιΓ] (bΓ : Basis ιΓ ℝ (c.V mult)) {ρ ε : ℝ} (_hρ : 0 ≤ ρ) (K : NNReal)
    (hS1 : ∀ S, (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) * (∑ k, ‖b0 S k‖) ≤ 1)
    (hF1 : (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) * (∑ k, ‖bΓ k‖) ≤ 1)
    (hS2 : (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) * (∑ S : Finset c.Comp,
      K * (∑ k, ‖b0 S k‖) * (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ + 1))).toReal /
        c.secCovol mult Γ S) ≤ ε)
    (hF2 : (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) * (K * (∑ k, ‖bΓ k‖) *
      (MeasureTheory.volume (Metric.closedBall (0 : c.V mult) (ρ + 1))).toReal / ZLattice.covolume Γ) ≤ ε) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset c.Comp => S.Nonempty ∧ S ≠ Finset.univ),
      K * (∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 S k)‖) *
        (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ +
          ∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 S k)‖))).toReal /
        c.secCovol mult Γ S ≤ ε) ∧
    (K * (∑ k, ‖Sc C (bΓ k)‖) *
        (MeasureTheory.volume (Metric.closedBall (0 : c.V mult) (ρ + ∑ k, ‖Sc C (bΓ k)‖))).toReal /
        ZLattice.covolume Γ ≤ ε) := by
  set Λ := (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) with hΛ
  have hΛ0 : 0 ≤ Λ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hΓpos := ZLattice.covolume_pos Γ MeasureTheory.volume
  constructor
  · have hterm : ∀ S : Finset c.Comp,
        K * (∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 S k)‖) *
          (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ +
            ∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 S k)‖))).toReal /
          c.secCovol mult Γ S ≤
        Λ * (K * (∑ k, ‖b0 S k‖) * (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ + 1))).toReal /
          c.secCovol mult Γ S) := by
      intro S
      have hsec := R.secCovol_pos S
      have hδ : ∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 S k)‖ ≤
          Λ * ∑ k, ‖b0 S k‖ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun k _ => norm_scS_le C hmult S _)
      have hδ1 := hδ.trans (hS1 S)
      have hvol : (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ +
            ∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 S k)‖))).toReal ≤
          (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ + 1))).toReal :=
        ENNReal.toReal_mono measure_closedBall_lt_top.ne
          (MeasureTheory.measure_mono (Metric.closedBall_subset_closedBall (by linarith)))
      rw [div_le_iff₀ hsec, mul_div_assoc', div_mul_cancel₀ _ hsec.ne']
      have hv0 : 0 ≤ (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ +
            ∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 S k)‖))).toReal :=
        ENNReal.toReal_nonneg
      calc _ ≤ K * (Λ * ∑ k, ‖b0 S k‖) * (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ + 1))).toReal := by
            gcongr
        _ = _ := by ring
    calc _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset c.Comp => S.Nonempty ∧ S ≠ Finset.univ),
          Λ * (K * (∑ k, ‖b0 S k‖) * (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ + 1))).toReal /
            c.secCovol mult Γ S) := Finset.sum_le_sum (fun S _ => hterm S)
      _ ≤ ∑ S : Finset c.Comp,
          Λ * (K * (∑ k, ‖b0 S k‖) * (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ + 1))).toReal /
            c.secCovol mult Γ S) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro S _ _
          have := R.secCovol_pos S
          have : 0 ≤ ∑ k, ‖b0 S k‖ := Finset.sum_nonneg (fun k _ => norm_nonneg _)
          positivity
      _ = Λ * ∑ S : Finset c.Comp, K * (∑ k, ‖b0 S k‖) *
            (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ + 1))).toReal /
            c.secCovol mult Γ S := by rw [Finset.mul_sum]
      _ ≤ ε := hS2
  · have hδ : ∑ k, ‖Sc C (bΓ k)‖ ≤ Λ * ∑ k, ‖bΓ k‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun k _ => norm_Sc_le C hmult _)
    have hδ1 := hδ.trans hF1
    have hvol : (MeasureTheory.volume (Metric.closedBall (0 : c.V mult) (ρ + ∑ k, ‖Sc C (bΓ k)‖))).toReal ≤
        (MeasureTheory.volume (Metric.closedBall (0 : c.V mult) (ρ + 1))).toReal :=
      ENNReal.toReal_mono measure_closedBall_lt_top.ne
        (MeasureTheory.measure_mono (Metric.closedBall_subset_closedBall (by linarith)))
    refine le_trans ?_ hF2
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hΓpos.le
    have hv0 : 0 ≤ (MeasureTheory.volume (Metric.closedBall (0 : c.V mult) (ρ + ∑ k, ‖Sc C (bΓ k)‖))).toReal :=
      ENNReal.toReal_nonneg
    calc _ ≤ K * (Λ * ∑ k, ‖bΓ k‖) * (MeasureTheory.volume (Metric.closedBall (0 : c.V mult) (ρ + 1))).toReal := by
          gcongr
      _ = _ := by ring

theorem avgHyp_main (hmult : ∀ i, 2 ≤ mult i) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (hrat : c.IsRatLattice mult Γ)
    (hcov : ZLattice.covolume Γ = finrank ℝ (c.V mult) * vball (finrank ℝ (c.V mult)))
    (hprop : ∑ S ∈ Finset.univ.filter (fun S : Finset c.Comp => S.Nonempty ∧ S ≠ Finset.univ),
        vball (c.dS mult S) / c.secCovol mult Γ S ≤ 1 / (finrank ℝ (c.V mult) : ℝ) ^ 3) :
    AveragingBound (Multiplicative c.Grp) (c.actV mult) (c.full mult)
      (1 / (finrank ℝ (c.V mult) : ℝ) ^ 3) := by
  obtain ⟨Γr, N, T, hN, hZ, hZ', hG, hTG, hTc, hΓ⟩ := hrat
  let R : RatData c mult Γ := ⟨Γr, N, T, hN, hZ, hZ', hG, hTG, hTc, hΓ⟩
  refine ⟨{S : Finset c.Comp // S.Nonempty ∧ S ≠ Finset.univ},
    Subtype.fintype (fun S : Finset c.Comp => S.Nonempty ∧ S ≠ Finset.univ),
    fun α => c.VS mult α.1, fun α => c.secCovol mult Γ α.1,
    fun α => R.secCovol_pos α.1, fun α => ?_, ?_, ?_⟩
  · rw [finrank_VS]; exact dS_pos c mult hmult α.1 α.2.1
  · simp_rw [finrank_VS]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun S : Finset c.Comp => S.Nonempty ∧ S ≠ Finset.univ))
      (fun S => by simp) (fun S => vball (c.dS mult S) / c.secCovol mult Γ S)]
    exact hprop
  intro ρ ε hρ hε K
  have hd : 0 < finrank ℝ (c.V mult) := by
    rw [finrank_V_eq]; exact dS_pos c mult hmult _ Finset.univ_nonempty
  have hdR : (0 : ℝ) < finrank ℝ (c.V mult) := by exact_mod_cast hd

  obtain ⟨κT, hκT0, hκT⟩ : ∃ κT : ℝ, 0 ≤ κT ∧ ∀ y : c.V mult, ‖R.T.symm y‖ ≤ κT * ‖y‖ :=
    ⟨_, ContinuousLinearMap.opNorm_nonneg _, fun y =>
      (LinearMap.toContinuousLinearMap (R.T.symm : c.V mult →ₗ[ℝ] c.V mult)).le_opNorm y⟩

  have hb0 : ∀ S : Finset c.Comp, ∃ b : Basis (Fin (finrank ℝ (c.VS mult S))) ℝ (c.VS mult S),
      Submodule.span ℤ (Set.range b) = secLat c mult Γ S := by
    intro S
    have := secLat_discrete (c := c) (mult := mult) (Γ := Γ) S
    have := R.secLat_isZLattice S
    let b := (Module.Free.chooseBasis ℤ (secLat c mult Γ S)).ofZLatticeBasis ℝ (secLat c mult Γ S)
    refine ⟨b.reindex (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm), ?_⟩
    rw [Basis.range_reindex]
    exact (Module.Free.chooseBasis ℤ (secLat c mult Γ S)).ofZLatticeBasis_span ℝ (secLat c mult Γ S)
  choose b0 hb0 using hb0
  obtain ⟨bΓ, hbΓ⟩ : ∃ b : Basis (Module.Free.ChooseBasisIndex ℤ Γ) ℝ (c.V mult),
      Submodule.span ℤ (Set.range b) = Γ :=
    ⟨_, (Module.Free.chooseBasis ℤ Γ).ofZLatticeBasis_span ℝ Γ⟩

  obtain ⟨Bsum, hBsum⟩ : ∃ x : ℝ, x = ∑ S : Finset c.Comp, ∑ k, ‖b0 S k‖ := ⟨_, rfl⟩
  obtain ⟨BΓ, hBΓ⟩ : ∃ x : ℝ, x = ∑ k, ‖bΓ k‖ := ⟨_, rfl⟩
  obtain ⟨C1, hC1⟩ : ∃ x : ℝ, x = ∑ S : Finset c.Comp,
      K * (∑ k, ‖b0 S k‖) * (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ + 1))).toReal /
        c.secCovol mult Γ S := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ x : ℝ, x = K * (∑ k, ‖bΓ k‖) *
      (MeasureTheory.volume (Metric.closedBall (0 : c.V mult) (ρ + 1))).toReal / ZLattice.covolume Γ :=
    ⟨_, rfl⟩
  have hΓpos := ZLattice.covolume_pos Γ MeasureTheory.volume
  have hBs0 : ∀ S : Finset c.Comp, 0 ≤ ∑ k, ‖b0 S k‖ := fun S => Finset.sum_nonneg (fun k _ => norm_nonneg _)
  have hBsum0 : 0 ≤ Bsum := hBsum ▸ Finset.sum_nonneg (fun S _ => hBs0 S)
  have hBΓ0 : 0 ≤ BΓ := hBΓ ▸ Finset.sum_nonneg (fun k _ => norm_nonneg _)
  have hC10 : 0 ≤ C1 := hC1 ▸ Finset.sum_nonneg (fun S _ => div_nonneg
    (mul_nonneg (mul_nonneg K.coe_nonneg (hBs0 S)) ENNReal.toReal_nonneg) (R.secCovol_pos S).le)
  have hC20 : 0 ≤ C2 := hC2 ▸ div_nonneg (mul_nonneg (mul_nonneg K.coe_nonneg
    (Finset.sum_nonneg (fun k _ => norm_nonneg _))) ENNReal.toReal_nonneg) hΓpos.le
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (min (1 / (Bsum + 1)) (1 / (BΓ + 1))) (min (ε / (C1 + 1)) (ε / (C2 + 1))) :=
    ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    refine lt_min (lt_min (div_pos one_pos (by linarith)) (div_pos one_pos (by linarith)))
      (lt_min (div_pos hε (by linarith)) (div_pos hε (by linarith)))
  obtain ⟨Amax, hAmax⟩ : ∃ n : ℕ, n = ∏ j, c.p j := ⟨_, rfl⟩
  obtain ⟨Bq, hBq⟩ : ∃ x : ℝ, x = (N : ℝ) * (Fintype.card c.Pt : ℝ) * (κT + 1) * (ρ + 1) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ x : ℝ, x = (Bq ^ Amax) ^ 2 := ⟨_, rfl⟩

  have hev : ∀ᶠ ℓ : ℕ in Filter.atTop, (ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) < η := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ))) Filter.atTop
        (nhds 0) := by
      have := tendsto_rpow_neg_atTop (y := 1 / (finrank ℝ (c.V mult) : ℝ)) (by positivity)
      simpa [neg_div] using this
    exact (h1.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hη0)
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.1 hev
  have hP0 : Amax ≠ 0 := hAmax ▸ Finset.prod_ne_zero_iff.2 (fun j _ => (c.prime j).ne_zero)
  obtain ⟨ℓ, hℓp, hℓgt, hℓmod⟩ := Nat.exists_prime_gt_modEq_one (L0 + ⌈Q⌉₊ + N + Amax) hP0
  have : Fact ℓ.Prime := ⟨hℓp⟩
  have hℓL0 : L0 ≤ ℓ := by omega
  have hℓQ : Q < ℓ := lt_of_le_of_lt (Nat.le_ceil Q) (by exact_mod_cast (show ⌈Q⌉₊ < ℓ by omega))
  have hNℓ : N < ℓ := by omega
  have hpℓ : ∀ j, c.p j < ℓ := fun j => lt_of_le_of_lt
    (hAmax ▸ Finset.single_le_prod (fun j _ => (c.prime j).one_lt.le) (Finset.mem_univ j)) (by omega)
  have hP0dvd : Amax ∣ ℓ - 1 := (Nat.modEq_iff_dvd' hℓp.one_lt.le).1 hℓmod.symm
  have hdvd : ∀ i, AvgNT.mJ c.p (ntr c i) ∣ ℓ - 1 := by
    intro i
    refine dvd_trans ?_ hP0dvd
    rw [hAmax]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
  choose θ hθ using fun i => exists_prim ℓ (AvgNT.mJ c.p (ntr c i)) (hdvd i)
  let C : Choice R := ⟨ℓ, hℓp, θ, hθ, hNℓ, hpℓ⟩
  have hΛ : (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) < η := hL0 ℓ hℓL0
  have hΛ0 : 0 ≤ (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _

  have hbad : ∀ u ∈ Γ, ‖Sc C u‖ ≤ ρ → ∀ i, c.cproj mult i (u : c.E mult) ≠ 0 →
      ∃ κ, red c mult C.ℓ R.N C.θ ((R.T.symm u : c.V mult) : c.E mult) ⟨i, κ⟩ ≠ 0 := by
    intro u hu hρu i hi
    refine red_short C hmult κT hκT0 hκT ρ hρ.le (fun i => ?_) u hu hρu i hi
    have hP1 : (1 : ℝ) ≤ (Fintype.card c.Pt : ℝ) := by exact_mod_cast Fintype.card_pos
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hB1 : 1 ≤ Bq := by
      rw [hBq]
      have h1 : (1 : ℝ) ≤ κT + 1 := by linarith
      have h2 : (1 : ℝ) ≤ ρ + 1 := by linarith
      calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
        _ ≤ _ := by gcongr
    have hQ' : ((N * (Fintype.card c.Pt : ℝ) * (κT + 1) * (ρ + 1)) ^ Amax) ^ 2 < (C.ℓ : ℝ) := by
      rw [← hBq, ← hQ]; exact hℓQ
    exact hbig_of (by positivity) (by positivity) hκT0 hρ.le (by exact_mod_cast hℓp.one_lt.le)
      (adim_pos c i) (hAmax ▸ adim_le_prod c i) (hmult i) (hBq ▸ hB1) hQ'

  have hη1 : (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) ≤ 1 / (Bsum + 1) :=
    hΛ.le.trans (hη ▸ (min_le_left _ _).trans (min_le_left _ _))
  have hη2 : (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) ≤ 1 / (BΓ + 1) :=
    hΛ.le.trans (hη ▸ (min_le_left _ _).trans (min_le_right _ _))
  have hη3 : (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) ≤ ε / (C1 + 1) :=
    hΛ.le.trans (hη ▸ (min_le_right _ _).trans (min_le_left _ _))
  have hη4 : (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) ≤ ε / (C2 + 1) :=
    hΛ.le.trans (hη ▸ (min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hsmallS, hsmallF⟩ := small_errs C hmult b0 bΓ (ε := ε) hρ.le K
    (fun S => by
      have h1 : ∑ k, ‖b0 S k‖ ≤ Bsum := hBsum ▸ Finset.single_le_sum (f := fun S => ∑ k, ‖b0 S k‖)
        (fun S _ => hBs0 S) (Finset.mem_univ S)
      rw [le_div_iff₀ (by linarith)] at hη1
      nlinarith [hBs0 S])
    (by
      rw [le_div_iff₀ (by linarith)] at hη2
      rw [← hBΓ]; nlinarith)
    (by
      rw [le_div_iff₀ (by linarith)] at hη3
      rw [← hC1]; nlinarith)
    (by
      rw [le_div_iff₀ (by linarith)] at hη4
      rw [← hC2]; nlinarith)

  refine ⟨Om C, inferInstance, Om_nonempty C hmult, LG C, fun ω => (LG_props C hmult ω).1,
    fun ω => (LG_props C hmult ω).2.trans hcov, fun ω g v hv => LG_act C ω g v hv, ?_⟩
  intro φ hφ0 hφK hφρ
  obtain ⟨hfull, hnf⟩ := family_bounds C hmult hbad b0 hb0 bΓ hbΓ hsmallS hsmallF φ hφ0 hφK hφρ
  refine ⟨?_, ?_⟩
  · rw [hcov] at hfull; exact hfull
  · rw [Finset.sum_subtype (p := fun S : Finset c.Comp => S.Nonempty ∧ S ≠ Finset.univ)
      (Finset.univ.filter (fun S : Finset c.Comp => S.Nonempty ∧ S ≠ Finset.univ))
      (fun S => by simp) (fun S => (∫ x : c.VS mult S, φ x) / c.secCovol mult Γ S)] at hnf
    exact hnf

end AvgAux
end X
end SpherePack
