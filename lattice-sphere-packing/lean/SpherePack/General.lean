module

public import SpherePack.Packing
public import SpherePack.GenCount

@[expose] public section

open MeasureTheory Module Real Metric Filter
noncomputable section
namespace SpherePack

structure BallPacking (d : ℕ) where
  r : ℝ
  r_pos : 0 < r
  centers : Set (EuclideanSpace ℝ (Fin d))
  sep : ∀ x ∈ centers, ∀ y ∈ centers, x ≠ y → 2 * r ≤ dist x y

def BallPacking.density {d : ℕ} (P : BallPacking d) : ENNReal :=
  limsup (fun R : ℝ => volume ((⋃ x ∈ P.centers, ball x P.r) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) R) /
    volume (ball (0 : EuclideanSpace ℝ (Fin d)) R)) atTop

def packingDensity (d : ℕ) : ENNReal := ⨆ P : BallPacking d, P.density

structure FullRankLattice (d : ℕ) where
  L : Submodule ℤ (EuclideanSpace ℝ (Fin d))
  [discrete : DiscreteTopology L]
  [isLattice : IsZLattice ℝ L]

def FullRankLattice.lambda1 {d : ℕ} (P : FullRankLattice d) : ℝ :=
  sInf {t : ℝ | ∃ v ∈ P.L, v ≠ 0 ∧ t = ‖v‖}

def unitBallVolume (d : ℕ) : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

def FullRankLattice.ratio {d : ℕ} (P : FullRankLattice d) : ℝ :=
  unitBallVolume d * P.lambda1 ^ d / ZLattice.covolume P.L

def latticeDensity (d : ℕ) : ℝ := (⨆ P : FullRankLattice d, P.ratio) / 2 ^ d

lemma FullRankLattice.exists_ne_zero {d : ℕ} (hd : 0 < d) (P : FullRankLattice d) :
    ∃ v ∈ P.L, v ≠ 0 := by
  have := P.discrete
  have := P.isLattice
  by_contra h
  push Not at h
  have hbot : (P.L : Set (EuclideanSpace ℝ (Fin d))) ⊆ {0} := fun v hv => h v hv
  have h1 : Submodule.span ℝ (P.L : Set (EuclideanSpace ℝ (Fin d))) ≤ ⊥ := by
    rw [Submodule.span_le]
    intro v hv
    simpa using hbot hv
  rw [IsZLattice.span_top] at h1
  have := GenAux.nontrivial_of_pos hd
  exact top_ne_bot (le_bot_iff.mp h1)

lemma FullRankLattice.lambda1_pos {d : ℕ} (hd : 0 < d) (P : FullRankLattice d) :
    0 < P.lambda1 := by
  have := P.discrete
  have := P.isLattice
  have hopen : IsOpen ({0} : Set P.L) := isOpen_discrete _
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 rfl
  refine lt_of_lt_of_le hε (le_csInf ?_ ?_)
  · obtain ⟨v, hv, hv0⟩ := P.exists_ne_zero hd
    exact ⟨‖v‖, v, hv, hv0, rfl⟩
  · rintro t ⟨v, hv, hv0, rfl⟩
    by_contra hlt
    rw [not_le] at hlt
    have hmem : (⟨v, hv⟩ : P.L) ∈ Metric.ball (0 : P.L) ε := by
      rw [mem_ball_zero_iff]
      exact hlt
    have := hball hmem
    exact hv0 (by simpa using congrArg Subtype.val this)

lemma FullRankLattice.le_norm {d : ℕ} (P : FullRankLattice d) {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ P.L) (hv0 : v ≠ 0) : P.lambda1 ≤ ‖v‖ :=
  csInf_le ⟨0, by rintro t ⟨w, -, -, rfl⟩; exact norm_nonneg w⟩ ⟨v, hv, hv0, rfl⟩

lemma volume_ball_half_toReal' {d : ℕ} (hd : 0 < d) :
    (volume (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))).toReal = (1 / 2) ^ d * unitBallVolume d := by
  have := GenAux.nontrivial_of_pos hd
  rw [Measure.addHaar_ball volume _ (by norm_num), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    finrank_euclideanSpace_fin]
  rfl

lemma exists_packing_of_fullRank {d : ℕ} (hd : 0 < d) (P : FullRankLattice d) :
    ∃ Q : LatticePacking d, Q.density = P.ratio / 2 ^ d := by
  have := P.discrete
  have := P.isLattice
  have hapos := P.lambda1_pos hd
  set a := P.lambda1 with ha
  let φ : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin d)) a hapos.ne').toContinuousLinearEquiv
  have hφ : ∀ x, φ x = a • x := fun x => rfl
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := ENNReal.ofReal (a ^ d) • volume
  have hνhaar : ν.IsAddHaarMeasure := by
    refine Measure.IsAddHaarMeasure.smul _ ?_ ?_
    · simpa using pow_pos hapos d
    · exact ENNReal.ofReal_ne_top
  have hmp : MeasurePreserving φ ν volume := by
    refine ⟨φ.continuous.measurable, ?_⟩
    have h1 : (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = fun x => a • x :=
      funext hφ
    rw [Measure.map_smul, h1, Measure.map_addHaar_smul volume hapos.ne', smul_smul,
      finrank_euclideanSpace_fin, ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
      mul_inv_cancel₀ (pow_pos hapos d).ne', ENNReal.ofReal_one, one_smul]
    exact φ.continuous.measurable.aemeasurable
  have hcov := ZLattice.covolume_comap P.L volume ν hmp
  have hscale : ZLattice.covolume (ZLattice.comap ℝ P.L φ.toLinearMap) ν =
      a ^ d * ZLattice.covolume (ZLattice.comap ℝ P.L φ.toLinearMap) volume := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ ν
        (ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ (ZLattice.comap ℝ P.L φ.toLinearMap)) ν),
      ZLattice.covolume_eq_measure_fundamentalDomain _ volume
        (ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ (ZLattice.comap ℝ P.L φ.toLinearMap)) volume)]
    simp only [measureReal_def, ν, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_pos hapos d).le]
  refine ⟨{ L := ZLattice.comap ℝ P.L φ.toLinearMap
            discrete := inferInstance
            isLattice := inferInstance
            sep := ?_ }, ?_⟩
  · intro v hv hv0
    have hv' : a • v ∈ P.L := hv
    have hne : a • v ≠ 0 := smul_ne_zero hapos.ne' hv0
    have := P.le_norm hv' hne
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hapos] at this
    nlinarith
  · have hpos := ZLattice.covolume_pos P.L (volume : Measure (EuclideanSpace ℝ (Fin d)))
    have hcv : ZLattice.covolume (ZLattice.comap ℝ P.L φ.toLinearMap) volume =
        ZLattice.covolume P.L volume / a ^ d := by
      rw [eq_div_iff (pow_pos hapos d).ne', mul_comm, ← hscale, hcov]
    unfold LatticePacking.density FullRankLattice.ratio
    show (volume (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))).toReal /
      ZLattice.covolume (ZLattice.comap ℝ P.L φ.toLinearMap) volume = _
    rw [hcv, volume_ball_half_toReal' hd]
    field_simp
    have h2 : ((1 : ℝ) / 2) ^ d * 2 ^ d = 1 := by rw [← mul_pow]; norm_num
    rw [← ha]
    linear_combination (unitBallVolume d * a ^ d) * h2

lemma ratio_le_two_pow {d : ℕ} (hd : 0 < d) (P : FullRankLattice d) : P.ratio / 2 ^ d ≤ 1 := by
  obtain ⟨Q, hQ⟩ := exists_packing_of_fullRank hd P
  rw [← hQ]
  exact density_le_one Q

lemma FullRankLattice.ratio_nonneg {d : ℕ} (P : FullRankLattice d) : 0 ≤ P.ratio := by
  have := P.discrete
  have := P.isLattice
  have h1 : 0 ≤ P.lambda1 := Real.sInf_nonneg (by rintro t ⟨v, -, -, rfl⟩; exact norm_nonneg v)
  have h2 := ZLattice.covolume_pos P.L (volume : Measure (EuclideanSpace ℝ (Fin d)))
  unfold FullRankLattice.ratio unitBallVolume
  positivity

lemma LatticePacking.density_nonneg {d : ℕ} (P : LatticePacking d) : 0 ≤ P.density := by
  have := P.discrete
  have := P.isLattice
  have h2 := ZLattice.covolume_pos P.L (volume : Measure (EuclideanSpace ℝ (Fin d)))
  unfold LatticePacking.density
  positivity

lemma latticeDensity_eq_normLatticeDensity (d : ℕ) (hd : 0 < d) :
    latticeDensity d = normLatticeDensity d := by
  have hbdd : BddAbove (Set.range fun P : FullRankLattice d => P.ratio) :=
    ⟨2 ^ d, by
      rintro _ ⟨P, rfl⟩
      have := ratio_le_two_pow hd P
      rwa [div_le_iff₀ (by positivity), one_mul] at this⟩
  have hn0 : 0 ≤ normLatticeDensity d := Real.iSup_nonneg (fun Q => Q.density_nonneg)
  have hl0 : 0 ≤ (⨆ P : FullRankLattice d, P.ratio) := Real.iSup_nonneg (fun P => P.ratio_nonneg)
  unfold latticeDensity
  apply le_antisymm
  · rw [div_le_iff₀ (by positivity)]
    refine Real.iSup_le (fun P => ?_) (by positivity)
    obtain ⟨Q, hQ⟩ := exists_packing_of_fullRank hd P
    have h1 : P.ratio / 2 ^ d ≤ normLatticeDensity d :=
      hQ ▸ le_ciSup (normLatticeDensity_bddAbove d) Q
    rwa [div_le_iff₀ (by positivity)] at h1
  · refine Real.iSup_le (fun Q => ?_) (by positivity)
    rw [le_div_iff₀ (by positivity)]
    have := Q.discrete
    have := Q.isLattice
    let P : FullRankLattice d := ⟨Q.L⟩
    refine le_trans ?_ (le_ciSup hbdd P)
    have hpos := ZLattice.covolume_pos Q.L (volume : Measure (EuclideanSpace ℝ (Fin d)))
    have hl : 1 ≤ P.lambda1 := by
      refine le_csInf ?_ ?_
      · obtain ⟨v, hv, hv0⟩ := P.exists_ne_zero hd
        exact ⟨‖v‖, v, hv, hv0, rfl⟩
      · rintro t ⟨v, hv, hv0, rfl⟩
        exact Q.sep v hv hv0
    have hκ : 0 ≤ unitBallVolume d := ENNReal.toReal_nonneg
    unfold LatticePacking.density FullRankLattice.ratio
    rw [volume_ball_half_toReal' hd]
    have hp : 1 ≤ P.lambda1 ^ d := one_le_pow₀ hl
    show (1 / 2) ^ d * unitBallVolume d / ZLattice.covolume Q.L * 2 ^ d ≤
      unitBallVolume d * P.lambda1 ^ d / ZLattice.covolume Q.L
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpos]
    calc (1 / 2) ^ d * unitBallVolume d * 2 ^ d = unitBallVolume d := by
          have h2 : ((1 : ℝ) / 2) ^ d * 2 ^ d = 1 := by rw [← mul_pow]; norm_num
          linear_combination unitBallVolume d * h2
      _ ≤ unitBallVolume d * P.lambda1 ^ d := le_mul_of_one_le_right hκ hp

theorem latticeDensity_le_packingDensity (d : ℕ) (hd : 0 < d) :
    ENNReal.ofReal (latticeDensity d) ≤ packingDensity d := by
  rw [latticeDensity_eq_normLatticeDensity d hd]
  by_cases htop : packingDensity d = ⊤
  · rw [htop]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal htop]
  refine Real.iSup_le (fun P => ?_) ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_le_iff_le_toReal htop]
  have := P.discrete
  have := P.isLattice
  let Q : BallPacking d :=
    { r := 1 / 2
      r_pos := by norm_num
      centers := (P.L : Set (EuclideanSpace ℝ (Fin d)))
      sep := fun x hx y hy hxy => by
        rw [dist_eq_norm, mul_one_div_cancel two_ne_zero]
        exact P.sep (x - y) (sub_mem hx hy) (sub_ne_zero.mpr hxy) }
  calc ENNReal.ofReal P.density ≤ Q.density := GenAux.le_limsup_lattice hd P.L P.sep
    _ ≤ packingDensity d := le_iSup (fun Q : BallPacking d => Q.density) Q

end SpherePack
