module

public import SpherePack.AvgLat

@[expose] public section

open Module MeasureTheory Filter Topology Metric ZSpan
noncomputable section
namespace SpherePack.AvgLat

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem finite_active (L : Submodule ℤ W) [DiscreteTopology L] (φ : W → ℝ)
    (R : ℝ) (hR : ∀ x, R ≤ ‖x‖ → φ x = 0) :
    ((L : Set W) ∩ Function.support φ).Finite := by
  have hc : IsClosed (L : Set W) := by
    have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    exact AddSubgroup.isClosed_of_discreteTopology (U := L.toAddSubgroup)
  refine (Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
    (Metric.isBounded_closedBall (x := (0 : W)) (r := R)) hc).subset ?_
  rintro x ⟨hx, h⟩
  exact ⟨mem_closedBall_zero_iff.mpr (le_of_not_gt fun hgt => h (hR x hgt.le)), hx⟩

variable [MeasurableSpace W] [BorelSpace W]

private theorem floor_integral {ι : Type} [Fintype ι] (e : Basis ι ℝ W)
    (φ : W → ℝ) (R : ℝ) (hR : ∀ x, R ≤ ‖x‖ → φ x = 0) :
    Integrable (fun x => φ (floor e x)) ∧
    (∫ x, φ (floor e x)) = (volume (fundamentalDomain e)).toReal *
      ∑ᶠ w ∈ (Submodule.span ℤ (Set.range e) : Set W), φ w := by
  classical
  let L := Submodule.span ℤ (Set.range e)
  let A := (finite_active L φ R hR).toFinset
  have hA (w : W) : w ∈ A ↔ w ∈ L ∧ φ w ≠ 0 := by
    simp only [A, Set.Finite.mem_toFinset, Set.mem_inter_iff, Function.mem_support, SetLike.mem_coe]
  let T (w : W) := (tr e w).indicator (fun _ => φ w)
  have hT (w : W) : Integrable (T w) := by
    apply (integrable_indicator_iff (measurableSet_tr e w)).mpr
    refine integrableOn_const ?_
    rw [volume_tr]
    exact (fundamentalDomain_isBounded e).measure_lt_top.ne
  have hs : (fun x => φ (floor e x)) = fun x => ∑ w ∈ A, T w x := by
    funext x
    let u : W := floor e x
    have hu : x ∈ tr e u := fract_mem_fundamentalDomain e x
    rw [Finset.sum_eq_single u]
    · exact (Set.indicator_of_mem hu (fun _ => φ u)).symm
    · intro w hw hne
      exact Set.indicator_of_notMem
        (fun h => Set.disjoint_left.mp (tr_disjoint e ((hA w).mp hw).1
          (floor e x).property hne) h hu) _
    · intro h
      rw [show T u x = φ u from Set.indicator_of_mem hu _]
      by_contra hne
      exact h ((hA u).mpr ⟨(floor e x).property, hne⟩)
  rw [hs]
  refine ⟨integrable_finsetSum A (fun w _ => hT w), ?_⟩
  rw [integral_finsetSum A (fun w _ => hT w),
    finsum_mem_eq_sum_of_inter_support_eq φ (t := A), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [integral_indicator_const _ (measurableSet_tr e w),
      Measure.real_def, volume_tr, smul_eq_mul]
  · ext w
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Function.mem_support, hA, L]
    tauto

theorem lattice_riemann_limit (L : Submodule ℤ W) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : ℕ → W ≃ₗ[ℝ] W) (h0 : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0))
    (φ : W → ℝ) (R C : ℝ) (hR : ∀ x, R ≤ ‖x‖ → φ x = 0) (hC : ∀ x, ‖φ x‖ ≤ C)
    (hcont : ∀ᵐ x, ContinuousAt φ x) :
    Tendsto (fun n => |LinearMap.det (f n).toLinearMap| *
      ∑ᶠ w ∈ (L.map ((f n).toLinearMap.restrictScalars ℤ) : Set W), φ w)
      atTop (𝓝 ((∫ x, φ x) / ZLattice.covolume L)) := by
  classical
  let e := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  have he : Submodule.span ℤ (Set.range e) = L :=
    (Module.Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ L
  let D (n : ℕ) := ∑ i, ‖f n (e i)‖
  have hD : Tendsto D atTop (𝓝 0) := by
    have h := tendsto_finsetSum (f := fun i n => ‖f n (e i)‖) (a := fun _ => 0)
      Finset.univ (fun i _ => by simpa using (h0 (e i)).norm)
    simpa only [Finset.sum_const_zero] using h
  let Q (n : ℕ) (x : W) : W := floor (e.map (f n)) x
  have hQ (x : W) : Tendsto (fun n => Q n x) atTop (𝓝 x) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hD
    rw [norm_sub_rev]
    exact norm_fract_le (e.map (f n)) x
  let B := closedBall (0 : W) (R + 1)
  let g := B.indicator (fun _ => C)
  have hg : Integrable g := (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const measure_closedBall_lt_top.ne)
  have hlim : Tendsto (fun n => ∫ x, φ (Q n x)) atTop (𝓝 (∫ x, φ x)) := by
    apply tendsto_integral_filter_of_dominated_convergence g _ _ hg
    · filter_upwards [hcont] with x hx
      exact hx.tendsto.comp (hQ x)
    · exact Eventually.of_forall fun n => (floor_integral (e.map (f n)) φ R hR).1.aestronglyMeasurable
    · filter_upwards [hD.eventually (gt_mem_nhds zero_lt_one)] with n hn
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ B
      · rw [show g x = C from Set.indicator_of_mem hx _]
        exact hC _
      rw [show g x = 0 from Set.indicator_of_notMem hx _]
      have hi : R + 1 < ‖x‖ := lt_of_not_ge fun h => hx (mem_closedBall_zero_iff.mpr h)
      have hx' : ‖x‖ ≤ ‖Q n x‖ + D n :=
        norm_le_of_mem_tr (e.map (f n)) (w := Q n x) (fract_mem_fundamentalDomain _ x)
      rw [hR _ (by linarith), norm_zero]
  refine (hlim.div_const (ZLattice.covolume L)).congr' (Eventually.of_forall fun n => ?_)
  have hint := (floor_integral (e.map (f n)) φ R hR).2
  have hm := map_span e (f n)
  rw [he] at hm
  have hv := covolume_span e
  rw [he] at hv
  rw [vol_fd_map_toReal, ← hv] at hint
  change (∫ x, φ (floor (e.map (f n)) x)) / ZLattice.covolume L = _
  dsimp only
  rw [hint, hm]
  have hv0 := (ZLattice.covolume_pos L volume).ne'
  field_simp

end SpherePack.AvgLat
