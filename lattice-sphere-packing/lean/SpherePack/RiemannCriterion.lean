module

public import Mathlib

@[expose] public section

noncomputable section

open MeasureTheory BoxIntegral Set Filter Topology

namespace SpherePack

def RiemannIntegrable {V : Type*} [AddCommGroup V] [Module ℝ V] (f : V → ℝ) : Prop :=
  ∃ (d : ℕ) (e : V ≃ₗ[ℝ] (Fin d → ℝ)), ∀ I : Box (Fin d),
    BoxIntegral.Integrable I IntegrationParams.Riemann (fun x => f (e.symm x))
      (volume : Measure (Fin d → ℝ)).toBoxAdditive.toSMul

namespace RiemannIntegrable

variable {d : ℕ} {I : Box (Fin d)} {f : (Fin d → ℝ) → ℝ}

private theorem uniform_sum
    (hf : BoxIntegral.Integrable I IntegrationParams.Riemann f
      (volume : Measure (Fin d → ℝ)).toBoxAdditive.toSMul)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (π : TaggedPrepartition I) (a : ℝ), π.IsPartition ∧
      ∀ y : Box (Fin d) → Fin d → ℝ, (∀ J, y J ∈ Box.Icc J) →
        |(∑ J ∈ π.boxes, volume.real (↑J : Set (Fin d → ℝ)) * f (y J)) - a| ≤ δ := by
  classical
  obtain ⟨r, hr, hsum⟩ := hasIntegral_iff.mp hf.hasIntegral δ hδ
  let R := r 0 0
  obtain ⟨π, hπ, hp⟩ := IntegrationParams.Riemann.exists_memBaseSet_isPartition I
    le_rfl (fun _ => ⟨R / 2, half_pos R.prop⟩)
  refine ⟨π, BoxIntegral.integral I IntegrationParams.Riemann f
    (volume : Measure (Fin d → ℝ)).toBoxAdditive.toSMul, hp, ?_⟩
  intro y hy
  let τ : TaggedPrepartition I :=
    ⟨π.toPrepartition, fun J => if J ∈ π.boxes then y J else I.lower, by
      intro J
      split_ifs with h
      · exact Box.le_iff_Icc.mp (π.le_of_mem' J h) (hy J)
      · exact I.lower_mem_Icc⟩
  have ht : ∀ J ∈ π.boxes, τ.tag J = y J := fun J h => ite_eq_left h
  have hhen : τ.IsHenstock := by
    intro J hJ
    rw [ht J hJ]
    exact hy J
  have hsub : τ.IsSubordinate (r 0) := by
    intro J hJ x hx
    rw [Metric.mem_closedBall, hr 0 rfl]
    refine (Metric.dist_le_diam_of_mem J.isBounded_Icc hx (hhen J hJ)).trans ?_
    exact (hπ.isSubordinate.diam_le hJ).trans (le_of_eq (mul_div_cancel₀ (R : ℝ) two_ne_zero))
  have h := hsum 0 τ ⟨hsub, fun _ => hhen, (fun h => by cases h), (fun h => by cases h)⟩ hp
  rw [Real.dist_eq] at h
  simp only [integralSum, BoxAdditiveMap.toSMul_apply, Measure.toBoxAdditive_apply,
    smul_eq_mul] at h
  have he : (∑ J ∈ τ.boxes, volume.real (↑J : Set (Fin d → ℝ)) * f (τ.tag J)) =
      ∑ J ∈ π.boxes, volume.real (↑J : Set (Fin d → ℝ)) * f (y J) :=
    Finset.sum_congr rfl fun J hJ => by rw [ht J hJ]
  rwa [he] at h

private theorem oscillation_null
    (hf : BoxIntegral.Integrable I IntegrationParams.Riemann f
      (volume : Measure (Fin d → ℝ)).toBoxAdditive.toSMul)
    {ε : ℝ} (hε : 0 < ε) :
    volume {x ∈ (↑I : Set (Fin d → ℝ)) | ∀ U ∈ 𝓝 x, ∃ y ∈ U, ∃ z ∈ U, ε ≤ f y - f z} = 0 := by
  classical
  let D := {x ∈ (↑I : Set (Fin d → ℝ)) | ∀ U ∈ 𝓝 x, ∃ y ∈ U, ∃ z ∈ U, ε ≤ f y - f z}
  have hD : volume D ≠ ⊤ :=
    ((measure_mono (show D ⊆ ↑I from fun _ hx => hx.1)).trans_lt (I.measure_coe_lt_top volume)).ne
  apply (measureReal_eq_zero_iff hD).mp
  by_contra h
  have hpos : 0 < volume.real D * ε :=
    mul_pos (lt_of_le_of_ne' measureReal_nonneg h) hε
  obtain ⟨π, a, hp, hsum⟩ := uniform_sum hf _ (show 0 < volume.real D * ε / 4 by positivity)
  let bad : Box (Fin d) → Prop := fun J => ∃ y ∈ Box.Icc J, ∃ z ∈ Box.Icc J, ε ≤ f y - f z
  have hsub : D ≤ᵐ[volume] (π.filter bad).iUnion := by
    have hint : ∀ᵐ x ∂volume, ∀ J ∈ π.boxes, x ∈ J → Box.Icc J ∈ 𝓝 x := by
      apply (ae_ball_iff π.boxes.countable_toSet).mpr
      intro J _
      filter_upwards [J.Ioo_ae_eq_Icc.mem_iff] with x hx hxJ
      have hopen : IsOpen (Box.Ioo J) :=
        isOpen_set_pi (finite_univ) (fun _ _ => isOpen_Ioo)
      exact mem_of_superset (hopen.mem_nhds (hx.mpr (Box.coe_subset_Icc hxJ))) J.Ioo_subset_Icc
    filter_upwards [hint] with x hx hxD
    obtain ⟨J, hJ, hxJ⟩ := π.mem_iUnion.mp ((π.isPartition_iff_iUnion_eq.mp hp).symm ▸ hxD.1)
    exact (π.filter bad).mem_iUnion.mpr ⟨J, (π.mem_filter).mpr
      ⟨hJ, hxD.2 (Box.Icc J) (hx J hJ hxJ)⟩, hxJ⟩
  have hmeasure : volume.real D ≤ ∑ J ∈ π.boxes.filter bad, volume.real (↑J : Set (Fin d → ℝ)) := by
    have hfin := (measure_mono (π.filter bad).iUnion_subset).trans_lt (I.measure_coe_lt_top volume)
    have hle := ENNReal.toReal_mono hfin.ne (measure_mono_ae hsub)
    exact hle.trans_eq ((π.toPrepartition.filter bad).measure_iUnion_toReal volume)
  have hchoose : ∀ J : Box (Fin d), ∃ y z, y ∈ Box.Icc J ∧ z ∈ Box.Icc J ∧
      (if bad J then ε else 0) ≤ f y - f z := by
    intro J
    by_cases hj : bad J
    · obtain ⟨y, hy, z, hz, hdiff⟩ := hj
      exact ⟨y, z, hy, hz, by rwa [ite_eq_left (show bad J from ⟨y, hy, z, hz, hdiff⟩)]⟩
    · exact ⟨J.upper, J.upper, J.upper_mem_Icc, J.upper_mem_Icc, by simp [hj]⟩
  choose y z hy hz hdiff using hchoose
  have hdiff' := Finset.sum_le_sum (s := π.boxes) fun J _ =>
    mul_le_mul_of_nonneg_left (hdiff J)
      (show 0 ≤ volume.real (↑J : Set (Fin d → ℝ)) from measureReal_nonneg)
  simp only [mul_ite, mul_zero, ← Finset.sum_filter, ← Finset.sum_mul, mul_sub,
    Finset.sum_sub_distrib] at hdiff'
  have hle := (mul_le_mul_of_nonneg_right hmeasure hε.le).trans hdiff'
  linarith only [hle, (abs_le.mp (hsum y hy)).2, (abs_le.mp (hsum z hz)).1, hpos]


private theorem ae_box
    (hf : BoxIntegral.Integrable I IntegrationParams.Riemann f
      (volume : Measure (Fin d → ℝ)).toBoxAdditive.toSMul) :
    ∀ᵐ x ∂volume, x ∈ I → ContinuousAt f x := by
  have ha : ∀ᵐ x ∂volume, ∀ n : ℕ,
      x ∉ {x ∈ (↑I : Set (Fin d → ℝ)) | ∀ U ∈ 𝓝 x, ∃ y ∈ U, ∃ z ∈ U,
        1 / ((n : ℝ) + 1) ≤ f y - f z} := by
    apply ae_all_iff.mpr
    intro n
    exact compl_mem_ae_iff.mpr (oscillation_null hf (by positivity))
  filter_upwards [ha] with x hx hxI
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hnot : ¬∀ U ∈ 𝓝 x, ∃ y ∈ U, ∃ z ∈ U, 1 / ((n : ℝ) + 1) ≤ f y - f z :=
    fun h => hx n ⟨hxI, h⟩
  push Not at hnot
  obtain ⟨U, hU, hd⟩ := hnot
  have hxU := mem_of_mem_nhds hU
  filter_upwards [hU] with y hy
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hd x hxU y hy, hn], (hd y hy x hxU).trans hn⟩

private theorem ae_coord
    (hf : ∀ I : Box (Fin d), BoxIntegral.Integrable I IntegrationParams.Riemann f
      (volume : Measure (Fin d → ℝ)).toBoxAdditive.toSMul) :
    ∀ᵐ x ∂volume, ContinuousAt f x := by
  let B : ℕ → Box (Fin d) := fun n =>
    ⟨fun _ => -((n : ℝ) + 1), fun _ => (n : ℝ) + 1, fun _ => by
      linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have h : ∀ᵐ x ∂volume, ∀ n, x ∈ B n → ContinuousAt f x :=
    ae_all_iff.mpr fun n => ae_box (hf (B n))
  filter_upwards [h] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  refine hx n ((B n).mem_def.mpr fun i => ?_)
  have hi := norm_le_pi_norm x i
  rw [Real.norm_eq_abs, abs_le] at hi
  change -((n : ℝ) + 1) < x i ∧ x i ≤ (n : ℝ) + 1
  constructor <;> linarith

theorem ae_continuousAt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {φ : V → ℝ} (hf : RiemannIntegrable φ) :
    ∀ᵐ x ∂volume, ContinuousAt φ x := by
  obtain ⟨d, e, he⟩ := hf
  let L := e.toContinuousLinearEquiv
  have := L.isAddHaarMeasure_map (volume : Measure V)
  have h := (Measure.absolutelyContinuous_isAddHaarMeasure
    (Measure.map L (volume : Measure V)) volume).ae_le (ae_coord he)
  filter_upwards [ae_of_ae_map L.continuous.aemeasurable h] with x hx
  have hcomp := hx.comp L.continuous.continuousAt
  change ContinuousAt (fun y => φ (e.symm (e y))) x at hcomp
  simpa only [LinearEquiv.symm_apply_apply] using hcomp

end RiemannIntegrable

end SpherePack

