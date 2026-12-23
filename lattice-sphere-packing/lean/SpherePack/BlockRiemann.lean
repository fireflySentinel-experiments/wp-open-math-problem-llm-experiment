module

public import SpherePack.Blocks
public import SpherePack.AvgLat

@[expose] public section

open Module Matrix MeasureTheory Real Filter Topology
noncomputable section
namespace SpherePack.Blocks

private theorem riemann_lattice {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (L : Submodule ℤ W) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : ℕ → W ≃ₗ[ℝ] W) (h0 : ∀ x, Tendsto (fun p => f p x) atTop (𝓝 0))
    (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) (K : NNReal) :
    ∀ᶠ p : ℕ in atTop, ∀ φ : W → ℝ, (∀ v, 0 ≤ φ v) → LipschitzWith K φ →
      (∀ v, ρ < ‖v‖ → φ v = 0) → ∀ A : Finset W, (∀ u ∈ A, u ∈ L) →
        |LinearMap.det (f p).toLinearMap| * ∑ u ∈ A, φ (f p u) ≤
          (∫ x, φ x) / ZLattice.covolume L + ε := by
  classical
  let e := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  have he : Submodule.span ℤ (Set.range e) = L :=
    (Module.Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ L
  let D (p : ℕ) := ∑ i, ‖f p (e i)‖
  have hD : Tendsto D atTop (𝓝 0) := by
    have h := tendsto_finsetSum (f := fun i p => ‖f p (e i)‖) (a := fun _ => 0)
      Finset.univ (fun i _ => by simpa using (h0 (e i)).norm)
    simpa only [Finset.sum_const_zero] using h
  let B := (volume (Metric.closedBall (0 : W) (ρ + ρ))).toReal
  have hE : Tendsto (fun p => K * D p * B) atTop (𝓝 0) := by
    simpa using (hD.const_mul (K : ℝ)).mul_const B
  have hvol := ZLattice.covolume_pos L volume
  filter_upwards [hD.eventually (gt_mem_nhds hρ), hE.eventually (gt_mem_nhds (mul_pos hε hvol))]
    with p hp herr
  intro φ hφ0 hφK hφρ A hA
  have hmap : ∀ w ∈ A.map (f p).toEquiv.toEmbedding,
      w ∈ Submodule.span ℤ (Set.range (e.map (f p))) := by
    intro w hw
    rw [← AvgLat.map_span, he]
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
    exact ⟨u, hA u hu, rfl⟩
  have h := AvgLat.sum_mul_vol_le _ _ hmap hφ0 hφK hφρ
  have hv := AvgLat.covolume_span e
  rw [he] at hv
  rw [Finset.sum_map, AvgLat.vol_fd_map_toReal, ← hv] at h
  change (∑ u ∈ A, φ (f p u)) * (|LinearMap.det (f p).toLinearMap| * ZLattice.covolume L) ≤
    (∫ x, φ x) + K * D p * (volume (Metric.closedBall (0 : W) (ρ + D p))).toReal at h
  have hB : (volume (Metric.closedBall (0 : W) (ρ + D p))).toReal ≤ B :=
    ENNReal.toReal_mono measure_closedBall_lt_top.ne
      (measure_mono (Metric.closedBall_subset_closedBall (by linarith)))
  have hD0 : 0 ≤ D p := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hE' := (mul_le_mul_of_nonneg_left hB (mul_nonneg K.coe_nonneg hD0)).trans herr.le
  rw [← mul_le_mul_iff_left₀ hvol, add_mul, div_mul_cancel₀ _ hvol.ne']
  rw [mul_comm |LinearMap.det (f p).toLinearMap|, mul_assoc]
  exact h.trans (add_le_add_right hE' _)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {G : Type} [CommGroup G]
  {ι : Type} [Fintype ι] {act : G →* (V ≃ₗᵢ[ℝ] V)} {Γ : Submodule ℤ V}
  (b : Blocks act Γ ι)

theorem riemann_bound [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (hd : ∀ S, DiscreteTopology (b.sec S)) (hl : ∀ S, IsZLattice ℝ (b.sec S))
    (f : ℕ → V ≃ₗ[ℝ] V) (F : (S : Finset ι) → ℕ → b.part S ≃ₗ[ℝ] b.part S)
    (hf : ∀ S p, ∀ x : b.part S, (F S p x : V) = f p x)
    (hdet : ∀ p : ℕ, 0 < p → |LinearMap.det (f p).toLinearMap| = (p : ℝ)⁻¹ ^ Fintype.card ι)
    (hdetS : ∀ S (p : ℕ), 0 < p → |LinearMap.det (F S p).toLinearMap| = (p : ℝ)⁻¹ ^ S.card)
    (h0 : ∀ x, Tendsto (fun p => f p x) atTop (𝓝 0))
    (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) (K : NNReal) :
    ∀ᶠ p : ℕ in atTop, ∀ φ : V → ℝ, (∀ v, 0 ≤ φ v) → LipschitzWith K φ →
      (∀ v, ρ < ‖v‖ → φ v = 0) →
      (∀ A : Finset V, (∀ u ∈ A, u ∈ Γ) →
        (p : ℝ)⁻¹ ^ Fintype.card ι * ∑ u ∈ A, φ (f p u) ≤ (∫ x, φ x) / ZLattice.covolume Γ + ε) ∧
      (∀ S : Finset ι, ∀ A : Finset V, (∀ u ∈ A, u ∈ Γ ∧ u ∈ b.part S) →
        (p : ℝ)⁻¹ ^ S.card * ∑ u ∈ A, φ (f p u) ≤ (∫ x : b.part S, φ x) / b.vol S + ε) := by
  classical
  have hS : ∀ᶠ p : ℕ in atTop, ∀ S : Finset ι, ∀ ψ : b.part S → ℝ, (∀ v, 0 ≤ ψ v) →
      LipschitzWith K ψ → (∀ v, ρ < ‖v‖ → ψ v = 0) →
      ∀ A : Finset (b.part S), (∀ u ∈ A, u ∈ b.sec S) →
        |LinearMap.det (F S p).toLinearMap| * ∑ u ∈ A, ψ (F S p u) ≤
          (∫ x, ψ x) / b.vol S + ε := by
    refine eventually_all.mpr fun S => ?_
    have := hd S
    have := hl S
    refine riemann_lattice (b.sec S) (F S) (fun x => ?_) ρ ε hρ hε K
    apply tendsto_subtype_rng.mpr
    simp only [hf, Submodule.coe_zero]
    exact h0 x
  filter_upwards [eventually_gt_atTop 0, riemann_lattice Γ f h0 ρ ε hρ hε K, hS] with p hp hfull hpart
  intro φ hφ0 hφK hφρ
  constructor
  · rw [← hdet p hp]
    exact hfull φ hφ0 hφK hφρ
  · intro S A hA
    have hK : LipschitzWith K (fun v : b.part S => φ v) :=
      LipschitzWith.of_dist_le_mul fun x y => hφK.dist_le_mul (x : V) (y : V)
    have hb := hpart S (fun v => φ v) (fun v => hφ0 v) hK (fun v => hφρ v)
      (A.subtype (fun x => x ∈ b.part S)) (fun v hv => (hA v (Finset.mem_subtype.mp hv)).1)
    rw [hdetS S p hp] at hb
    simp_rw [hf] at hb
    rw [Finset.sum_subtype_eq_sum_filter (fun x => φ (f p x)),
      Finset.filter_true_of_mem (fun x hx => (hA x hx).2)] at hb
    exact hb

end SpherePack.Blocks
