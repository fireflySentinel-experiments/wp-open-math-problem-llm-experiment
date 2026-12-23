module

public import SpherePack.LatticeRiemann
public import SpherePack.BlockSections

@[expose] public section

open Module MeasureTheory Filter Topology
noncomputable section
namespace SpherePack.Blocks

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Type} [CommGroup G] {ι : Type} [Fintype ι] [DecidableEq ι]
  {act : G →* (V ≃ₗᵢ[ℝ] V)} {Γ : Submodule ℤ V} (b : Blocks act Γ ι)

private theorem exact_iff (S : Finset ι) (x : b.part S) :
    b.supp x = S ↔ ∀ i : S, b.e x i ≠ 0 := by
  constructor
  · intro hx i
    have hi : i.val ∈ b.supp x := by rw [hx]; exact i.property
    exact (Finset.mem_filter.mp hi).2
  · intro h
    ext i
    by_cases hi : i ∈ S
    · simp [supp, hi, h ⟨i, hi⟩]
    · simp [supp, hi, x.property i hi]

variable [FiniteDimensional ℝ V]

private theorem exact_nhds (S : Finset ι) (x : b.part S) (hx : b.supp x = S) :
    ∀ᶠ y : b.part S in 𝓝 x, b.supp y = S := by
  simp only [b.exact_iff S]
  refine eventually_all.mpr fun i => ?_
  let T := LinearMap.proj i.val ∘ₗ b.e.toLinearMap ∘ₗ (b.part S).subtype
  exact (T.continuous_of_finiteDimensional.continuousAt).eventually_ne ((b.exact_iff S x).mp hx i)

variable [MeasurableSpace V] [BorelSpace V]

private theorem exact_ae (S : Finset ι) : ∀ᵐ x : b.part S, b.supp x = S := by
  classical
  simp only [b.exact_iff S]
  refine ae_all_iff.mpr fun i => ?_
  let T := LinearMap.proj i.val ∘ₗ b.e.toLinearMap ∘ₗ (b.part S).subtype
  have hT : T.ker ≠ ⊤ := by
    intro h
    let v : Fin (b.r i) → Fin (b.a i) → ℝ := fun _ _ => 1
    let y := b.e.symm (Pi.single i.val v)
    have hy : y ∈ b.part S := by
      intro j hj
      have hji : j ≠ i.val := fun h => hj (h.symm ▸ i.property)
      simp [y, hji]
    have hc := (Submodule.eq_top_iff'.mp h) ⟨y, hy⟩
    change b.e y i.val = 0 at hc
    rw [show y = b.e.symm (Pi.single i.val v) from rfl, b.e.apply_symm_apply, Pi.single_eq_same] at hc
    let k : Fin (b.r i) := ⟨0, by have := b.mult i; omega⟩
    let j : Fin (b.a i) := ⟨0, b.apos i⟩
    exact one_ne_zero (congrFun (congrFun hc k) j)
  rw [ae_iff]
  simp only [not_not]
  exact Measure.addHaar_submodule volume T.ker hT

theorem support_limit [DiscreteTopology Γ] (S : Finset ι)
    (f : ℕ → b.part S ≃ₗ[ℝ] b.part S)
    (h0 : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0))
    (φ : b.part S → ℝ) (hb : Bornology.IsBounded (Set.range φ))
    (hc : HasCompactSupport φ) (hr : ∀ᵐ x, ContinuousAt φ x) :
    Tendsto (fun n => |LinearMap.det (f n).toLinearMap| *
      ∑ᶠ x ∈ ((b.sec S).map ((f n).toLinearMap.restrictScalars ℤ) : Set (b.part S)) ∩
        {x : b.part S | b.supp x = S}, φ x)
      atTop (𝓝 ((∫ x, φ x) / b.vol S)) := by
  classical
  have hlat := b.sections.2.2.2 S
  let A := {x : b.part S | b.supp x = S}
  let ψ := A.indicator φ
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  obtain ⟨R, _, hR⟩ := hc.exists_pos_le_norm
  have hψR (x) (hx : R ≤ ‖x‖) : ψ x = 0 := by
    simp [ψ, Set.indicator_apply, hR x hx]
  have hψC (x) : ‖ψ x‖ ≤ C := by
    have h := hC (φ x) (Set.mem_range_self x)
    by_cases hx : x ∈ A
    · rwa [show ψ x = φ x from Set.indicator_of_mem hx _]
    · rw [show ψ x = 0 from Set.indicator_of_notMem hx _, norm_zero]
      exact le_trans (norm_nonneg _) h
  have hψ : ∀ᵐ x, ContinuousAt ψ x := by
    filter_upwards [hr, b.exact_ae S] with x hx hS
    refine hx.congr ?_
    filter_upwards [b.exact_nhds S x hS] with y hy
    exact (Set.indicator_of_mem (show y ∈ A from hy) φ).symm
  have hint : (∫ x, ψ x) = ∫ x, φ x := by
    apply integral_congr_ae
    filter_upwards [b.exact_ae S] with x hx
    exact Set.indicator_of_mem (show x ∈ A from hx) φ
  have h := AvgLat.lattice_riemann_limit (b.sec S) f h0 ψ R C hψR hψC hψ
  rw [hint] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [ψ, A, finsum_mem_def, Set.indicator_indicator]

end SpherePack.Blocks
