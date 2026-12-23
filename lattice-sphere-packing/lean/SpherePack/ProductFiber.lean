module

public import SpherePack.ProductData
public import SpherePack.LatXAuxFib

@[expose] public section

open Module MeasureTheory Real
noncomputable section
namespace SpherePack.X.LocalLattice

open SPX LatGen LatXAux.Fib

variable {p k u v : ℕ} [Fact p.Prime] (L : LocalLattice p k u v)
  (𝓛 : Finset (Line p k)) (e : Bool)

def coords : Submodule ℤ (YF p k u v 𝓛 e → ℝ) :=
  L.lattice.comap ((extF p k u v 𝓛 e).restrictScalars ℤ)

theorem coords_lat :
    ∃ _ : DiscreteTopology (L.coords 𝓛 e), IsZLattice ℝ (L.coords 𝓛 e) := by
  refine sandwich (Zpi _) _ (p ^ k) (pow_pos (Fact.out : p.Prime).pos k) (fun x hx => ?_) (fun x hx => ?_)
  · change extF p k u v 𝓛 e _ ∈ L.lattice
    rw [map_smul, Nat.cast_pow]
    exact L.lower _ (extF_R p k u v 𝓛 e x hx)
  · rw [mem_Zpi]
    intro y
    obtain ⟨m, hm⟩ := (L.upper (extF p k u v 𝓛 e x) hx).2 y.1
    exact ⟨m, by simpa [extF_Y] using hm⟩

private theorem mem_scaled (x : FibE p k u v) :
    x ∈ scaled p k u v L.lattice L.scale ↔
      ∃ w ∈ L.lattice, ∀ y, x y = L.scale y * w y := by
  unfold scaled
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨w, hv, rfl⟩
    exact ⟨w, hv, fun _ => rfl⟩
  · rintro ⟨w, hv, h⟩
    refine ⟨w, hv, ?_⟩
    ext y
    rw [h]
    rfl

private theorem scale_const (y w : FibX p k u v) (h : vF p k u v y w ≠ 0) :
    L.scale w = L.scale y := by
  have hh := vF_supp p k u v y w h
  rcases y with ⟨ℓ, κ, t⟩ | m <;> rcases w with ⟨ℓ', κ', t'⟩ | m' <;>
    simp only [blkF, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hh
  · obtain ⟨rfl, rfl⟩ := hh
    exact L.constant _ _ _ _
  · contradiction
  · contradiction
  · rw [hh]

private def moved : Submodule ℤ (YF p k u v 𝓛 e → ℝ) :=
  (scaled p k u v L.lattice L.scale).comap ((extF p k u v 𝓛 e).restrictScalars ℤ)

private theorem mem_moved (f : YF p k u v 𝓛 e → ℝ) :
    f ∈ L.moved 𝓛 e ↔
      diagEquiv (fun y : YF p k u v 𝓛 e => (L.scale y.1)⁻¹)
        (fun y => inv_ne_zero (L.positive y.1).ne') f ∈ L.coords 𝓛 e := by
  change extF p k u v 𝓛 e f ∈ scaled p k u v L.lattice L.scale ↔
    extF p k u v 𝓛 e (fun y => (L.scale y.1)⁻¹ * f y) ∈ L.lattice
  rw [L.mem_scaled]
  have key : ∀ w, extF p k u v 𝓛 e f w = L.scale w *
      extF p k u v 𝓛 e (fun y => (L.scale y.1)⁻¹ * f y) w := by
    intro w
    rw [extF_apply, extF_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : vF p k u v y.1 w = 0
    · simp [h]
    · rw [L.scale_const y.1 w h]
      have := (L.positive y.1).ne'
      field_simp
  constructor
  · rintro ⟨w, hv, h⟩
    have : w = extF p k u v 𝓛 e (fun y => (L.scale y.1)⁻¹ * f y) := by
      ext z
      have h1 := h z
      rw [key z] at h1
      exact (mul_left_cancel₀ (L.positive z).ne' h1).symm
    rw [← this]
    exact hv
  · intro h
    exact ⟨_, h, key⟩

def weight (y : FibX p k u v) : ℝ :=
  ψF p k u v y + Real.log (L.scale y)

theorem H_decomp :
    L.H 𝓛 e = 2 * ((∑ y : YF p k u v 𝓛 e, L.weight y.1) +
      Real.log (ZLattice.covolume (L.coords 𝓛 e))) := by
  classical
  obtain ⟨_, _⟩ := L.coords_lat 𝓛 e
  set D := diagEquiv (fun y : YF p k u v 𝓛 e => (L.scale y.1)⁻¹)
    (fun y => inv_ne_zero (L.positive y.1).ne') with hD
  have hMZ : L.moved 𝓛 e = ZLattice.comap ℝ (L.coords 𝓛 e)
      D.toContinuousLinearEquiv.toLinearMap := by
    ext f
    rw [L.mem_moved]
    rfl
  obtain ⟨_, _⟩ := zlat_of_eq hMZ
  have hMZcov : ZLattice.covolume (L.moved 𝓛 e) =
      ZLattice.covolume (L.coords 𝓛 e) * ∏ y : YF p k u v 𝓛 e, L.scale y.1 := by
    rw [covol_comap_equiv D (L.coords 𝓛 e) _ (L.mem_moved 𝓛 e), hD, det_diagEquiv,
      Finset.prod_inv_distrib, abs_inv, div_inv_eq_mul,
      abs_of_pos (Finset.prod_pos fun y _ => L.positive y.1)]
  let Lsec := (scaled p k u v L.lattice L.scale).comap ((fibSec p k u v 𝓛 e).subtype.restrictScalars ℤ)
  have hcov : ZLattice.covolume Lsec = ZLattice.covolume (L.moved 𝓛 e) *
      √(Matrix.gram ℝ (fun y : YF p k u v 𝓛 e => vF p k u v y.1)).det := by
    have h := covol_ips (φF p k u v 𝓛 e) Lsec (L.moved 𝓛 e) (fun _ => Iff.rfl)
    refine h.trans (congrArg (fun G => _ * √(Matrix.det G)) ?_)
    ext y y'
    show inner ℝ (extF p k u v 𝓛 e (Pi.single y 1)) (extF p k u v 𝓛 e (Pi.single y' 1)) = _
    rw [extF_single, extF_single]
    rfl
  have hdpos : 0 < (Matrix.gram ℝ (fun y : YF p k u v 𝓛 e => vF p k u v y.1)).det :=
    lt_of_le_of_ne (det_gram_nonneg _) (Ne.symm
      (Matrix.det_gram_ne_zero_iff_linearIndependent.2 (vF_linIndep p k u v 𝓛 e)))
  have hMF := ZLattice.covolume_pos (L.coords 𝓛 e) volume
  have hprod : 0 < ∏ y : YF p k u v 𝓛 e, L.scale y.1 :=
    Finset.prod_pos fun y _ => L.positive y.1
  change 2 * Real.log (ZLattice.covolume Lsec) = _
  rw [hcov, hMZcov, Real.log_mul (mul_pos hMF hprod).ne' (Real.sqrt_pos.2 hdpos).ne',
    Real.log_mul hMF.ne' hprod.ne', Real.log_sqrt hdpos.le, half_log_det_gram,
    Real.log_prod (fun y _ => (L.positive y.1).ne')]
  simp only [weight, Finset.sum_add_distrib]
  ring

theorem H_empty : L.H ∅ false = 0 := by
  have : IsEmpty (YF p k u v ∅ false) := ⟨fun y => by
    rcases y with ⟨y, hy⟩
    cases y <;> simp [yF] at hy⟩
  have hzero : L.coords ∅ false = Zpi _ := by
    ext x
    rw [show x = 0 from Subsingleton.elim _ _]
    simp
  rw [L.H_decomp, hzero, covol_Zpi]
  simp

end SpherePack.X.LocalLattice
