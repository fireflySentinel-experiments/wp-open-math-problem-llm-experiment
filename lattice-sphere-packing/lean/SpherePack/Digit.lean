module

public import SpherePack.DigitAuxMain
public import SpherePack.LatGen

@[expose] public section

open Real
noncomputable section
namespace SpherePack
namespace Digit

variable (p k : ℕ) [Fact p.Prime]

abbrev Fld := GaloisField p k

noncomputable instance : Fintype (Fld p k) := Fintype.ofFinite _
noncomputable instance : DecidableEq (Fld p k) := Classical.decEq _

def Bk : AddSubgroup (Fin k → Fld p k → ℤ) where
  carrier := {f | ∀ i, ∑ x, f i x = 0}
  add_mem' := by
    intro a b ha hb i
    simp only [Pi.add_apply, Finset.sum_add_distrib, ha i, hb i, add_zero]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha i
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, ha i, neg_zero]

def transl (a : Fld p k) (f : Fin k → Fld p k → ℤ) : Fin k → Fld p k → ℤ := fun i x => f i (x - a)

def mulPerm (c : (Fld p k)ˣ) (f : Fin k → Fld p k → ℤ) : Fin k → Fld p k → ℤ :=
  fun i x => f i ((c⁻¹ : (Fld p k)ˣ) * x)

def augmentation : Submodule ℝ (Fin k × Fld p k → ℝ) where
  carrier := {x | ∀ i, ∑ a : Fld p k, x (i, a) = 0}
  add_mem' := by
    intro x y hx hy i
    simp only [Pi.add_apply, Finset.sum_add_distrib, hx i, hy i, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx i
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx i, mul_zero]

def realImage (J : AddSubgroup (Fin k → Fld p k → ℤ)) :
    Submodule ℤ (augmentation p k) where
  carrier := {x | ∃ f ∈ J, ∀ i a, x.val (i, a) = (f i a : ℝ)}
  add_mem' := by
    rintro x y ⟨f, hf, hx⟩ ⟨g, hg, hy⟩
    exact ⟨f + g, J.add_mem hf hg, fun i a => by simp [hx, hy]⟩
  zero_mem' := ⟨0, J.zero_mem, by simp⟩
  smul_mem' := by
    rintro c x ⟨f, hf, hx⟩
    exact ⟨c • f, J.zsmul_mem hf c, fun i a => by simp [hx]⟩

private theorem realImage_lattice (J : AddSubgroup (Fin k → Fld p k → ℤ))
    (hpk : ∀ f ∈ Bk p k, (p ^ k : ℤ) • f ∈ J) :
    ∃ _ : DiscreteTopology (realImage p k J), IsZLattice ℝ (realImage p k J) := by
  classical
  let f : realImage p k J → LatGen.Zpi (Fin k × Fld p k) := fun x =>
    ⟨x.val.val, by
      obtain ⟨g, _, hg⟩ := x.property
      exact (LatGen.mem_Zpi _).mpr fun i => ⟨g i.1 i.2, hg i.1 i.2⟩⟩
  have hd : DiscreteTopology (realImage p k J) := by
    refine DiscreteTopology.of_continuous_injective (f := f) ?_ ?_
    · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    · intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : LatGen.Zpi (Fin k × Fld p k) => z.val) hxy
  refine ⟨hd, ⟨?_⟩⟩
  rw [eq_top_iff]
  intro x _
  let g (i : Fin k) (a : Fld p k) (j : Fin k) (b : Fld p k) : ℤ :=
    if j = i then (if b = a then 1 else 0) - (if b = 0 then 1 else 0) else 0
  have hg (i a) : g i a ∈ Bk p k := by
    intro j
    by_cases h : j = i <;> simp [g, h, Finset.sum_sub_distrib]
  let d (i a) : augmentation p k := ⟨fun q => (g i a q.1 q.2 : ℝ),
    fun j => by
      change ∑ b, (g i a j b : ℝ) = 0
      exact_mod_cast (hg i a j)⟩
  have hd' (i a) : (p : ℝ) ^ k • d i a ∈ realImage p k J := by
    refine ⟨_, hpk _ (hg i a), fun j b => ?_⟩
    simp [d]
  have hx : x = ∑ i, ∑ a, x.val (i, a) • d i a := by
    apply Subtype.ext
    funext ⟨j, b⟩
    simp [Finset.sum_apply, d, g, mul_ite, mul_sub, Finset.sum_sub_distrib,
      Finset.sum_ite_irrel, x.property j]
  rw [hx]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
  have hp : (p : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [← inv_smul_smul₀ hp (d i a)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hd' i a))

theorem digit_quotient : ∃ k₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], ∀ k : ℕ, k₀ ≤ k →
    ∀ s : ℕ, 2 ≤ s → (s : ℝ) ≤ Real.log k → s ∣ k →
    ∃ (m : ℕ) (J : AddSubgroup (Fin k → Fld p k → ℤ)) (ψ : J →+ (Fin m → Fin k → ZMod (p ^ s)))
      (hpk : ∀ f ∈ Bk p k, (p ^ k : ℤ) • f ∈ J)
      (htr : ∀ a, ∀ f ∈ J, transl p k a f ∈ J)
      (hmul : ∀ c, ∀ f ∈ J, mulPerm p k c f ∈ J),
      J ≤ Bk p k ∧ (∃ _ : DiscreteTopology (realImage p k J), IsZLattice ℝ (realImage p k J)) ∧
      Function.Surjective ψ ∧
      1 / 2 * √(Real.log k / k) * (p : ℝ) ^ (k - s) ≤ m ∧
      J.IsFiniteRelIndex (Bk p k) ∧
      Real.logb p (J.relIndex (Bk p k)) ≤ 34 * k * ((p : ℝ) ^ k - 1) ∧
      (∀ f (hf : f ∈ Bk p k), ψ ⟨_, hpk f hf⟩ = 0) ∧
      (∀ a (f : J), ψ ⟨_, htr a f f.property⟩ = ψ f) ∧
      (∀ (I : Set (Fin m)) c (f : J), (∀ i ∈ I, ψ f i = 0) →
        ∀ i ∈ I, ψ ⟨_, hmul c f f.property⟩ i = 0) := by
  classical
  obtain ⟨k₀, h⟩ := DigitAux.main
  refine ⟨k₀, ?_⟩
  intro p hp k hk s hs hslog hsk
  obtain ⟨m, J, ψ, hm, hJB, hpk, hψpk, hpos, hidx, hadd, hsurj, htr, hmul, hker⟩ :=
    h p k hk s hs hslog hsk (Bk p k) (fun _ => Iff.rfl)
  let Ψ : J →+ (Fin m → Fin k → ZMod (p ^ s)) :=
    { toFun := fun f => ψ f
      map_zero' := by simpa using hψpk 0 (Bk p k).zero_mem
      map_add' := fun f g => hadd f f.property g g.property }
  refine ⟨m, J, Ψ, hpk, (fun a f hf => (htr a f hf).1), hmul, hJB,
    realImage_lattice p k J hpk, ?_, ?_, ⟨hpos.ne'⟩, ?_,
    hψpk, (fun a f => (htr a f f.property).2), ?_⟩
  · intro y
    obtain ⟨f, hf, hy⟩ := hsurj y
    exact ⟨⟨f, hf⟩, hy⟩
  · rw [mul_right_comm]
    exact hm
  · exact (Real.logb_le_iff_le_rpow (by exact_mod_cast hp.out.one_lt)
      (by exact_mod_cast hpos)).mpr hidx
  · intro I c f hI i hi
    exact hker I.toFinset c f f.property
      (fun j hj => hI j (Set.mem_toFinset.mp hj)) i (Set.mem_toFinset.mpr hi)

end Digit
end SpherePack
