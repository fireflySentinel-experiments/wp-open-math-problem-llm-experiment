module

public import Mathlib
public import SpherePack.Rational
public import SpherePack.RationalBlocks

@[expose] public section

open Module
noncomputable section
namespace SpherePack
namespace Bridge

variable {d : ℕ} {G : Type} [CommGroup G] {ι : Type} [DecidableEq ι]
  {act : G →* (RE d ≃ₗᵢ[ℝ] RE d)} {Λ : Submodule ℤ (RE d)} (b : RationalBlocks act Λ ι)

lemma mem_ratSpan_iff {x : RE d} : x ∈ ratSpan Λ ↔ ∃ n : ℕ, 0 < n ∧ n • x ∈ Λ := by
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun x _ => ∃ n : ℕ, 0 < n ∧ n • x ∈ Λ) ?_ ?_ ?_ ?_ hx
    · intro x hx
      exact ⟨1, one_pos, by simpa using hx⟩
    · exact ⟨1, one_pos, by simp⟩
    · rintro x y - - ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
      refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
      have : (n * m) • (x + y) = m • (n • x) + n • (m • y) := by
        rw [smul_add, mul_comm n m, mul_smul, mul_smul, smul_comm n m y]
      rw [this]
      exact Λ.add_mem (nsmul_mem hx m) (nsmul_mem hy n)
    · rintro q x - ⟨n, hn, hx⟩
      refine ⟨n * q.den, Nat.mul_pos hn q.den_pos, ?_⟩
      have h1 : ((n * q.den : ℕ) : ℚ) * q = (n : ℚ) * q.num := by
        have := Rat.mul_den_eq_num q
        push_cast
        calc (n : ℚ) * q.den * q = n * (q * q.den) := by ring
          _ = _ := by rw [this]
      have : (n * q.den) • (q • x) = q.num • (n • x) := by
        rw [← Nat.cast_smul_eq_nsmul ℚ (n * q.den) (q • x), smul_smul, h1,
          ← Nat.cast_smul_eq_nsmul ℚ n x, ← Int.cast_smul_eq_zsmul ℚ q.num ((n : ℚ) • x), smul_smul,
          mul_comm]
      rw [this]
      exact Λ.smul_mem _ hx
  · rintro ⟨n, hn, hx⟩
    have h : (n : ℚ) • x ∈ ratSpan Λ := by
      rw [Nat.cast_smul_eq_nsmul]
      exact Submodule.subset_span hx
    have := (ratSpan Λ).smul_mem (1 / (n : ℚ)) h
    rwa [smul_smul, one_div, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul] at this

def copy (i : ι) (l : Fin (b.r i)) : (Fin (b.a i) → ℝ) →ₗ[ℝ] RE d where
  toFun w := b.e.symm (Pi.single i (Pi.single l w))
  map_add' w w' := by simp [Pi.single_add]
  map_smul' c w := by simp [Pi.single_smul]

lemma e_copy (i : ι) (l : Fin (b.r i)) (w : Fin (b.a i) → ℝ) :
    b.e (copy b i l w) = Pi.single i (Pi.single l w) := by
  simp [copy]

def cp (p : Σ i, Fin (b.r i)) : RE d →ₗ[ℝ] RE d where
  toFun x := copy b p.1 p.2 (b.e x p.1 p.2)
  map_add' x y := by simp only [map_add, Pi.add_apply]
  map_smul' c x := by simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

lemma cp_apply (p : Σ i, Fin (b.r i)) (x : RE d) :
    cp b p x = copy b p.1 p.2 (b.e x p.1 p.2) := rfl

lemma e_cp (p : Σ i, Fin (b.r i)) (x : RE d) :
    b.e (cp b p x) = Pi.single p.1 (Pi.single p.2 (b.e x p.1 p.2)) := by
  rw [cp_apply, e_copy]


lemma act_copy (i : ι) (l : Fin (b.r i)) (g : G) (w : Fin (b.a i) → ℝ) :
    act g (copy b i l w) = copy b i l (b.ρ i g w) := by
  apply b.e.injective
  funext j m
  rw [b.equivariant, e_copy, e_copy]
  by_cases hj : j = i
  · subst hj
    by_cases hm : m = l
    · subst hm; simp
    · simp [Pi.single_eq_of_ne hm]
  · simp [Pi.single_eq_of_ne hj]

lemma cp_act (p : Σ i, Fin (b.r i)) (g : G) (x : RE d) :
    cp b p (act g x) = act g (cp b p x) := by
  rw [cp_apply, cp_apply, act_copy, b.equivariant]

include b in
lemma act_mem_ratSpan (g : G) {x : RE d} (hx : x ∈ ratSpan Λ) : act g x ∈ ratSpan Λ := by
  obtain ⟨n, hn, h⟩ := mem_ratSpan_iff.1 hx
  refine mem_ratSpan_iff.2 ⟨n, hn, ?_⟩
  rw [← map_nsmul]
  exact b.invariant g _ h

lemma cp_mem_ratSpan (p : Σ i, Fin (b.r i)) {x : RE d} (hx : x ∈ ratSpan Λ) :
    cp b p x ∈ ratSpan Λ := by
  obtain ⟨n, hn, h⟩ := mem_ratSpan_iff.1 hx
  obtain ⟨m, hm, h'⟩ := b.rational _ h p.1 p.2 p.2
  refine mem_ratSpan_iff.2 ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  have e1 : cp b p (n • x) = n • cp b p x := map_nsmul _ _ _
  have e2 : (m * n) • cp b p x = m • cp b p (n • x) := by
    rw [e1, mul_smul]
  rw [e2, cp_apply]
  simpa [copy] using h'

lemma cp_cp_self (p : Σ i, Fin (b.r i)) (x : RE d) : cp b p (cp b p x) = cp b p x := by
  obtain ⟨i, l⟩ := p
  rw [cp_apply, cp_apply, e_copy]
  simp

lemma cp_cp_ne {p q : Σ i, Fin (b.r i)} (h : p ≠ q) (x : RE d) : cp b p (cp b q x) = 0 := by
  obtain ⟨i, l⟩ := p
  obtain ⟨j, m⟩ := q
  rw [cp_apply, cp_apply, e_copy]
  by_cases hij : i = j
  · subst hij
    have hlm : l ≠ m := fun hlm => h (by rw [hlm])
    simp [Pi.single_eq_of_ne hlm]
  · simp [Pi.single_eq_of_ne hij]

def Dsp (p : Σ i, Fin (b.r i)) : Submodule ℚ (RE d) :=
  ratSpan Λ ⊓ LinearMap.ker ((cp b p - LinearMap.id).restrictScalars ℚ)

lemma mem_Dsp {p : Σ i, Fin (b.r i)} {z : RE d} : z ∈ Dsp b p ↔ z ∈ ratSpan Λ ∧ cp b p z = z := by
  simp [Dsp, sub_eq_zero]

lemma cp_mem_Dsp (p : Σ i, Fin (b.r i)) {x : RE d} (hx : x ∈ ratSpan Λ) : cp b p x ∈ Dsp b p :=
  (mem_Dsp b).2 ⟨cp_mem_ratSpan b p hx, cp_cp_self b p x⟩

lemma act_mem_Dsp {p : Σ i, Fin (b.r i)} (g : G) {z : RE d} (hz : z ∈ Dsp b p) :
    act g z ∈ Dsp b p := by
  obtain ⟨h1, h2⟩ := (mem_Dsp b).1 hz
  exact (mem_Dsp b).2 ⟨act_mem_ratSpan b g h1, by rw [cp_act, h2]⟩

lemma coord_ne_zero {p : Σ i, Fin (b.r i)} {z : RE d} (hz : z ∈ Dsp b p) (hz0 : z ≠ 0) :
    b.e z p.1 p.2 ≠ 0 := by
  intro h
  apply hz0
  have := ((mem_Dsp b).1 hz).2
  rw [cp_apply, h, map_zero] at this
  exact this.symm

lemma orbit_span_top {p : Σ i, Fin (b.r i)} {z : RE d} (hz : z ∈ Dsp b p) (hz0 : z ≠ 0) :
    Submodule.span ℝ (Set.range fun g : G => b.ρ p.1 g (b.e z p.1 p.2)) = ⊤ := by
  obtain ⟨h1, h2⟩ := (mem_Dsp b).1 hz
  obtain ⟨n, hn, hnz⟩ := mem_ratSpan_iff.1 h1
  have hy := coord_ne_zero b hz hz0
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hy' : (n : ℝ) • b.e z p.1 p.2 ≠ 0 := smul_ne_zero hn' hy
  have hmem : copy b p.1 p.2 ((n : ℝ) • b.e z p.1 p.2) ∈ Λ := by
    have : copy b p.1 p.2 ((n : ℝ) • b.e z p.1 p.2) = n • z := by
      calc copy b p.1 p.2 ((n : ℝ) • b.e z p.1 p.2) = (n : ℝ) • copy b p.1 p.2 (b.e z p.1 p.2) :=
            map_smul _ _ _
        _ = (n : ℝ) • cp b p z := rfl
        _ = (n : ℝ) • z := by rw [h2]
        _ = n • z := Nat.cast_smul_eq_nsmul ℝ n z
    rw [this]; exact hnz
  have := b.irreducible p.1 _ hy' ⟨p.2, hmem⟩
  refine top_le_iff.1 (this ▸ ?_)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨g, rfl⟩
  change b.ρ p.1 g ((n : ℝ) • b.e z p.1 p.2) ∈ _
  have : b.ρ p.1 g ((n : ℝ) • b.e z p.1 p.2) = (n : ℝ) • b.ρ p.1 g (b.e z p.1 p.2) := map_smul _ _ _
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

section Fin
variable [Fintype ι]

lemma sum_cp (x : RE d) : ∑ p : (Σ i, Fin (b.r i)), cp b p x = x := by
  apply b.e.injective
  rw [map_sum]
  simp only [e_cp]
  rw [Fintype.sum_sigma]
  have h1 : ∀ i, ∑ l, (Pi.single l (b.e x i l) : Fin (b.r i) → Fin (b.a i) → ℝ) = b.e x i :=
    fun i => Finset.univ_sum_single _
  have h2 : ∀ i, ∑ l, (Pi.single i (Pi.single l (b.e x i l)) : (i : ι) → Fin (b.r i) → Fin (b.a i) → ℝ)
      = Pi.single i (b.e x i) := by
    intro i
    have := map_sum (AddMonoidHom.single (fun i => Fin (b.r i) → Fin (b.a i) → ℝ) i)
      (fun l => (Pi.single l (b.e x i l) : Fin (b.r i) → Fin (b.a i) → ℝ)) Finset.univ
    rw [h1] at this
    exact this.symm
  simp only [h2]
  exact Finset.univ_sum_single _


section Lat
variable [DiscreteTopology Λ] [IsZLattice ℝ Λ]

lemma finrank_Λ : Module.finrank ℤ Λ = d := by
  rw [ZLattice.rank ℝ Λ]
  simp

omit [IsZLattice ℝ Λ] in
lemma ratSpan_le_span :
    ratSpan Λ ≤ Submodule.span ℚ (Set.range fun i => (Module.finBasis ℤ Λ i : RE d)) := by
  unfold ratSpan
  refine Submodule.span_le.2 fun x hx => ?_
  have h1 : (⟨x, hx⟩ : Λ) = ∑ i, (Module.finBasis ℤ Λ).repr ⟨x, hx⟩ i • Module.finBasis ℤ Λ i :=
    ((Module.finBasis ℤ Λ).sum_repr _).symm
  have h2 : x = ∑ i, (Module.finBasis ℤ Λ).repr ⟨x, hx⟩ i • (Module.finBasis ℤ Λ i : RE d) := by
    have h3 := congrArg Λ.subtype ((Module.finBasis ℤ Λ).sum_repr ⟨x, hx⟩)
    rw [map_sum] at h3
    simp only [map_zsmul, Submodule.subtype_apply] at h3
    exact h3.symm
  rw [h2]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℚ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

instance finiteRatSpan : FiniteDimensional ℚ (ratSpan Λ) := by
  have : FiniteDimensional ℚ (Submodule.span ℚ (Set.range fun i => (Module.finBasis ℤ Λ i : RE d))) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  exact Submodule.finiteDimensional_of_le (ratSpan_le_span (Λ := Λ))

lemma finrank_ratSpan_le : Module.finrank ℚ (ratSpan Λ) ≤ d := by
  have : FiniteDimensional ℚ (Submodule.span ℚ (Set.range fun i => (Module.finBasis ℤ Λ i : RE d))) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  refine (Submodule.finrank_mono (ratSpan_le_span (Λ := Λ))).trans ?_
  refine (finrank_range_le_card _).trans ?_
  simp [finrank_Λ]

omit [Fintype ι] in
lemma Dsp_ne_bot (p : Σ i, Fin (b.r i)) : Dsp b p ≠ ⊥ := by
  intro h
  have hΛ : ∀ x ∈ Λ, cp b p x = 0 := by
    intro x hx
    have hx' : x ∈ ratSpan Λ := Submodule.subset_span hx
    have := cp_mem_Dsp b p hx'
    rw [h] at this
    exact (Submodule.mem_bot ℚ).1 this
  have hker : (⊤ : Submodule ℝ (RE d)) ≤ LinearMap.ker (cp b p) := by
    rw [← IsZLattice.span_top (K := ℝ) (L := Λ)]
    exact Submodule.span_le.2 fun x hx => hΛ x hx
  let w : Fin (b.a p.1) → ℝ := fun _ => 1
  have hw : copy b p.1 p.2 w ∈ LinearMap.ker (cp b p) := hker trivial
  rw [LinearMap.mem_ker, cp_apply, e_copy] at hw
  have hw0 : copy b p.1 p.2 w = 0 := by simpa using hw
  have := congrArg (fun z => b.e z p.1 p.2) hw0
  simp only [e_copy, Pi.single_eq_same, map_zero, Pi.zero_apply] at this
  have h1 := congrFun this ⟨0, b.apos p.1⟩
  simp [w] at h1

def ec (p : Σ i, Fin (b.r i)) : RE d →ₗ[ℝ] (Fin (b.a p.1) → ℝ) where
  toFun x := b.e x p.1 p.2
  map_add' x y := by simp only [map_add, Pi.add_apply]
  map_smul' c x := by simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

instance finiteDsp (p : Σ i, Fin (b.r i)) : FiniteDimensional ℚ (Dsp b p) :=
  Submodule.finiteDimensional_of_le (inf_le_left : Dsp b p ≤ ratSpan Λ)

def orbitSpan (z : RE d) : Submodule ℚ (RE d) := Submodule.span ℚ (Set.range fun g : G => act g z)

omit [Fintype ι] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma orbitSpan_le {p : Σ i, Fin (b.r i)} {z : RE d} (hz : z ∈ Dsp b p) : orbitSpan (act := act) z ≤ Dsp b p := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨g, rfl⟩
  exact act_mem_Dsp b g hz

omit [Fintype ι] [IsZLattice ℝ Λ] in
lemma orbit_finrank_ge {p : Σ i, Fin (b.r i)} {z : RE d} (hz : z ∈ Dsp b p) (hz0 : z ≠ 0) :
    b.a p.1 ≤ Module.finrank ℚ (orbitSpan (act := act) z) := by
  have : FiniteDimensional ℚ (orbitSpan (act := act) z) :=
    Submodule.finiteDimensional_of_le (orbitSpan_le b hz)
  let W : Submodule ℚ (Fin (b.a p.1) → ℝ) := (orbitSpan (act := act) z).map ((ec b p).restrictScalars ℚ)
  have hS : (Set.range fun g : G => b.ρ p.1 g (b.e z p.1 p.2)) ⊆ (W : Set _) := by
    rintro _ ⟨g, rfl⟩
    refine ⟨act g z, Submodule.subset_span ⟨g, rfl⟩, ?_⟩
    simp [ec, b.equivariant]
  obtain ⟨s, hsS, hspan, hli⟩ := exists_linearIndependent ℝ (Set.range fun g : G => b.ρ p.1 g (b.e z p.1 p.2))
  have hfin : s.Finite := hli.setFinite
  have hli' : LinearIndependent ℚ (fun x : s => (⟨x.1, hS (hsS x.2)⟩ : W)) := by
    apply LinearIndependent.of_comp W.subtype
    exact hli.restrict_scalars' ℚ
  have := hfin.fintype
  have hcard := hli'.fintype_card_le_finrank
  have hcards : Fintype.card s = b.a p.1 := by
    have h1 := finrank_span_eq_card hli
    rw [Subtype.range_coe, hspan, orbit_span_top b hz hz0] at h1
    simpa using h1.symm
  have hW : Module.finrank ℚ W ≤ Module.finrank ℚ (orbitSpan (act := act) z) := Submodule.finrank_map_le _ _
  omega

omit [Fintype ι] in
lemma finrank_Dsp_ge (p : Σ i, Fin (b.r i)) : b.a p.1 ≤ Module.finrank ℚ (Dsp b p) := by
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Dsp_ne_bot b p)
  exact (orbit_finrank_ge b hz hz0).trans (Submodule.finrank_mono (orbitSpan_le b hz))

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma sum_a : ∑ p : (Σ i, Fin (b.r i)), b.a p.1 = d := by
  have h1 := b.e.finrank_eq
  rw [finrank_euclideanSpace_fin] at h1
  refine Eq.trans ?_ h1.symm
  rw [Module.finrank_pi_fintype, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Module.finrank_pi_fintype]

lemma sum_finrank_Dsp_le : ∑ p, Module.finrank ℚ (Dsp b p) ≤ d := by
  let Φ : (∀ p : (Σ i, Fin (b.r i)), Dsp b p) →ₗ[ℚ] ratSpan Λ :=
    LinearMap.codRestrict (ratSpan Λ) (∑ p, (Dsp b p).subtype ∘ₗ LinearMap.proj p) (fun f => by
      rw [LinearMap.sum_apply]
      exact Submodule.sum_mem _ fun p _ => ((mem_Dsp b).1 (f p).2).1)
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h0 : ∑ p, (f p : RE d) = 0 := by
      have := congrArg Subtype.val hf
      simpa [Φ, LinearMap.sum_apply] using this
    funext q
    have h1 : ∑ p, cp b q (f p : RE d) = 0 := by
      rw [← map_sum, h0, map_zero]
    have h2 : ∑ p, cp b q (f p : RE d) = (f q : RE d) := by
      rw [Finset.sum_eq_single q]
      · exact ((mem_Dsp b).1 (f q).2).2
      · intro p _ hp
        have := ((mem_Dsp b).1 (f p).2).2
        rw [← this, cp_cp_ne b (Ne.symm hp)]
      · simp
    have : (f q : RE d) = 0 := h2.symm.trans h1
    exact Subtype.ext this
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype] at this
  exact this.trans (finrank_ratSpan_le (Λ := Λ))

lemma finrank_Dsp (p : Σ i, Fin (b.r i)) : Module.finrank ℚ (Dsp b p) = b.a p.1 := by
  have hge := finrank_Dsp_ge b
  have hsum := sum_finrank_Dsp_le b
  have ha := sum_a b
  by_contra hne
  have hlt : b.a p.1 < Module.finrank ℚ (Dsp b p) := lt_of_le_of_ne (hge p) (Ne.symm hne)
  have := Finset.sum_lt_sum (fun q _ => hge q) ⟨p, Finset.mem_univ _, hlt⟩
  omega

omit [Fintype ι] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma iso_of_map (A : G →* Matrix.orthogonalGroup (Fin d) ℝ) (hA : ∀ g x, orthAct A g x = act g x)
    {N N' : Submodule ℚ (RE d)} (π : RE d →ₗ[ℝ] RE d) (hcomm : ∀ g x, π (act g x) = act g (π x))
    (hmap : ∀ x ∈ N, π x ∈ N') (hinj : ∀ x ∈ N, π x = 0 → x = 0)
    (hsurj : ∀ y ∈ N', ∃ x ∈ N, π x = y) : EquivariantIso A N N' := by
  let f : N →ₗ[ℚ] N' := LinearMap.codRestrict N' ((π.restrictScalars ℚ).domRestrict N)
    (fun x => hmap x x.2)
  have hf : ∀ x : N, ((f x : N') : RE d) = π x := fun x => rfl
  have hbij : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have : π x = 0 := by
        have := congrArg Subtype.val hx
        rwa [hf] at this
      exact Subtype.ext (hinj x x.2 this)
    · intro y
      obtain ⟨x, hx, hxy⟩ := hsurj y y.2
      exact ⟨⟨x, hx⟩, Subtype.ext (by rw [hf]; exact hxy)⟩
  refine ⟨LinearEquiv.ofBijective f hbij, ?_⟩
  intro g x y hxy
  have h1 : (((LinearEquiv.ofBijective f hbij) x : N') : RE d) = π x := rfl
  have h2 : (((LinearEquiv.ofBijective f hbij) y : N') : RE d) = π y := rfl
  have hxy' : act g (x : RE d) = (y : RE d) := by rw [← hA]; exact hxy
  change orthAct A g ((((LinearEquiv.ofBijective f hbij) x : N') : RE d)) =
    (((LinearEquiv.ofBijective f hbij) y : N') : RE d)
  rw [h1, h2, hA, ← hcomm, hxy']

omit [Fintype ι] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma iso_trans (A : G →* Matrix.orthogonalGroup (Fin d) ℝ) {N N' N'' : Submodule ℚ (RE d)}
    (h1 : EquivariantIso A N N') (h2 : EquivariantIso A N' N'') : EquivariantIso A N N'' := by
  obtain ⟨f, hf⟩ := h1
  obtain ⟨f', hf'⟩ := h2
  refine ⟨f.trans f', ?_⟩
  intro g x y hxy
  exact hf' g (f x) (f y) (hf g x y hxy)

omit [Fintype ι] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma iso_symm (A : G →* Matrix.orthogonalGroup (Fin d) ℝ) {N N' : Submodule ℚ (RE d)}
    (hN : IsInvariant A N) (h : EquivariantIso A N N') : EquivariantIso A N' N := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f.symm, ?_⟩
  intro g x y hxy
  have hx' : orthAct A g (f.symm x : RE d) ∈ N := hN g _ (f.symm x).2
  have := hf g (f.symm x) ⟨_, hx'⟩ rfl
  rw [LinearEquiv.apply_symm_apply] at this
  have hy : y = f ⟨_, hx'⟩ := Subtype.ext (by rw [← this, hxy])
  rw [hy, LinearEquiv.symm_apply_apply]


omit [Fintype ι] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma coord_eq_zero {q : Σ i, Fin (b.r i)} {x : RE d} (h : cp b q x = 0) : b.e x q.1 q.2 = 0 := by
  have := congrArg (fun z => b.e z q.1 q.2) h
  simpa [e_cp] using this

def Supp (i : ι) (x : RE d) : Prop := ∀ q : (Σ i, Fin (b.r i)), q.1 ≠ i → cp b q x = 0

def NI : Prop := ∀ i j : ι, i ≠ j → ∃ g : G,
    ((∀ x ∈ b.part {i}, act g x = x) ∧ ∃ x ∈ b.part {j}, act g x ≠ x) ∨
    ((∀ x ∈ b.part {j}, act g x = x) ∧ ∃ x ∈ b.part {i}, act g x ≠ x)

omit [Fintype ι] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma mem_part_of_supp {i : ι} {x : RE d} (h : Supp b i x) : x ∈ b.part {i} := by
  intro j hj
  funext m
  have hji : j ≠ i := by simpa using hj
  have := coord_eq_zero b (h ⟨j, m⟩ hji)
  simpa using this

omit [Fintype ι] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma supp_of_mem_part {i : ι} {x : RE d} (h : x ∈ b.part {i}) : Supp b i x := by
  intro q hq
  have : b.e x q.1 = 0 := h q.1 (by simpa using hq)
  rw [cp_apply, this]
  simp

omit [Fintype ι] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma Supp_of_Dsp {p : Σ i, Fin (b.r i)} {z : RE d} (hz : z ∈ Dsp b p) : Supp b p.1 z := by
  intro q hq
  have hqp : q ≠ p := fun h => hq (by rw [h])
  have := ((mem_Dsp b).1 hz).2
  rw [← this, cp_cp_ne b hqp]

omit [Fintype ι] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma fixed_of_rho_one {i : ι} {g : G} (h : b.ρ i g = 1) {x : RE d} (hx : Supp b i x) :
    act g x = x := by
  apply b.e.injective
  funext j m
  rw [b.equivariant]
  by_cases hj : j = i
  · subst hj
    simp [h]
  · have := coord_eq_zero b (hx ⟨j, m⟩ hj)
    simp only at this
    rw [this]
    simp

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma exists_cp_ne_zero {i : ι} {x : RE d} (hx : Supp b i x) (hx0 : x ≠ 0) :
    ∃ l : Fin (b.r i), cp b ⟨i, l⟩ x ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  apply hx0
  rw [← sum_cp b x]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases hq : q.1 = i
  · obtain ⟨j, m⟩ := q
    simp only at hq
    subst hq
    exact hcon m
  · exact hx q hq

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma rho_eq_one_of_fixed {i : ι} {N : Submodule ℚ (RE d)} (hN : N ≤ ratSpan Λ) (hN0 : N ≠ ⊥)
    (hsupp : ∀ x ∈ N, Supp b i x) {g : G} (hfix : ∀ x ∈ N, act g x = x) : b.ρ i g = 1 := by
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN0
  obtain ⟨l, hl⟩ := exists_cp_ne_zero b (hsupp z hz) hz0
  have hw : cp b ⟨i, l⟩ z ∈ Dsp b ⟨i, l⟩ := cp_mem_Dsp b _ (hN hz)
  have hfixw : act g (cp b ⟨i, l⟩ z) = cp b ⟨i, l⟩ z := by
    rw [← cp_act, hfix z hz]
  have hspan := orbit_span_top b hw hl
  have hy : b.ρ i g (b.e (cp b ⟨i, l⟩ z) i l) = b.e (cp b ⟨i, l⟩ z) i l := by
    have := congrArg (fun z => b.e z i l) hfixw
    simpa [b.equivariant] using this
  have hker : (⊤ : Submodule ℝ (Fin (b.a i) → ℝ)) ≤ LinearMap.ker (b.ρ i g - 1) := by
    rw [← hspan]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨h, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    have hc : b.ρ i g (b.ρ i h (b.e (cp b ⟨i, l⟩ z) i l)) = b.ρ i h (b.ρ i g (b.e (cp b ⟨i, l⟩ z) i l)) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_comm]
    rw [hc, hy]
  refine LinearMap.ext fun v => ?_
  have := hker (Submodule.mem_top (x := v))
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
  simpa using this


def Kq (N : Submodule ℚ (RE d)) (q : Σ i, Fin (b.r i)) : Submodule ℚ (RE d) :=
  N ⊓ LinearMap.ker ((cp b q).restrictScalars ℚ)

omit [Fintype ι] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma mem_Kq {N : Submodule ℚ (RE d)} {q : Σ i, Fin (b.r i)} {x : RE d} :
    x ∈ Kq b N q ↔ x ∈ N ∧ cp b q x = 0 := by
  simp [Kq]

def blockQ (i : ι) : Submodule ℚ (RE d) := ⨆ l : Fin (b.r i), Dsp b ⟨i, l⟩

omit [Fintype ι] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma Dsp_le_blockQ (i : ι) (l : Fin (b.r i)) : Dsp b ⟨i, l⟩ ≤ blockQ b i :=
  le_iSup (fun l : Fin (b.r i) => Dsp b ⟨i, l⟩) l

omit [Fintype ι] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma blockQ_le (i : ι) : blockQ b i ≤ ratSpan Λ :=
  iSup_le fun _ => inf_le_left

omit [Fintype ι] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma supp_of_mem_blockQ {i : ι} {x : RE d} (hx : x ∈ blockQ b i) : Supp b i x := by
  refine Submodule.iSup_induction (fun l : Fin (b.r i) => Dsp b ⟨i, l⟩) (motive := fun x => Supp b i x)
    hx ?_ ?_ ?_
  · intro l x hx
    exact Supp_of_Dsp b hx
  · intro q _; simp
  · intro x y hx hy q hq
    rw [map_add, hx q hq, hy q hq, add_zero]

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma mem_blockQ_of_supp {i : ι} {x : RE d} (hx : x ∈ ratSpan Λ) (h : Supp b i x) :
    x ∈ blockQ b i := by
  have hs := sum_cp b x
  rw [Fintype.sum_sigma, Finset.sum_eq_single i] at hs
  · rw [← hs]
    exact Submodule.sum_mem _ fun l _ => Dsp_le_blockQ b i l (cp_mem_Dsp b _ hx)
  · intro j _ hj
    exact Finset.sum_eq_zero fun l _ => h ⟨j, l⟩ hj
  · simp

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma supp_unique {i j : ι} {x : RE d} (hi : Supp b i x) (hj : Supp b j x) (hx : x ≠ 0) : i = j := by
  by_contra hij
  obtain ⟨l, hl⟩ := exists_cp_ne_zero b hi hx
  exact hl (hj ⟨i, l⟩ hij)


def mv (i : ι) (l l' : Fin (b.r i)) : RE d →ₗ[ℝ] RE d := (copy b i l).comp (ec b ⟨i, l'⟩)

omit [Fintype ι] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma mv_apply (i : ι) (l l' : Fin (b.r i)) (x : RE d) : mv b i l l' x = copy b i l (b.e x i l') := rfl

omit [Fintype ι] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma mv_act (i : ι) (l l' : Fin (b.r i)) (g : G) (x : RE d) :
    mv b i l l' (act g x) = act g (mv b i l l' x) := by
  rw [mv_apply, mv_apply, act_copy, b.equivariant]

omit [Fintype ι] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma mv_mem_ratSpan (i : ι) (l l' : Fin (b.r i)) {x : RE d} (hx : x ∈ ratSpan Λ) :
    mv b i l l' x ∈ ratSpan Λ := by
  obtain ⟨n, hn, h⟩ := mem_ratSpan_iff.1 hx
  obtain ⟨m, hm, h'⟩ := b.rational _ h i l' l
  refine mem_ratSpan_iff.2 ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  have e1 : mv b i l l' (n • x) = n • mv b i l l' x := map_nsmul _ _ _
  have e2 : (m * n) • mv b i l l' x = m • mv b i l l' (n • x) := by
    rw [e1, mul_smul]
  rw [e2, mv_apply]
  simpa [copy] using h'

omit [Fintype ι] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma copy_eq_zero {i : ι} {l : Fin (b.r i)} {w : Fin (b.a i) → ℝ} (h : copy b i l w = 0) : w = 0 := by
  have := congrArg (fun y => b.e y i l) h
  simpa [e_copy] using this

omit [Fintype ι] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma mv_mem_Dsp (i : ι) (l l' : Fin (b.r i)) {z : RE d} (hz : z ∈ Dsp b ⟨i, l'⟩) :
    mv b i l l' z ∈ Dsp b ⟨i, l⟩ := by
  refine (mem_Dsp b).2 ⟨mv_mem_ratSpan b i l l' ((mem_Dsp b).1 hz).1, ?_⟩
  rw [mv_apply, cp_apply, e_copy]
  simp

omit [Fintype ι] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma mv_mv (i : ι) (l l' : Fin (b.r i)) {z : RE d} (hz : z ∈ Dsp b ⟨i, l⟩) :
    mv b i l l' (mv b i l' l z) = z := by
  rw [mv_apply, mv_apply, e_copy]
  simp only [Pi.single_eq_same]
  have := ((mem_Dsp b).1 hz).2
  rw [cp_apply] at this
  exact this



instance finiteBlockQ (i : ι) : FiniteDimensional ℚ (blockQ b i) :=
  Submodule.finiteDimensional_of_le (blockQ_le b i)



lemma finrank_blockQ_ge (i : ι) : 2 * b.a i ≤ Module.finrank ℚ (blockQ b i) := by
  have h2 : 2 ≤ b.r i := b.mult i
  let l0 : Fin (b.r i) := ⟨0, by omega⟩
  let l1 : Fin (b.r i) := ⟨1, by omega⟩
  have hne : (⟨i, l0⟩ : Σ i, Fin (b.r i)) ≠ ⟨i, l1⟩ := by
    intro h
    have h' : l0 = l1 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    have := congrArg Fin.val h'
    simp [l0, l1] at this
  have hdisj : Disjoint (Dsp b ⟨i, l0⟩) (Dsp b ⟨i, l1⟩) := by
    rw [Submodule.disjoint_def]
    intro x h0 h1
    have e0 := ((mem_Dsp b).1 h0).2
    have e1 := ((mem_Dsp b).1 h1).2
    calc x = cp b ⟨i, l0⟩ x := e0.symm
      _ = cp b ⟨i, l0⟩ (cp b ⟨i, l1⟩ x) := by rw [e1]
      _ = 0 := cp_cp_ne b hne x
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Dsp b ⟨i, l0⟩) (Dsp b ⟨i, l1⟩)
  rw [disjoint_iff.1 hdisj, finrank_bot, finrank_Dsp b, finrank_Dsp b] at hsum
  have hle : Dsp b ⟨i, l0⟩ ⊔ Dsp b ⟨i, l1⟩ ≤ blockQ b i :=
    sup_le (Dsp_le_blockQ b i l0) (Dsp_le_blockQ b i l1)
  have := Submodule.finrank_mono hle
  simp only [] at hsum
  omega


section WithA
variable (A : G →* Matrix.orthogonalGroup (Fin d) ℝ) (hA : ∀ g x, orthAct A g x = act g x)

include hA in
omit [Fintype ι] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma Dsp_isInvariant (p : Σ i, Fin (b.r i)) : IsInvariant A (Dsp b p) := by
  intro g x hx
  rw [hA]
  exact act_mem_Dsp b g hx

include hA in
lemma Dsp_isConstituent (p : Σ i, Fin (b.r i)) : IsConstituent A Λ (Dsp b p) := by
  refine ⟨inf_le_left, Dsp_ne_bot b p, Dsp_isInvariant b A hA p, ?_⟩
  intro N' hle hinv
  by_cases h : N' = ⊥
  · exact Or.inl h
  right
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hzD := hle hz
  have hO : orbitSpan (act := act) z ≤ N' := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, rfl⟩
    have := hinv g z hz
    rwa [hA] at this
  have hge := orbit_finrank_ge b hzD hz0
  have hEq := finrank_Dsp b p
  have h2 : orbitSpan (act := act) z = Dsp b p :=
    Submodule.eq_of_le_of_finrank_le (orbitSpan_le b hzD) (by omega)
  refine le_antisymm hle ?_
  rw [← h2]
  exact hO


include hA in
omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma no_iso (hNI : NI b) {i j : ι} (hij : i ≠ j) {N N' : Submodule ℚ (RE d)}
    (hN : N ≤ ratSpan Λ) (hN0 : N ≠ ⊥) (hNi : ∀ x ∈ N, Supp b i x) (hNinv : IsInvariant A N)
    (hN' : N' ≤ ratSpan Λ) (hN0' : N' ≠ ⊥) (hNj : ∀ x ∈ N', Supp b j x)
    (h : EquivariantIso A N N') : False := by
  obtain ⟨g, hg⟩ := hNI i j hij
  obtain ⟨f, hf⟩ := h
  rcases hg with ⟨h1, x0, hx0, h2⟩ | ⟨h1, x0, hx0, h2⟩
  · have hρ : b.ρ j g = 1 := by
      refine rho_eq_one_of_fixed b hN' hN0' hNj fun x' hx' => ?_
      have hx : (f.symm ⟨x', hx'⟩ : RE d) ∈ N := (f.symm ⟨x', hx'⟩).2
      have h3 : act g (f.symm ⟨x', hx'⟩ : RE d) = (f.symm ⟨x', hx'⟩ : RE d) :=
        h1 _ (mem_part_of_supp b (hNi _ hx))
      have h4 := hf g (f.symm ⟨x', hx'⟩) (f.symm ⟨x', hx'⟩) (by rw [hA]; exact h3)
      rw [LinearEquiv.apply_symm_apply, hA] at h4
      exact h4
    exact h2 (fixed_of_rho_one b hρ (supp_of_mem_part b hx0))
  · have hρ : b.ρ i g = 1 := by
      refine rho_eq_one_of_fixed b hN hN0 hNi fun x hx => ?_
      have h3 : act g (f ⟨x, hx⟩ : RE d) = (f ⟨x, hx⟩ : RE d) :=
        h1 _ (mem_part_of_supp b (hNj _ (f ⟨x, hx⟩).2))
      have hx2 : orthAct A g x ∈ N := hNinv g x hx
      have h4 := hf g ⟨x, hx⟩ ⟨_, hx2⟩ rfl
      rw [hA] at h4
      have h5 : f ⟨x, hx⟩ = f ⟨_, hx2⟩ := Subtype.ext (by rw [← h4, h3])
      have h6 : x = orthAct A g x := congrArg Subtype.val (f.injective h5)
      rw [← hA]
      exact h6.symm
    exact h2 (fixed_of_rho_one b hρ (supp_of_mem_part b hx0))

include hA in
omit [Fintype ι] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma isoD (i : ι) (l l' : Fin (b.r i)) : EquivariantIso A (Dsp b ⟨i, l'⟩) (Dsp b ⟨i, l⟩) := by
  refine iso_of_map A hA (mv b i l l') (mv_act b i l l') (fun x hx => mv_mem_Dsp b i l l' hx) ?_ ?_
  · intro z hz h0
    have := copy_eq_zero b (by rwa [mv_apply] at h0)
    have h2 : copy b i l' (b.e z i l') = z := ((mem_Dsp b).1 hz).2
    rw [this, map_zero] at h2
    exact h2.symm
  · intro y hy
    exact ⟨mv b i l' l y, mv_mem_Dsp b i l' l hy, mv_mv b i l l' hy⟩

include hA in
omit [Fintype ι] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma Kq_invariant {N : Submodule ℚ (RE d)} (hN : IsInvariant A N) (q : Σ i, Fin (b.r i)) :
    IsInvariant A (Kq b N q) := by
  intro g y hy
  obtain ⟨hyN, hy0⟩ := (mem_Kq b).1 hy
  refine (mem_Kq b).2 ⟨hN g y hyN, ?_⟩
  rw [hA, cp_act, hy0, map_zero]

include hA in
lemma iso_of_Kq_bot {N : Submodule ℚ (RE d)} (hNc : IsConstituent A Λ N) (q : Σ i, Fin (b.r i))
    (hq : Kq b N q = ⊥) : EquivariantIso A N (Dsp b q) := by
  refine iso_of_map A hA (cp b q) (cp_act b q) (fun x hx => cp_mem_Dsp b q (hNc.1 hx)) ?_ ?_
  · intro x hx h0
    have : x ∈ Kq b N q := (mem_Kq b).2 ⟨hx, h0⟩
    rw [hq] at this
    exact (Submodule.mem_bot ℚ).1 this
  · intro y hy
    let I : Submodule ℚ (RE d) := N.map ((cp b q).restrictScalars ℚ)
    have hI_le : I ≤ Dsp b q := by
      rintro _ ⟨x, hx, rfl⟩
      exact cp_mem_Dsp b q (hNc.1 hx)
    have hI_inv : IsInvariant A I := by
      rintro g _ ⟨x, hx, rfl⟩
      refine ⟨orthAct A g x, hNc.2.2.1 g x hx, ?_⟩
      show cp b q (orthAct A g x) = orthAct A g (cp b q x)
      rw [hA, hA, cp_act]
    have hI0 : I ≠ ⊥ := by
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNc.2.1
      intro h
      have h1 : cp b q x ∈ I := ⟨x, hx, rfl⟩
      rw [h] at h1
      have h0 : cp b q x = 0 := (Submodule.mem_bot ℚ).1 h1
      have : x ∈ Kq b N q := (mem_Kq b).2 ⟨hx, h0⟩
      rw [hq] at this
      exact hx0 ((Submodule.mem_bot ℚ).1 this)
    have hIe : I = Dsp b q :=
      ((Dsp_isConstituent b A hA q).2.2.2 I hI_le hI_inv).resolve_left hI0
    have h2 : y ∈ I := hIe ▸ hy
    obtain ⟨x, hx, hxy⟩ := h2
    exact ⟨x, hx, hxy⟩

include hA in
omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma exists_Kq_bot {N : Submodule ℚ (RE d)} (hNc : IsConstituent A Λ N) : ∃ q, Kq b N q = ⊥ := by
  by_contra hcon
  simp only [not_exists] at hcon
  apply hNc.2.1
  rw [eq_bot_iff]
  intro x hx
  have hall : ∀ q, cp b q x = 0 := by
    intro q
    have hK : Kq b N q = N :=
      (hNc.2.2.2 (Kq b N q) (inf_le_left : Kq b N q ≤ N)
        (Kq_invariant b A hA hNc.2.2.1 q)).resolve_left (hcon q)
    have : x ∈ Kq b N q := by rw [hK]; exact hx
    exact ((mem_Kq b).1 this).2
  rw [← sum_cp b x]
  simp [hall]

include hA in
lemma constituent_struct (hNI : NI b) {N : Submodule ℚ (RE d)} (hNc : IsConstituent A Λ N) :
    ∃ (i : ι) (l : Fin (b.r i)), (∀ x ∈ N, Supp b i x) ∧ EquivariantIso A N (Dsp b ⟨i, l⟩) := by
  obtain ⟨p, hp⟩ := exists_Kq_bot b A hA hNc
  have hiso : EquivariantIso A N (Dsp b p) := iso_of_Kq_bot b A hA hNc p hp
  refine ⟨p.1, p.2, ?_, hiso⟩
  intro x hx q hq
  have hK : Kq b N q = ⊥ ∨ Kq b N q = N :=
    hNc.2.2.2 (Kq b N q) (inf_le_left : Kq b N q ≤ N) (Kq_invariant b A hA hNc.2.2.1 q)
  rcases hK with h | h
  · exfalso
    have hiso' := iso_of_Kq_bot b A hA hNc q h
    have h3 := iso_trans A (iso_symm A hNc.2.2.1 hiso) hiso'
    exact no_iso b A hA hNI (Ne.symm hq) (inf_le_left : Dsp b p ≤ ratSpan Λ) (Dsp_ne_bot b p)
      (fun z hz => Supp_of_Dsp b hz) (Dsp_isInvariant b A hA p)
      (inf_le_left : Dsp b q ≤ ratSpan Λ) (Dsp_ne_bot b q) (fun z hz => Supp_of_Dsp b hz) h3
  · have : x ∈ Kq b N q := by rw [h]; exact hx
    exact ((mem_Kq b).1 this).2

include hA in
lemma isotypic_eq (hNI : NI b) {N : Submodule ℚ (RE d)} (hNc : IsConstituent A Λ N) :
    ∃ i, (∀ x ∈ N, Supp b i x) ∧ isotypic A Λ N = blockQ b i ∧ Module.finrank ℚ N = b.a i := by
  obtain ⟨i, l0, hsupp, hiso0⟩ := constituent_struct b A hA hNI hNc
  refine ⟨i, hsupp, ?_, ?_⟩
  · apply le_antisymm
    · refine iSup₂_le fun N' hN' => ?_
      obtain ⟨hN'c, hNN'⟩ := hN'
      obtain ⟨i', l', hsupp', _⟩ := constituent_struct b A hA hNI hN'c
      by_cases hii : i = i'
      · subst hii
        intro x hx
        exact mem_blockQ_of_supp b (hN'c.1 hx) (hsupp' x hx)
      · exfalso
        exact no_iso b A hA hNI hii hNc.1 hNc.2.1 hsupp hNc.2.2.1 hN'c.1 hN'c.2.1 hsupp' hNN'
    · refine iSup_le fun l => ?_
      exact le_iSup₂_of_le (Dsp b ⟨i, l⟩)
        ⟨Dsp_isConstituent b A hA _, iso_trans A hiso0 (isoD b A hA i l l0)⟩ le_rfl
  · obtain ⟨f, _⟩ := hiso0
    rw [f.finrank_eq]
    exact finrank_Dsp b _

include hA in
lemma Components_eq (hNI : NI b) : Components A Λ = Set.range (blockQ b) := by
  ext U
  constructor
  · rintro ⟨N, hNc, rfl⟩
    obtain ⟨i, _, h, _⟩ := isotypic_eq b A hA hNI hNc
    exact ⟨i, h.symm⟩
  · rintro ⟨i, rfl⟩
    have hl : 0 < b.r i := lt_of_lt_of_le (by norm_num) (b.mult i)
    have hc := Dsp_isConstituent b A hA ⟨i, ⟨0, hl⟩⟩
    obtain ⟨j, hs, h, _⟩ := isotypic_eq b A hA hNI hc
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Dsp_ne_bot b ⟨i, ⟨0, hl⟩⟩)
    have hij : i = j := supp_unique b (Supp_of_Dsp b hx) (hs x hx) hx0
    refine ⟨Dsp b ⟨i, ⟨0, hl⟩⟩, hc, ?_⟩
    rw [h, hij]

include hA in
lemma multiplicity_two (hNI : NI b) : MultiplicityAtLeastTwo A Λ := by
  intro N hNc
  obtain ⟨i, _, h, hf⟩ := isotypic_eq b A hA hNI hNc
  rw [h, hf]
  exact finrank_blockQ_ge b i

end WithA


lemma blockQ_injective : Function.Injective (blockQ b) := by
  intro i j hij
  have hl : 0 < b.r i := lt_of_lt_of_le (by norm_num) (b.mult i)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Dsp_ne_bot b ⟨i, ⟨0, hl⟩⟩)
  have h1 : Supp b i x := Supp_of_Dsp b hx
  have hx' : x ∈ blockQ b j := hij ▸ Dsp_le_blockQ b i ⟨0, hl⟩ hx
  exact supp_unique b h1 (supp_of_mem_blockQ b hx') hx0

omit [Fintype ι] in
lemma copy_mem_span (q : Σ i, Fin (b.r i)) (w : Fin (b.a q.1) → ℝ) :
    copy b q.1 q.2 w ∈ Submodule.span ℝ (Dsp b q : Set (RE d)) := by
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Dsp_ne_bot b q)
  have hspan := orbit_span_top b hz hz0
  have hcz : copy b q.1 q.2 (b.e z q.1 q.2) = z := ((mem_Dsp b).1 hz).2
  have hle : (⊤ : Submodule ℝ (Fin (b.a q.1) → ℝ)) ≤
      Submodule.comap (copy b q.1 q.2) (Submodule.span ℝ (Dsp b q : Set (RE d))) := by
    rw [← hspan]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    change copy b q.1 q.2 (b.ρ q.1 g (b.e z q.1 q.2)) ∈ Submodule.span ℝ (Dsp b q : Set (RE d))
    rw [← act_copy, hcz]
    exact Submodule.subset_span (act_mem_Dsp b g hz)
  exact hle (Submodule.mem_top (x := w))

lemma part_le_span (S : Finset ι) :
    (b.part S : Set (RE d)) ⊆ Submodule.span ℝ (⋃ i ∈ S, (blockQ b i : Set (RE d))) := by
  intro x hx
  rw [← sum_cp b x]
  refine Submodule.sum_mem _ fun q _ => ?_
  by_cases hq : q.1 ∈ S
  · refine Submodule.span_mono ?_ (copy_mem_span b q (b.e x q.1 q.2))
    intro y hy
    exact Set.mem_biUnion hq (Dsp_le_blockQ b q.1 q.2 hy)
  · have : b.e x q.1 = 0 := hx q.1 hq
    rw [cp_apply, this]
    simp

omit [Fintype ι] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma span_le_part (S : Finset ι) :
    Submodule.span ℝ (⋃ i ∈ S, (blockQ b i : Set (RE d))) ≤ b.part S := by
  refine Submodule.span_le.2 ?_
  intro x hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨i, hi, hxi⟩ := hx
  intro j hj
  have hji : j ≠ i := fun h => hj (h ▸ hi)
  funext m
  have := coord_eq_zero b (supp_of_mem_blockQ b hxi ⟨j, m⟩ hji)
  simpa using this

lemma sumSpan_blockQ (S : Finset ι) : sumSpan ((blockQ b) '' (S : Set ι)) = b.part S := by
  unfold sumSpan
  rw [Set.biUnion_image]
  refine le_antisymm ?_ ?_
  · have h := span_le_part b S
    simpa using h
  · intro x hx
    have h := part_le_span b S hx
    simpa using h


section WithA2
variable (A : G →* Matrix.orthogonalGroup (Fin d) ℝ) (hA : ∀ g x, orthAct A g x = act g x)

include hA in
lemma sectionCriterion_of (hNI : NI b) (τ : ℝ)
    (h : ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ →
      (Module.finrank ℝ (b.part S) : ℝ) * Real.log ((d : ℝ) / Module.finrank ℝ (b.part S)) +
        τ * min (S.card : ℝ) ((Finset.univ \ S).card : ℝ) ≤
      2 * Real.log (sectionCovol Λ (b.part S))) :
    SectionCriterion A Λ τ := by
  intro S hS hne hproper
  rw [Components_eq b A hA hNI] at hS hproper
  have hinj := blockQ_injective b
  classical
  let S₀ : Finset ι := Finset.univ.filter (fun i => blockQ b i ∈ S)
  have hSeq : S = blockQ b '' (S₀ : Set ι) := by
    ext U
    constructor
    · intro hU
      obtain ⟨i, rfl⟩ := hS hU
      exact ⟨i, by simpa [S₀] using hU, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      simpa [S₀] using hi
  have hS₀ne : S₀.Nonempty := by
    obtain ⟨U, hU⟩ := hne
    obtain ⟨i, rfl⟩ := hS hU
    exact ⟨i, by simpa [S₀] using hU⟩
  have hS₀ne' : S₀ ≠ Finset.univ := by
    intro h0
    apply hproper
    rw [hSeq, h0]
    simp
  have hc1 : S.ncard = S₀.card := by
    rw [hSeq, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  have hc2 : (Set.range (blockQ b) \ S).ncard = (Finset.univ \ S₀).card := by
    have : Set.range (blockQ b) \ S = blockQ b '' ((Finset.univ \ S₀ : Finset ι) : Set ι) := by
      rw [hSeq, ← Set.image_univ, ← Set.image_sdiff hinj]
      congr 1
      ext i
      simp
    rw [this, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  rw [Components_eq b A hA hNI, hc1, hc2, hSeq, sumSpan_blockQ b S₀]
  exact h S₀ hS₀ne hS₀ne'

end WithA2

end Lat

end Fin

end Bridge
end SpherePack
