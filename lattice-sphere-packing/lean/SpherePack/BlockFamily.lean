module

public import SpherePack.BlockProbability
public import SpherePack.BlockScale
public import SpherePack.BlockSections
public import SpherePack.AvgLat

@[expose] public section

open Matrix MeasureTheory
noncomputable section
namespace SpherePack.Blocks

section

variable {V : Type} [NormedAddCommGroup V] {Γ : Submodule ℤ V} {ι : Type}

private def selectKernel {p : ℕ} (φ : Γ →+ (ι → ZMod p)) : Submodule ℤ V :=
  (φ.ker.map Γ.toAddSubgroup.subtype).toIntSubmodule

private theorem kernel_le {p : ℕ} (φ : Γ →+ (ι → ZMod p)) : selectKernel φ ≤ Γ := by
  rintro _ ⟨y, _, rfl⟩
  exact y.2

private theorem mem_kernel {p : ℕ} (φ : Γ →+ (ι → ZMod p)) (x : Γ) :
    (x : V) ∈ selectKernel φ ↔ φ x = 0 := by
  constructor
  · rintro ⟨y, hy, h⟩
    exact (congrArg φ (Subtype.ext h)).symm.trans hy
  · exact fun hx => ⟨x, hx, rfl⟩

end

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ι : Type} [Fintype ι] {Γ : Submodule ℤ V}

private theorem kernel_lattice [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {p : ℕ} [Fact p.Prime] (φ : Γ →+ (ι → ZMod p)) (hs : Function.Surjective φ)
    (f : V ≃ₗ[ℝ] V) (hd : |LinearMap.det f.toLinearMap| = (p : ℝ)⁻¹ ^ Fintype.card ι) :
    let L := (selectKernel φ).map (f.toLinearMap.restrictScalars ℤ)
    (∃ _ : DiscreteTopology L, IsZLattice ℝ L) ∧ ZLattice.covolume L = ZLattice.covolume Γ := by
  classical
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : DiscreteTopology (selectKernel φ) :=
    DiscreteTopology.of_subset (s := (Γ : Set V)) (inferInstanceAs (DiscreteTopology Γ)) (kernel_le φ)
  have : IsZLattice ℝ (selectKernel φ) := by
    constructor
    rw [eq_top_iff, ← IsZLattice.span_top (K := ℝ) (L := Γ)]
    apply Submodule.span_le.2
    intro x hx
    have hz : (p : ℤ) • x ∈ selectKernel φ := by
      rw [show (p : ℤ) • x = (((p : ℤ) • (⟨x, hx⟩ : Γ) : Γ) : V) by rfl, mem_kernel, map_zsmul]
      funext i
      simp
    have he : x = (p : ℝ)⁻¹ • ((p : ℤ) • x) := by
      rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, Int.cast_natCast, inv_mul_cancel₀ hp, one_smul]
    rw [SetLike.mem_coe, he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hz)
  have hind : (selectKernel φ).toAddSubgroup.relIndex Γ.toAddSubgroup = p ^ Fintype.card ι := by
    rw [selectKernel, AddSubgroup.toIntSubmodule_toAddSubgroup, AddSubgroup.relIndex]
    change (AddSubgroup.comap Γ.toAddSubgroup.subtype
      (AddSubgroup.map Γ.toAddSubgroup.subtype φ.ker)).index = _
    rw [AddSubgroup.comap_map_eq_self_of_injective Subtype.val_injective, AddSubgroup.index_ker,
      AddMonoidHom.range_eq_top_of_surjective _ hs, AddSubgroup.card_top, Nat.card_fun,
      Nat.card_zmod, Nat.card_eq_fintype_card]
  have hrel := ZLattice.covolume_div_covolume_eq_relIndex' (selectKernel φ) Γ (kernel_le φ)
  rw [hind, div_eq_iff (ZLattice.covolume_pos Γ volume).ne', Nat.cast_pow] at hrel
  let u := (Module.Free.chooseBasis ℤ (selectKernel φ)).ofZLatticeBasis ℝ (selectKernel φ)
  have hu : Submodule.span ℤ (Set.range u) = selectKernel φ :=
    (Module.Free.chooseBasis ℤ (selectKernel φ)).ofZLatticeBasis_span ℝ (selectKernel φ)
  have hm := AvgLat.map_span u f
  rw [hu] at hm
  dsimp only
  rw [hm]
  refine ⟨⟨inferInstance, inferInstance⟩, ?_⟩
  rw [AvgLat.covolume_span, AvgLat.vol_fd_map_toReal, ← AvgLat.covolume_span, hu, hrel, hd,
    ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hp, one_pow, one_mul]

variable {G : Type} [CommGroup G] [DecidableEq ι] {act : G →* (V ≃ₗᵢ[ℝ] V)}
  (b : Blocks act Γ ι)

private theorem kernel_sections [DiscreteTopology Γ]
    {p : ℕ} [Fact p.Prime] (φ : Γ →+ (ι → ZMod p))
    (hpre : ∀ v, ∃ x, φ x = v ∧ ∀ i, v i = 0 → b.e x i = 0)
    (hoff : ∀ x : Γ, ∀ i, b.e x i = 0 → φ x i = 0)
    (f : V ≃ₗ[ℝ] V) (hf : ∀ x i, b.e (f x) i = b.lam p i • b.e x i)
    (S : Finset ι) :
    ZLattice.covolume (((selectKernel φ).map (f.toLinearMap.restrictScalars ℤ)).comap
      ((b.part S).subtype.restrictScalars ℤ)) = b.vol S := by
  classical
  have hlat := b.sections.2.2.2 S
  let j : b.sec S →+ Γ :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ψ : b.sec S →+ (S → ZMod p) :=
    { toFun := fun x i => φ (j x) i
      map_zero' := by funext i; simp
      map_add' := fun _ _ => by funext i; simp }
  have hsur : Function.Surjective ψ := by
    intro v
    let v' : ι → ZMod p := fun i => if h : i ∈ S then v ⟨i,h⟩ else 0
    obtain ⟨x, hx, hxs⟩ := hpre v'
    have hpart : (x : V) ∈ b.part S := fun i hi => hxs i (by simp [v', hi])
    refine ⟨⟨⟨x, hpart⟩, x.property⟩, ?_⟩
    funext i
    change φ x i = v i
    simp [hx, v', i.property]
  have hker (x : b.part S) : (x : V) ∈ selectKernel φ ↔ x ∈ selectKernel ψ := by
    constructor
    · intro h
      let y : b.sec S := ⟨x, kernel_le φ h⟩
      have hy : φ (j y) = 0 := (mem_kernel φ (j y)).mp h
      exact (mem_kernel ψ y).mpr (funext fun i => congrFun hy i.val)
    · intro h
      let y : b.sec S := ⟨x, kernel_le ψ h⟩
      have hy := (mem_kernel ψ y).mp h
      apply (mem_kernel φ (j y)).mpr
      funext i
      by_cases hi : i ∈ S
      · exact congrFun hy ⟨i, hi⟩
      · exact hoff (j y) i (x.property i hi)
  obtain ⟨f', F, hf', hF, _, hdet, _⟩ := b.scaling
  have hp := (Fact.out : p.Prime).pos
  have hcoe (x : b.part S) : (F S p x : V) = f x := by
    rw [hF]
    apply b.e.injective
    funext i
    rw [hf' p hp, hf]
  have hd : |LinearMap.det (F S p).toLinearMap| = (p : ℝ)⁻¹ ^ Fintype.card S := by
    simpa only [Fintype.card_coe] using hdet S p hp
  have hmap : ((selectKernel φ).map (f.toLinearMap.restrictScalars ℤ)).comap
      ((b.part S).subtype.restrictScalars ℤ) =
      (selectKernel ψ).map ((F S p).toLinearMap.restrictScalars ℤ) := by
    ext v
    constructor
    · rintro ⟨x, hx, hxv⟩
      change f x = v.val at hxv
      have heq : ((F S p).symm v : V) = x := by
        apply f.injective
        rw [← hcoe, LinearEquiv.apply_symm_apply, hxv]
      exact ⟨(F S p).symm v, (hker _).mp (heq.symm ▸ hx), (F S p).apply_symm_apply v⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, (hker x).mpr hx, (hcoe x).symm⟩
  rw [hmap]
  exact (kernel_lattice ψ hsur (F S p) hd).2

theorem hyperplane_family_exact [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (p : ℕ) [Fact p.Prime] (hp : b.index < p)
    (f : V ≃ₗ[ℝ] V)
    (hf : ∀ x i, b.e (f x) i = b.lam p i • b.e x i)
    (hd : |LinearMap.det f.toLinearMap| = (p : ℝ)⁻¹ ^ Fintype.card ι)
    (w : ∀ i, Fin (b.a i) → ZMod p) (hw : ∀ i, w i ≠ 0)
    (he : ∀ i (g : G), ∃ c : ZMod p, ∀ x : Fin (b.a i) → ℤ,
      (∑ j, w i j * (((b.A i g *ᵥ x) j : ℤ) : ZMod p)) = c * ∑ j, w i j * (x j : ZMod p))
    (ρ : ℝ)
    (hs : ∀ x : Γ, ‖f x‖ ≤ ρ → ∀ i ∈ b.supp x,
      ∃ k, ∑ j, w i j * (b.z x i k j : ZMod p) ≠ 0) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (L : Ω → Submodule ℤ V),
      (∀ ω, ∃ (_ : DiscreteTopology (L ω)), IsZLattice ℝ (L ω)) ∧
      (∀ ω, ZLattice.covolume (L ω) = ZLattice.covolume Γ) ∧
      (∀ ω (g : G), ∀ v ∈ L ω, act g v ∈ L ω) ∧
      (∀ ω, ∀ v ∈ L ω, f.symm v ∈ Γ) ∧
      (∀ ω S, ZLattice.covolume ((L ω).comap ((b.part S).subtype.restrictScalars ℤ)) = b.vol S) ∧
      (∀ x ∈ Γ, ‖f x‖ ≤ ρ → (Nat.card {ω : Ω // f x ∈ L ω} : ℝ) =
        Fintype.card Ω * ((∏ i ∈ b.supp x, normalFactor (b.r i) p) * (p : ℝ)⁻¹ ^ (b.supp x).card)) := by
  classical
  let Ω := ∀ i, {u : Fin (b.r i) → ZMod p // u ≠ 0}
  have hΩ : Nonempty Ω := by
    refine ⟨fun i => ⟨fun _ => 1, fun h => ?_⟩⟩
    exact one_ne_zero (congrFun h ⟨0, by have := b.mult i; omega⟩)
  let red (x : Γ) (i : ι) (k : Fin (b.r i)) := ∑ j, w i j * (b.z x i k j : ZMod p)
  let φ (ω : Ω) : Γ →+ (ι → ZMod p) :=
    { toFun := fun x i => ∑ k, (ω i).1 k * red x i k
      map_zero' := by funext i; simp [red]
      map_add' := by
        intro x y
        funext i
        simp [red, mul_add, Finset.sum_add_distrib] }
  have hindex : (b.index : ZMod p) ≠ 0 :=
    fun h => hp.not_ge (Nat.le_of_dvd b.index_pos ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have hzero (x : Γ) (i : ι) (hi : b.e x i = 0) (k : Fin (b.r i)) : red x i k = 0 := by
    have hzi : b.z x i k = 0 := by
      funext j
      apply Int.cast_injective (α := ℝ)
      rw [← b.integral, hi]
      simp
    simp [red, hzi]
  have hpre (ω : Ω) : ∀ v, ∃ x, φ ω x = v ∧ ∀ i, v i = 0 → b.e x i = 0 := by
    intro v
    choose k hk using fun i => Function.ne_iff.mp (ω i).2
    choose j hj using fun i => Function.ne_iff.mp (hw i)
    let c (i : ι) := (ω i).1 (k i) * w i (j i) * (b.index : ZMod p)
    have hc (i : ι) : c i ≠ 0 := mul_ne_zero (mul_ne_zero (hk i) (hj i)) hindex
    let y (i : ι) (l : Fin (b.r i)) (m : Fin (b.a i)) : ℤ :=
      if l = k i ∧ m = j i then (v i / c i).val else 0
    obtain ⟨x, hx⟩ := b.contains y
    refine ⟨x, ?_, ?_⟩
    · funext i
      change ∑ l, (ω i).1 l * red x i l = v i
      simp only [red, hx, Pi.smul_apply, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
      rw [Finset.sum_eq_single (k i)]
      · rw [Finset.sum_eq_single (j i)]
        · simp only [y, and_self, ↓reduceIte, Int.cast_natCast, ZMod.natCast_zmod_val]
          rw [← mul_assoc, ← mul_assoc]
          change c i * (v i / c i) = v i
          exact mul_div_cancel₀ _ (hc i)
        · intro m _ hm
          simp [y, hm]
        · simp
      · intro l _ hl
        simp [y, hl]
      · simp
    · intro i hi
      funext l m
      rw [b.integral, hx]
      simp [y, hi]
  have hsurj (ω : Ω) : Function.Surjective (φ ω) := fun v =>
    (hpre ω v).imp fun _ hx => hx.1
  have hcomm (g : G) (x : V) : f (act g x) = act g (f x) := by
    apply b.e.injective
    funext i k
    rw [hf, b.equivariant, hf, Pi.smul_apply, Pi.smul_apply, b.equivariant, Matrix.mulVec_smul]
  have hstable (ω : Ω) (g : G) (x : Γ) (hx : φ ω x = 0) :
      φ ω ⟨act g x, b.invariant g x x.property⟩ = 0 := by
    let y : Γ := ⟨act g x, b.invariant g x x.property⟩
    funext i
    obtain ⟨c, hc⟩ := he i g
    have hz (k : Fin (b.r i)) : b.z y i k = b.A i g *ᵥ b.z x i k := by
      let R := Int.castRingHom ℝ
      have hz' (u : Γ) : R ∘ b.z u i k = b.e u i k := funext fun j => (b.integral u i k j).symm
      have h : R ∘ b.z y i k = R ∘ (b.A i g *ᵥ b.z x i k) := by
        rw [hz']
        funext j
        rw [Function.comp_apply, RingHom.map_mulVec, hz']
        exact congrFun (b.equivariant g x i k) j
      funext j
      exact Int.cast_injective (α := ℝ) (congrFun h j)
    have hred (k : Fin (b.r i)) : red y i k = c * red x i k := by
      unfold red
      rw [hz, hc]
    change ∑ k, (ω i).1 k * red y i k = 0
    have heq : ∑ k, (ω i).1 k * red x i k = 0 := congrFun hx i
    simp_rw [hred, mul_left_comm _ c, ← Finset.mul_sum, heq, mul_zero]
  let L (ω : Ω) := (selectKernel (φ ω)).map (f.toLinearMap.restrictScalars ℤ)
  have hlat (ω : Ω) := kernel_lattice (φ ω) (hsurj ω) f hd
  refine ⟨Ω, inferInstance, hΩ, L, fun ω => (hlat ω).1, fun ω => (hlat ω).2, ?_, ?_, ?_, ?_⟩
  · rintro ω g _ ⟨x, hx, rfl⟩
    let u : Γ := ⟨x, kernel_le (φ ω) hx⟩
    have hu : φ ω u = 0 := (mem_kernel (φ ω) u).mp hx
    refine ⟨act g x, ?_, hcomm g x⟩
    exact (mem_kernel (φ ω) ⟨act g u, b.invariant g u u.property⟩).mpr (hstable ω g u hu)
  · rintro ω _ ⟨x, hx, rfl⟩
    change f.symm (f x) ∈ Γ
    rw [f.symm_apply_apply]
    exact kernel_le (φ ω) hx
  · intro ω S
    refine b.kernel_sections (φ ω) (hpre ω) ?_ f hf S
    intro x i hi
    change ∑ k, (ω i).1 k * red x i k = 0
    simp [hzero x i hi]
  · intro x hx hshort
    let u : Γ := ⟨x, hx⟩
    have hfilt : Finset.univ.filter (fun ω : Ω => f x ∈ L ω) =
        Fintype.piFinset (fun i => Finset.univ.filter
          (fun y : {y : Fin (b.r i) → ZMod p // y ≠ 0} => ∑ k, y.1 k * red u i k = 0)) := by
      ext ω
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      simp only [Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨z, hz, heq⟩
        have hzx : z = x := f.injective heq
        subst z
        exact fun i => congrFun ((mem_kernel (φ ω) u).mp hz) i
      · intro h
        exact ⟨x, (mem_kernel (φ ω) u).mpr (funext h), rfl⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hfilt, Fintype.card_piFinset,
      Fintype.card_pi]
    push_cast
    have hfactor : (∏ i ∈ b.supp x, normalFactor (b.r i) p) * (p : ℝ)⁻¹ ^ (b.supp x).card =
        ∏ i, if i ∈ b.supp x then normalFactor (b.r i) p * (p : ℝ)⁻¹ else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_mul_distrib, Finset.prod_const]
    rw [hfactor, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ b.supp x
    · rw [ite_eq_left hi]
      obtain ⟨k, hk⟩ := hs u hshort i hi
      exact normal_count_exact (red u i) (fun h => hk (congrFun h k))
    · have hzero' : b.e u i = 0 := by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [hi, hzero u i hzero']

theorem hyperplane_family [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (p : ℕ) [Fact p.Prime] (hp : b.index < p)
    (f : V ≃ₗ[ℝ] V)
    (hf : ∀ x i, b.e (f x) i = b.lam p i • b.e x i)
    (hd : |LinearMap.det f.toLinearMap| = (p : ℝ)⁻¹ ^ Fintype.card ι)
    (w : ∀ i, Fin (b.a i) → ZMod p) (hw : ∀ i, w i ≠ 0)
    (he : ∀ i (g : G), ∃ c : ZMod p, ∀ x : Fin (b.a i) → ℤ,
      (∑ j, w i j * (((b.A i g *ᵥ x) j : ℤ) : ZMod p)) = c * ∑ j, w i j * (x j : ZMod p))
    (ρ : ℝ)
    (hs : ∀ x : Γ, ‖f x‖ ≤ ρ → ∀ i ∈ b.supp x,
      ∃ k, ∑ j, w i j * (b.z x i k j : ZMod p) ≠ 0) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (L : Ω → Submodule ℤ V),
      (∀ ω, ∃ (_ : DiscreteTopology (L ω)), IsZLattice ℝ (L ω)) ∧
      (∀ ω, ZLattice.covolume (L ω) = ZLattice.covolume Γ) ∧
      (∀ ω (g : G), ∀ v ∈ L ω, act g v ∈ L ω) ∧
      (∀ ω, ∀ v ∈ L ω, f.symm v ∈ Γ) ∧
      (∀ x ∈ Γ, ‖f x‖ ≤ ρ → (Nat.card {ω : Ω // f x ∈ L ω} : ℝ) ≤
        Fintype.card Ω * (p : ℝ)⁻¹ ^ (b.supp x).card) := by
  obtain ⟨Ω, hΩ, hn, L, hL, hC, hG, hin, _, hcard⟩ :=
    b.hyperplane_family_exact p hp f hf hd w hw he ρ hs
  refine ⟨Ω, hΩ, hn, L, hL, hC, hG, hin, ?_⟩
  intro x hx hshort
  rw [hcard x hx hshort]
  have hp' := (Fact.out : p.Prime).one_lt
  have h1 : (∏ i ∈ b.supp x, normalFactor (b.r i) p) ≤ 1 := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp'.le
    have h0 := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp1)
    refine le_trans (Finset.prod_le_prod₀ (g := fun _ => (1 : ℝ))
      (fun i _ => h0.trans (normalFactor_bounds (b.mult i) hp').1)
      (fun i _ => (normalFactor_bounds (b.mult i) hp').2)) ?_
    simp
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) h1) (Nat.cast_nonneg _)

end SpherePack.Blocks
