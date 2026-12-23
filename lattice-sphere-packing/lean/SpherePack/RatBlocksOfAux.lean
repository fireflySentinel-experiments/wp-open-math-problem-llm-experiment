module

public import SpherePack.RatDecomp
public import SpherePack.RatExtend
public import SpherePack.SymBridge

@[expose] public section

open Module Matrix
noncomputable section
namespace SpherePack

def ratEndHom (a : ℕ) : Module.End ℚ (Fin a → ℚ) →* Module.End ℝ (Fin a → ℝ) where
  toFun f := Matrix.toLin' ((algebraMap ℚ ℝ).mapMatrix (LinearMap.toMatrix' f))
  map_one' := by simp; rfl
  map_mul' f g := by
    simp [LinearMap.toMatrix'_mul, Matrix.toLin'_mul]
    rfl

theorem ratEndHom_apply (a : ℕ) (f : Module.End ℚ (Fin a → ℚ)) (v : Fin a → ℚ) :
    ratEndHom a f (fun t => ((v t : ℚ) : ℝ)) = fun t => ((f v t : ℚ) : ℝ) := by
  funext t
  simp [ratEndHom, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hv : v = ∑ x, v x • (Pi.single x (1 : ℚ) : Fin a → ℚ) := by
    ext s
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem exists_nat_smul_mem_of_mem_ratSpan {d : ℕ} (Λ : Submodule ℤ (RE d)) {w : RE d}
    (hw : w ∈ ratSpan Λ) : ∃ n : ℕ, 0 < n ∧ n • w ∈ Λ := by
  unfold ratSpan at hw
  induction hw using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_pos, by simpa using hx⟩
  | zero => exact ⟨1, one_pos, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn, hxn⟩ := hx
    obtain ⟨m, hm, hym⟩ := hy
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    have hx2 : (n * m) • x ∈ Λ := by
      rw [mul_comm, mul_smul]
      exact Λ.nsmul_mem hxn m
    have hy2 : (n * m) • y ∈ Λ := by
      rw [mul_smul]
      exact Λ.nsmul_mem hym n
    rw [smul_add]
    exact Λ.add_mem hx2 hy2
  | smul q x _ hx =>
    obtain ⟨n, hn, hxn⟩ := hx
    refine ⟨n * q.den, Nat.mul_pos hn q.den_pos, ?_⟩
    have h : ((n * q.den : ℕ) • (q • x) : RE d) = q.num • (n • x) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ n x,
        ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul]
      congr 1
      push_cast
      rw [← Rat.mul_den_eq_num]
      ring
    rw [h]
    exact Λ.smul_mem _ hxn

variable {d : ℕ} {G : Type} [CommGroup G]
  {A : G →* Matrix.orthogonalGroup (Fin d) ℝ} {Λ : Submodule ℤ (RE d)}

def RatDecomp.ext [DiscreteTopology Λ] [IsZLattice ℝ Λ] {hP : PreservesLattice A Λ}
    (D : RatDecomp A Λ hP) : RE d ≃ₗ[ℝ] ((i : D.ι) → Fin (D.r i) → Fin (D.a i) → ℝ) :=
  Classical.choose (exists_realExtension_nested Λ D.r D.a D.E)

theorem RatDecomp.ext_apply [DiscreteTopology Λ] [IsZLattice ℝ Λ] {hP : PreservesLattice A Λ}
    (D : RatDecomp A Λ hP) (w : ratSpan Λ) (i : D.ι) (k : Fin (D.r i)) (t : Fin (D.a i)) :
    D.ext w i k t = ((D.E w i k t : ℚ) : ℝ) :=
  Classical.choose_spec (exists_realExtension_nested Λ D.r D.a D.E) w i k t

theorem RatDecomp.ext_apply_fun [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {hP : PreservesLattice A Λ} (D : RatDecomp A Λ hP) (w : ratSpan Λ) (i : D.ι)
    (k : Fin (D.r i)) :
    D.ext w i k = fun t => ((D.E w i k t : ℚ) : ℝ) :=
  funext (D.ext_apply w i k)

theorem RatDecomp.ext_orthAct [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {hP : PreservesLattice A Λ} (D : RatDecomp A Λ hP) (g : G) (x : RE d) (i : D.ι)
    (k : Fin (D.r i)) :
    D.ext (orthAct A g x) i k = ratEndHom (D.a i) (D.ρ i g) (D.ext x i k) := by
  let P : ((j : D.ι) → Fin (D.r j) → Fin (D.a j) → ℝ) →ₗ[ℝ] (Fin (D.a i) → ℝ) :=
    LinearMap.proj k ∘ₗ LinearMap.proj i
  let f1 : RE d →ₗ[ℝ] (Fin (D.a i) → ℝ) := P ∘ₗ D.ext.toLinearMap ∘ₗ orthAct A g
  let f2 : RE d →ₗ[ℝ] (Fin (D.a i) → ℝ) :=
    (ratEndHom (D.a i) (D.ρ i g)) ∘ₗ P ∘ₗ D.ext.toLinearMap
  have h : f1 = f2 := by
    refine LinearMap.ext_on (span_ratSpan_real Λ) fun w hw => ?_
    let w' : ratSpan Λ := ⟨w, hw⟩
    show D.ext (orthAct A g w) i k = ratEndHom (D.a i) (D.ρ i g) (D.ext w i k)
    have e1 : orthAct A g w = ((ratAct A Λ hP g w' : ratSpan Λ) : RE d) := rfl
    rw [e1, D.ext_apply_fun (ratAct A Λ hP g w') i k, D.ext_apply_fun w' i k, ratEndHom_apply]
    funext t
    rw [D.equivariant]
  exact LinearMap.congr_fun h x

theorem RatDecomp.ext_symm_cast [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {hP : PreservesLattice A Λ} (D : RatDecomp A Λ hP)
    (y : (i : D.ι) → Fin (D.r i) → Fin (D.a i) → ℚ) :
    D.ext.symm (fun i k t => ((y i k t : ℚ) : ℝ)) = ((D.E.symm y : ratSpan Λ) : RE d) := by
  rw [LinearEquiv.symm_apply_eq]
  funext i k t
  rw [D.ext_apply]
  simp

theorem single_cast {ι : Type} [DecidableEq ι] {r a : ι → ℕ} (i : ι) (l : Fin (r i))
    (v : Fin (a i) → ℚ) :
    (Pi.single i (Pi.single l (fun t => ((v t : ℚ) : ℝ))) :
        (j : ι) → Fin (r j) → Fin (a j) → ℝ) =
      fun j k t => ((Pi.single i (Pi.single l v) : (j : ι) → Fin (r j) → Fin (a j) → ℚ) j k t : ℝ) := by
  funext j
  by_cases hj : j = i
  · subst hj
    funext k
    by_cases hk : k = l
    · subst hk
      simp
    · funext t
      simp [Pi.single_eq_of_ne hk]
  · funext k t
    simp [Pi.single_eq_of_ne hj]

theorem RatDecomp.rational_ext [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {hP : PreservesLattice A Λ} (D : RatDecomp A Λ hP) (x : RE d) (hx : x ∈ Λ) (i : D.ι)
    (k l : Fin (D.r i)) :
    ∃ n : ℕ, 0 < n ∧ n • D.ext.symm (Pi.single i (Pi.single l (D.ext x i k))) ∈ Λ := by
  have hx' : x ∈ ratSpan Λ := Submodule.subset_span hx
  let w' : ratSpan Λ := ⟨x, hx'⟩
  have h1 : D.ext x i k = fun t => ((D.E w' i k t : ℚ) : ℝ) := D.ext_apply_fun w' i k
  rw [h1, single_cast, D.ext_symm_cast]
  exact exists_nat_smul_mem_of_mem_ratSpan Λ (D.E.symm _).2

theorem RatDecomp.irreducible_ext [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {hP : PreservesLattice A Λ} (D : RatDecomp A Λ hP) (i : D.ι) (y : Fin (D.a i) → ℝ)
    (hy : y ≠ 0) (hk : ∃ k : Fin (D.r i), D.ext.symm (Pi.single i (Pi.single k y)) ∈ Λ) :
    Submodule.span ℝ (Set.range fun g => ratEndHom (D.a i) (D.ρ i g) y) = ⊤ := by
  obtain ⟨k, hk⟩ := hk
  let w' : ratSpan Λ := ⟨_, Submodule.subset_span hk⟩
  have h1 : D.ext (w' : RE d) = Pi.single i (Pi.single k y) := D.ext.apply_symm_apply _
  have h2 : y = fun t => ((D.E w' i k t : ℚ) : ℝ) := by
    funext t
    have := congrFun (congrFun (congrFun h1 i) k) t
    rw [D.ext_apply] at this
    simpa using this.symm
  set y' : Fin (D.a i) → ℚ := D.E w' i k with hy'
  have hy0 : y' ≠ 0 := by
    intro h0
    apply hy
    rw [h2, h0]
    funext t
    simp
  have hT := D.irreducible i y' hy0
  set N := Submodule.span ℝ (Set.range fun g => ratEndHom (D.a i) (D.ρ i g) y) with hN
  have hcast : ∀ u ∈ Submodule.span ℚ (Set.range fun g : G => D.ρ i g y'),
      (fun t => ((u t : ℚ) : ℝ)) ∈ N := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨g, rfl⟩ := hu
      have : (fun t => ((D.ρ i g y' t : ℚ) : ℝ)) = ratEndHom (D.a i) (D.ρ i g) y := by
        rw [h2, ratEndHom_apply]
      rw [this]
      exact Submodule.subset_span ⟨g, rfl⟩
    | zero =>
      convert N.zero_mem using 1
      funext t
      simp
    | add u v _ _ hu hv =>
      have : (fun t => (((u + v) t : ℚ) : ℝ)) =
          (fun t => ((u t : ℚ) : ℝ)) + (fun t => ((v t : ℚ) : ℝ)) := by
        funext t
        simp
      rw [this]
      exact N.add_mem hu hv
    | smul q u _ hu =>
      have : (fun t => (((q • u) t : ℚ) : ℝ)) = (q : ℝ) • (fun t => ((u t : ℚ) : ℝ)) := by
        funext t
        simp
      rw [this]
      exact N.smul_mem _ hu
  refine eq_top_iff.2 fun v _ => ?_
  have hv : v = ∑ t, v t • (Pi.single t (1 : ℝ) : Fin (D.a i) → ℝ) := by
    ext s
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  refine N.sum_mem fun t _ => N.smul_mem _ ?_
  have ht : (Pi.single t (1 : ℚ) : Fin (D.a i) → ℚ) ∈
      Submodule.span ℚ (Set.range fun g : G => D.ρ i g y') := by
    rw [hT]
    trivial
  have := hcast _ ht
  convert this using 1
  funext s
  by_cases hs : s = t
  · subst hs
    simp
  · simp [Pi.single_eq_of_ne hs]

theorem RatDecomp.ext_comp [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {hP : PreservesLattice A Λ} (D : RatDecomp A Λ hP) (i : D.ι) {w : RE d}
    (hw : w ∈ D.comp i) (j : D.ι) (hj : j ≠ i) : D.ext w j = 0 := by
  let w' : ratSpan Λ := ⟨w, D.comp_le i hw⟩
  have h0 : D.E w' j = 0 := (D.block i w').1 hw j hj
  funext k t
  have h3 := D.ext_apply w' j k t
  have h4 : D.E w' j k t = 0 := by simp [h0]
  rw [h4] at h3
  simpa using h3

theorem RatDecomp.mem_sumSpan_iff [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {hP : PreservesLattice A Λ} (D : RatDecomp A Λ hP) (S : Finset D.ι) (x : RE d) :
    (∀ i ∉ S, D.ext x i = 0) ↔ x ∈ sumSpan (D.comp '' (S : Set D.ι)) := by
  constructor
  · intro hx
    set W := sumSpan (D.comp '' (S : Set D.ι)) with hW
    have hbasis : ∀ i ∈ S, ∀ (k : Fin (D.r i)) (t : Fin (D.a i)),
        D.ext.symm (Pi.single i (Pi.single k (Pi.single t (1 : ℝ)))) ∈ W := by
      intro i hi k t
      have e1 : (Pi.single i (Pi.single k (Pi.single t (1 : ℝ))) :
          (j : D.ι) → Fin (D.r j) → Fin (D.a j) → ℝ) =
          fun j' k' t' => ((((Pi.single i (Pi.single k (Pi.single t (1 : ℚ)))) :
            (j : D.ι) → Fin (D.r j) → Fin (D.a j) → ℚ) j' k' t' : ℚ) : ℝ) := by
        have hc : (fun s => (((Pi.single t (1 : ℚ) : Fin (D.a i) → ℚ) s : ℚ) : ℝ)) =
            Pi.single t (1 : ℝ) := by
          funext s
          by_cases hs : s = t
          · subst hs
            simp
          · simp [Pi.single_eq_of_ne hs]
        have := single_cast (r := D.r) (a := D.a) i k (Pi.single t (1 : ℚ))
        rw [hc] at this
        exact this
      rw [e1, D.ext_symm_cast]
      refine Submodule.subset_span ?_
      refine Set.mem_iUnion₂.2 ⟨D.comp i, ⟨i, hi, rfl⟩, ?_⟩
      refine (D.block i _).2 fun j hj => ?_
      simp [Pi.single_eq_of_ne hj]
    have hsingle : ∀ i ∈ S, ∀ v : Fin (D.r i) → Fin (D.a i) → ℝ,
        D.ext.symm (Pi.single i v) ∈ W := by
      intro i hi v
      let Lk : Fin (D.r i) → (Fin (D.a i) → ℝ) →ₗ[ℝ] RE d := fun k =>
        D.ext.symm.toLinearMap ∘ₗ
          LinearMap.single ℝ (fun j => Fin (D.r j) → Fin (D.a j) → ℝ) i ∘ₗ
          LinearMap.single ℝ (fun _ : Fin (D.r i) => Fin (D.a i) → ℝ) k
      have hk : ∀ k u, D.ext.symm (Pi.single i (Pi.single k u)) ∈ W := by
        intro k u
        have h1 : u = ∑ t, u t • (Pi.single t (1 : ℝ) : Fin (D.a i) → ℝ) := by
          ext s
          simp [Finset.sum_apply, Pi.single_apply]
        have h2 : Lk k u = ∑ t, u t • Lk k (Pi.single t 1) := by
          conv_lhs => rw [h1]
          rw [map_sum]
          simp only [map_smul]
        have h3 : Lk k u ∈ W := by
          rw [h2]
          exact W.sum_mem fun t _ => W.smul_mem _ (hbasis i hi k t)
        exact h3
      let L2 : (Fin (D.r i) → Fin (D.a i) → ℝ) →ₗ[ℝ] RE d :=
        D.ext.symm.toLinearMap ∘ₗ
          LinearMap.single ℝ (fun j => Fin (D.r j) → Fin (D.a j) → ℝ) i
      have hv : v = ∑ k, Pi.single k (v k) := (Finset.univ_sum_single v).symm
      have h4 : L2 v = ∑ k, L2 (Pi.single k (v k)) := by
        conv_lhs => rw [hv]
        exact map_sum L2 _ _
      have h5 : L2 v ∈ W := by
        rw [h4]
        exact W.sum_mem fun k _ => hk k (v k)
      exact h5
    have hy : D.ext x = ∑ i ∈ S, Pi.single i (D.ext x i) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_pi_single]
      split_ifs with hj
      · rfl
      · exact hx j hj
    have : x = ∑ i ∈ S, D.ext.symm (Pi.single i (D.ext x i)) := by
      rw [← map_sum, ← hy]
      simp
    rw [this]
    exact W.sum_mem fun i hi => hsingle i hi _
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨_, ⟨i, hi, rfl⟩, hxi⟩ := Set.mem_iUnion₂.1 hx
      intro j hj
      exact D.ext_comp i hxi j (fun h => hj (h ▸ hi))
    | zero => intro i _; simp
    | add x y _ _ hx hy =>
      intro i hi
      simp [hx i hi, hy i hi]
    | smul c x _ hx =>
      intro i hi
      simp [hx i hi]

end SpherePack
