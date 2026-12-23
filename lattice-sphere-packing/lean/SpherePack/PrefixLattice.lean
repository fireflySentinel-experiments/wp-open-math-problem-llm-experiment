module

public import SpherePack.LatX

@[expose] public section

open Module MeasureTheory Real Finset

noncomputable section
namespace SpherePack.X.PX

open LatXAux LatXAux.L LatXAux.Sec LatXAux.Count LatXAux.Y

variable (P : PX)

def restricted (b : ℕ) (hb : b ≤ P.c.n) : PX :=
  ⟨P.c.pre b hb, P.T, P.L, P.eps * b / P.c.n, P.CX, fun i => if i = b then 1 else 0, 0, 0⟩

variable {b : ℕ} (hb : b ≤ P.c.n) (hb1 : 1 ≤ b)

include hb1 in
theorem restricted_layer : (P.restricted b hb).layer = P.layer := by
  have hβ : (P.restricted b hb).betaB = P.betaB := by
    funext l δ
    change P.eps * b / P.c.n * ((l : ℝ) - 1) * δ / b = P.eps * ((l : ℝ) - 1) * δ / P.c.n
    have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hn' : (0 : ℝ) < P.c.n := by exact_mod_cast (show 0 < P.c.n by omega)
    field_simp
  funext l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    match l with
    | 0 => rfl
    | 1 => rfl
    | l + 2 =>
      have h := ih (l + 1) (by omega)
      simp only [layer, aB] at h ⊢
      rw [h, hβ]
      rfl

include hb1 in
theorem restricted_u (I : Finset (Fin b)) :
    (P.restricted b hb).u I = P.u (I.map (Fin.castLEEmb hb)) := by
  unfold u F
  rw [P.restricted_layer hb hb1, card_map, prod_map]
  rfl

include hb1 in
theorem restricted_fpar (j : Fin b) (I : Finset (Fin b)) :
    (P.restricted b hb).fpar j I = P.fpar (Fin.castLE hb j) (I.map (Fin.castLEEmb hb)) := by
  unfold fpar s z F delta
  rw [P.restricted_layer hb hb1, card_map]
  rfl

include hb1 in
theorem restricted_mult :
    (P.restricted b hb).mult = P.multPre b hb := by
  funext i
  unfold mult
  erw [sum_eq_single_of_mem b (mem_Icc.mpr ⟨hb1, le_rfl⟩)]
  · have ht : (P.restricted b hb).c.TrivFrom b i := fun j hj => absurd j.isLt (not_lt.mpr hj)
    have hI : (univ.filter (fun j : Fin (P.restricted b hb).c.n => j.val < b ∧ i j = none)) =
        (P.restricted b hb).c.trivSet i := by
      ext j
      simp [Config.trivSet, show j.val < b from j.isLt]
    erw [ite_eq_left ht, hI, P.restricted_u hb hb1]
    simp [restricted, multPre, Config.trivFull]
    exact ite_self _
  · intro i' _ hne
    simp [restricted, hne]
    exact ite_self _

theorem unit_section (S : Finset P.c.Comp) :
    P.c.secCovol P.mult (P.Gamma0 0) S =
      Real.exp ((∑ a ∈ (Icc 1 P.c.n).attach, (P.R a : ℝ) *
        (P.c.pre a (mem_Icc.mp a.2).2).fiberSum
          (P.HsX a (mem_Icc.mp a.2).2)
          (P.c.secPre a (mem_Icc.mp a.2).2 S)) / 2) := by
  have hv := LatXAux.Count.vball_pos 1
  have h := secCovol_GammaT 1 (by simpa using hv : (0 : ℝ) < (1 : ℕ) * vball 1) S
  rw [sum_all] at h
  obtain ⟨hd1, hl1⟩ := GammaT_comap_lat (Pm := P) 1 S
  obtain ⟨_, _⟩ := GammaT_comap_lat (Pm := P) 0 S
  let M (d : ℕ) := (P.Gamma0 d).comap ((ψS S).restrictScalars ℤ)
  have he : ∀ x, x ∈ M 0 ↔ (vball 1) • x ∈ M 1 := by
    intro x
    change ψS S x ∈ P.Gamma0 0 ↔ ψS S ((vball 1) • x) ∈ P.Gamma0 1
    rw [map_smul, Gamma0, Gamma0, GammaT_eq, GammaT_eq]
    have hx : (scaleV (τ P 1) (fun i κ => (τ_pos' 1 i κ).ne')).symm (vball 1 • ψS S x) =
        (scaleV (τ P 0) (fun i κ => (τ_pos' 0 i κ).ne')).symm (ψS S x) := by
      apply Subtype.ext
      ext z
      rw [scaleV_symm_apply, scaleE_apply, scaleV_symm_apply, scaleE_apply]
      simp [τ, mul_comm, mul_left_comm, mul_assoc, hv.ne']
    exact Iff.symm (iff_of_eq (congrArg (fun y => y ∈ Λtot P) hx))
  let : DiscreteTopology (M 1) := hd1
  let : IsZLattice ℝ (M 1) := hl1
  have hM := LatGen.covol_smul_comap (M 1) (vball 1) hv.ne' (M 0) he
  rw [abs_of_pos hv] at hM
  unfold M Gamma0 at hM
  rw [Gamma0, secCovol_eq, hM, div_mul_eq_mul_div]
  rw [secCovol_eq] at h
  rw [h, Nat.cast_one, one_mul, div_one, Real.rpow_natCast, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hv.ne')]
  rfl

theorem single_section (hn : 1 ≤ P.c.n) (hR : ∀ i, P.R i = if i = P.c.n then 1 else 0)
    (S : Finset P.c.Comp) :
    P.c.secCovol P.mult (P.Gamma0 0) S =
      Real.exp ((P.c.fiberSum (GH P) S) / 2) := by
  let a : ↥(Icc 1 P.c.n) := ⟨P.c.n, mem_Icc.mpr ⟨hn, le_rfl⟩⟩
  rw [P.unit_section, sum_eq_single_of_mem a (mem_attach _ _)]
  · rw [hR, ite_eq_left (show a.val = P.c.n from rfl), Nat.cast_one, one_mul]
    have hsec : P.c.secPre P.c.n le_rfl S = S := by
      ext i
      have h : P.c.ext P.c.n le_rfl i = i := by
        funext j
        exact ext_castLE P.c P.c.n le_rfl i j
      simp [Config.secPre, h]
      rfl
    have hmap : ∀ I : Finset (Fin P.c.n), I.map (Fin.castLEEmb (le_refl P.c.n)) = I := by
      intro I
      have he : Fin.castLEEmb (le_refl P.c.n) = Function.Embedding.refl _ := by ext; rfl
      rw [he, map_refl]
    have hf : P.HsX P.c.n le_rfl = GH P := by
      funext j I A e
      change HsXA P P.c.n le_rfl j I A e = GH P j I A e
      rw [HsXA_eq]
      erw [hmap]
      rfl
    change Real.exp (((P.c.pre P.c.n le_rfl).fiberSum (P.HsX P.c.n le_rfl)
      (P.c.secPre P.c.n le_rfl S)) / 2) = _
    rw [hf, hsec]
    rfl
  · intro i _ hne
    have hi : i.val ≠ P.c.n := fun e => hne (Subtype.ext e)
    rw [hR, ite_eq_right hi, Nat.cast_zero, zero_mul]

include hb1 in
theorem restricted_section (S : Finset (P.c.pre b hb).Comp) :
    (P.c.pre b hb).secCovol (P.restricted b hb).mult ((P.restricted b hb).Gamma0 0) S =
      Real.exp (((P.c.pre b hb).fiberSum (P.HsX b hb) S) / 2) := by
  have hf : GH (P.restricted b hb) = P.HsX b hb := by
    funext j I A e
    change SPX.Hfib _ _ ((P.restricted b hb).u (I.erase j)) ((P.restricted b hb).u I)
      ((P.restricted b hb).fpar j I) A e = _
    erw [P.restricted_u hb hb1, P.restricted_u hb hb1, P.restricted_fpar hb hb1]
    rfl
  have h := (P.restricted b hb).single_section hb1 (fun i => rfl) S
  rw [hf] at h
  exact h

def PrefixModel (b : ℕ) (hb : b ≤ P.c.n) (m : (P.c.pre b hb).Comp → ℕ) : Prop :=
  let c := P.c.pre b hb
  ∃ (Λ : Submodule ℤ (c.V m)) (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ),
    (∀ g x, x ∈ Λ → c.actV m g x ∈ Λ) ∧
    ZLattice.covolume Λ = 1 ∧
    finrank ℝ (c.V m) = P.Cb b hb ∧
    ∀ S : Finset c.Comp,
      (c.dS m S : ℝ) * Real.log (P.Cb b hb / (c.dS m S : ℝ)) +
        P.L / (64 * P.Q) * min (c.dS m S : ℝ) (P.Cb b hb - (c.dS m S : ℝ)) ≤
      2 * Real.log (c.secCovol m Λ S)

def PrefixLattice (b : ℕ) (hb : b ≤ P.c.n) : Prop :=
  P.PrefixModel b hb (P.multPre b hb)

include hb1 in
theorem prefix_lattice_of_fibres
    (hz : ∀ (j : Fin P.c.n) (I : Finset (Fin P.c.n)), j ∈ I →
      SPX.Hfib (P.c.p j) (P.c.k j) (P.u (I.erase j)) (P.u I) (P.fpar j I) univ true = 0)
    (hsec : ∀ S : Finset (P.c.pre b hb).Comp,
      ((P.c.pre b hb).dS (P.multPre b hb) S : ℝ) *
          Real.log (P.Cb b hb / (P.c.pre b hb).dS (P.multPre b hb) S) +
        1 / 64 * P.L / P.Q * min ((P.c.pre b hb).dS (P.multPre b hb) S : ℝ)
          (P.Cb b hb - (P.c.pre b hb).dS (P.multPre b hb) S) ≤
      (P.c.pre b hb).fiberSum (P.HsX b hb) S) : P.PrefixLattice b hb := by
  let T := P.restricted b hb
  have hzero : (P.c.pre b hb).fiberSum (P.HsX b hb) univ = 0 := by
    unfold Config.fiberSum
    apply sum_eq_zero
    intro j _
    apply sum_eq_zero
    intro i hi
    have hji : j ∈ (P.c.pre b hb).trivSet i := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
    have hj' : Fin.castLE hb j ∈ ((P.c.pre b hb).trivSet i).map (Fin.castLEEmb hb) :=
      mem_map_of_mem _ hji
    simp only [mem_univ, filter_true, decide_true]
    change _ * HsXA P b hb j _ univ true = 0
    rw [HsXA_eq]
    exact mul_eq_zero_of_right _ (hz _ _ hj')
  have hΛ : ∃ (_ : DiscreteTopology (T.Gamma0 0)), IsZLattice ℝ (T.Gamma0 0) :=
    GammaT_lat _ _
  obtain ⟨hdisc, hlat⟩ := hΛ
  have hc : ZLattice.covolume (T.Gamma0 0) = 1 := by
    obtain ⟨_, _⟩ := GammaT_comap_lat (Pm := T) 0 univ
    unfold Gamma0
    rw [covol_eq_secCovol_univ]
    have h := P.restricted_section hb hb1 univ
    rw [hzero, zero_div, Real.exp_zero] at h
    exact h
  unfold PrefixLattice
  erw [← P.restricted_mult hb hb1]
  unfold PrefixModel
  dsimp only
  refine ⟨T.Gamma0 0, hdisc, hlat, GammaT_actV (Pm := T) (τ T 0) (fun i κ => (τ_pos' 0 i κ).ne'), hc, ?_, ?_⟩
  · exact (Config.finrank_V (P.c.pre b hb) (P.restricted b hb).mult).trans
      (congrArg (fun m => (P.c.pre b hb).dS m univ) (P.restricted_mult hb hb1))
  · intro S
    have h := hsec S
    erw [← P.restricted_mult hb hb1] at h
    erw [P.restricted_section hb hb1 S, Real.log_exp]
    rw [show P.L / (64 * P.Q) = 1 / 64 * P.L / P.Q by ring]
    convert h using 1
    ring

end SpherePack.X.PX
