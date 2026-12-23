module

public import SpherePack.PrefixLattice
public import SpherePack.Ratios
public import SpherePack.EntX
public import SpherePack.AsyXPar
public import SpherePack.MainXAux

@[expose] public section

open Finset Real Filter

noncomputable section
namespace SpherePack.X.PX

theorem cb_eq_weights (Pm : PX) (b : ℕ) (hb : b ≤ Pm.c.n) :
    (Pm.Cb b hb : ℝ) = ∑ I ∈ (univ : Finset (Fin b)).powerset, Pm.prefixWeight b hb I := by
  have hm : ∀ x, ((Pm.multPre b hb x : ℕ) : ℝ) =
      (fun I : Finset (Fin (Pm.c.pre b hb).n) => (Pm.u (I.map (Fin.castLEEmb hb)) : ℝ))
        (EntAux.St.trivS x) := fun _ => rfl
  unfold PX.Cb
  rw [EntXAux.dS_eq (Pm.c.pre b hb)
  (fun I : Finset (Fin (Pm.c.pre b hb).n) => (Pm.u (I.map (Fin.castLEEmb hb)) : ℝ)) (Pm.multPre b hb) hm Finset.univ]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  have h1 : EntAux.St.θ (EntXAux.LnC (Pm.c.pre b hb)) Finset.univ I = 1 := by
    unfold EntAux.St.θ
    have e : EntAux.St.ind (Ln := EntXAux.LnC (Pm.c.pre b hb)) Finset.univ = fun _ => 1 := by
      funext x; simp [EntAux.St.ind]
    rw [e, EntAux.St.EI_const]
  rw [h1, mul_one]
  rfl

theorem prefix_bound {Pm : PX} (hRec : Pm.RecHyp) (hS : EntXAux.Sz Pm) (Cerr : ℝ)
    (hC0 : 0 ≤ Cerr) (hC64 : 64 * Cerr ≤ Pm.L ^ 4) (hCe : Pm.eps * Cerr ≤ 1 / 8)
    (hL3 : ∀ (j : Fin Pm.c.n) (I : Finset (Fin Pm.c.n)), j ∈ I →
      SPX.Hfib (Pm.c.p j) (Pm.c.k j) (Pm.u (I.erase j)) (Pm.u I) (Pm.fpar j I) Finset.univ true = 0 ∧
      ∀ 𝓛 e, SPX.rhs9 (Pm.c.p j) (Pm.c.k j) (Pm.u (I.erase j)) (Pm.u I) (Pm.fpar j I)
          (Pm.beta I.card) Cerr 𝓛 e ≤
        SPX.Hfib (Pm.c.p j) (Pm.c.k j) (Pm.u (I.erase j)) (Pm.u I) (Pm.fpar j I) 𝓛 e)
    (b : ℕ) (hb : b ≤ Pm.c.n) (hb1 : 1 ≤ b) : Pm.PrefixLattice b hb := by
  refine Pm.prefix_lattice_of_fibres hb hb1 (fun j I hj => (hL3 j I hj).1) ?_
  intro S
  let Hs := Pm.HsX b hb
  have hHs : ∀ j I 𝓛 e, j ∈ I →
      SPX.rhs9 (Pm.c.p (Fin.castLE hb j)) (Pm.c.k (Fin.castLE hb j))
          (Pm.u ((I.erase j).map (Fin.castLEEmb hb))) (Pm.u (I.map (Fin.castLEEmb hb)))
          (Pm.fpar (Fin.castLE hb j) (I.map (Fin.castLEEmb hb))) (Pm.beta I.card) Cerr 𝓛 e ≤
        Hs j I 𝓛 e := by
    intro j I 𝓛 e hj
    have hj' : Fin.castLE hb j ∈ I.map (Fin.castLEEmb hb) := Finset.mem_map_of_mem _ hj
    have h := (hL3 (Fin.castLE hb j) (I.map (Fin.castLEEmb hb)) hj').2 𝓛 e
    have hc : (I.map (Fin.castLEEmb hb)).card = I.card := Finset.card_map _
    rw [hc] at h
    have herase : (I.map (Fin.castLEEmb hb)).erase (Fin.castLE hb j) =
        (I.erase j).map (Fin.castLEEmb hb) := by
      convert (Finset.map_erase (Fin.castLEEmb hb) I j).symm using 1 <;> rfl
    rw [herase] at h
    exact h

  have hB := EntXAux.blkhyp hRec hS (Pm.c.pre b hb) (Fin.castLEEmb hb) (fun _ => rfl) (fun _ => rfl)
    Cerr hC0 hC64 hCe

  have hHs' : ∀ j I 𝓛 e, j ∈ I →
      EntXAux.Rfib (Pm.c.pre b hb) (fun I => (Pm.u (I.map (Fin.castLEEmb hb)) : ℝ))
        (fun l j => Pm.z l (Fin.castLEEmb hb j)) Pm.delta Pm.beta Pm.L Cerr j I 𝓛 e ≤ Hs j I 𝓛 e := by
    intro j I 𝓛 e hj
    refine le_trans (le_of_eq ?_) (hHs j I 𝓛 e hj)
    have hc : (Finset.map (Fin.castLEEmb hb) I).card = I.card := Finset.card_map _
    simp only [EntXAux.Rfib, SPX.rhs9, PX.fpar, EntXAux.Aj, hc]
    rfl
  have hblock := EntXAux.block hB Hs hHs' S

  have hm : ∀ x, ((Pm.multPre b hb x : ℕ) : ℝ) =
      (fun I : Finset (Fin (Pm.c.pre b hb).n) => (Pm.u (I.map (Fin.castLEEmb hb)) : ℝ))
        (EntAux.St.trivS x) := fun _ => rfl
  have hdS := EntXAux.dS_eq (Pm.c.pre b hb)
    (fun I : Finset (Fin (Pm.c.pre b hb).n) => (Pm.u (I.map (Fin.castLEEmb hb)) : ℝ)) (Pm.multPre b hb) hm S
  rw [hdS, Pm.cb_eq_weights]
  exact hblock

theorem block_parameters :
    ∃ eps : ℝ, 0 < eps ∧ eps ≤ 1 / 16 ∧
      ∀ᶠ d : ℕ in atTop, ∀ Pm : PX, Pm.Good d → Pm.eps = eps → Pm.CX = 1 →
        Pm.RecHyp ∧ EntXAux.Sz Pm ∧
        (∀ I, 0 < Pm.u I) ∧ (∀ I J, I ⊆ J → Pm.u I ≤ Pm.u J) ∧
        ∀ (b : ℕ) (hb : b ≤ Pm.c.n), 1 ≤ b → Pm.PrefixLattice b hb := by
  obtain ⟨p₀, k₀, Cerr, β₀, hCerr, hβ₀, hlem3⟩ := SPX.lemma3
  set eps : ℝ := min (1 / 16) (min (1 / (8 * Cerr + 1)) (8 * β₀)) with heps
  have heps0 : 0 < eps := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have heps16 : eps ≤ 1 / 16 := min_le_left _ _
  have hepsC : eps * Cerr ≤ 1 / 8 := by
    have h1 : eps ≤ 1 / (8 * Cerr + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : eps * (8 * Cerr + 1) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at h1
      exact h1
    nlinarith
  have hepsβ : eps ≤ 8 * β₀ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨dF, hfacts⟩ := PX.good_facts p₀ k₀ β₀ eps 1 hβ₀ heps0
  obtain ⟨dR, hrec⟩ := rechyp_eventually eps 1 heps0
  obtain ⟨dU, hu⟩ := AsyXAux.u_facts eps 1 heps0
  refine ⟨eps, heps0, heps16, ?_⟩
  filter_upwards [eventually_ge_atTop dF, eventually_ge_atTop dR, eventually_ge_atTop dU,
    MainXAux.tendsto_loglog_nat.eventually (EntXAux.ev_reg Cerr eps 1),
    MainXAux.tendsto_log_nat.eventually (eventually_gt_atTop 1)] with d hdF hdR hdU hReg hT
  intro Pm hPm hPeps hPCX
  have hepsle : eps ≤ Pm.eps := hPeps.ge
  have hCX : Pm.CX ≤ 1 := hPCX.le
  have hR := hrec d hdR Pm hPm hepsle hCX
  have hReg' : EntXAux.Reg Cerr eps 1 (Real.log Pm.T) := by rw [hPm.1]; exact hReg
  have hT' : 1 < Pm.T := by rw [hPm.1]; exact hT
  have B := EntXAux.basic_of_good Pm d hPm hCX hT' hReg'
  have hS := EntXAux.sz_of B hReg'
  have hC64 := EntXAux.s_L4 B hReg'
  obtain ⟨-, -, hU, -, hpj, hL0, hLp, hLp2, hk₀, hfib⟩ :=
    hfacts d hdF Pm hPm hepsle (by rw [hPeps]; exact hepsβ) hCX
  have hmon := (hu d hdU Pm hPm hepsle hCX (by linarith [hR.L_big]) hR.E0).2.1
  have hL3 : ∀ (j : Fin Pm.c.n) (I : Finset (Fin Pm.c.n)), j ∈ I →
      SPX.Hfib (Pm.c.p j) (Pm.c.k j) (Pm.u (I.erase j)) (Pm.u I) (Pm.fpar j I) Finset.univ true = 0 ∧
      ∀ 𝓛 e, SPX.rhs9 (Pm.c.p j) (Pm.c.k j) (Pm.u (I.erase j)) (Pm.u I) (Pm.fpar j I)
          (Pm.beta I.card) Cerr 𝓛 e ≤
        SPX.Hfib (Pm.c.p j) (Pm.c.k j) (Pm.u (I.erase j)) (Pm.u I) (Pm.fpar j I) 𝓛 e := by
    intro j I hj
    obtain ⟨c1, c2, c3⟩ := hfib j I hj
    exact hlem3 (Pm.c.p j) (Pm.c.k j) (hpj j).1 (hpj j).2.1 (hk₀ j) (hpj j).2.2 _ _ _ _ (hU _)
      (Finset.card_pos.mpr ⟨j, hj⟩) hL0 (hLp j) (hLp2 j) c1 c2 c3

  exact ⟨hR, hS, hU, hmon, prefix_bound hR hS Cerr hCerr hC64 (by rw [hPeps]; exact hepsC) hL3⟩

end SpherePack.X.PX
