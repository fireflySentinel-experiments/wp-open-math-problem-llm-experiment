module

public import SpherePack.EntX
public import SpherePack.AsyX
public import SpherePack.PrimesX6
public import SpherePack.MainXAux
public import SpherePack.ConfigRatBlocks
public import SpherePack.LatX

@[expose] public section

open Module Real Filter Topology
noncomputable section
namespace SpherePack
namespace X

lemma odd_M (c : Config) : Odd c.M := by
  unfold Config.M
  refine Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one (fun j _ => ?_)
  exact ((c.prime j).odd_of_ne_two (c.odd j)).pow

theorem concrete_main : ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∃ Pm : PX,
    finrank ℝ (Pm.c.V Pm.mult) = d ∧ (∀ i, 2 ≤ Pm.mult i) ∧
    (∃ _ : DiscreteTopology (Pm.Gamma0 d), IsZLattice ℝ (Pm.Gamma0 d)) ∧
    ZLattice.covolume (Pm.Gamma0 d) = d * vball d ∧ Pm.c.IsRatLattice Pm.mult (Pm.Gamma0 d) ∧
    (∀ S : Finset Pm.c.Comp, S.Nonempty → S ≠ Finset.univ →
      (Pm.c.dS Pm.mult S : ℝ) * Real.log ((d : ℝ) / (Pm.c.dS Pm.mult S : ℝ)) +
        (Real.log d) ^ 2 * min (S.card : ℝ) ((Sᶜ.card : ℕ) : ℝ) ≤
        2 * Real.log (Pm.c.secCovol Pm.mult (Pm.Gamma0 d) S) -
          2 * ((Pm.c.dS Pm.mult S : ℝ) / d) * Real.log ((d : ℝ) * vball d)) ∧
    Odd Pm.c.M ∧ Pm.c.M < d ∧
    Real.log ((d : ℝ) / Pm.c.M) ≤ 27.5 * Real.exp (Hd d / 3) * Hd d ∧
    Real.log ((d : ℝ) / Pm.mult Pm.c.allTriv) ≤ Cstar * Rd d := by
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
  obtain ⟨CX₀, hgood0⟩ := PX.good_exists
  obtain ⟨c₀, d5, hc₀, hlem5⟩ := PX.lemma5 Cerr eps CX₀ hCerr heps0
  obtain ⟨dA, hasy⟩ := PX.proper_crit_sum c₀ eps CX₀ hc₀ heps0
  obtain ⟨dG, hgood⟩ := hgood0 eps heps0 heps16
  obtain ⟨dF, hfacts⟩ := PX.good_facts p₀ k₀ β₀ eps CX₀ hβ₀ heps0
  obtain ⟨C₂, dC, hfinal⟩ := PX.final_count eps CX₀ heps0
  have hCX₀ : 1 ≤ CX₀ := by
    obtain ⟨Pm, -, hPC, hPm⟩ := hgood dG le_rfl
    have := hPm.2.1
    rwa [hPC] at this
  obtain ⟨H₀, hH₀⟩ := Filter.eventually_atTop.1 (PrimesX6Aux.ev_HBig eps CX₀ hCX₀)
  obtain ⟨dE, hE⟩ := Filter.eventually_atTop.1
    ((MainXAux.tendsto_loglog_nat.eventually (MainXAux.eventually_Xi_le_two C₂)).and
      ((MainXAux.tendsto_loglog_nat.eventually (eventually_ge_atTop H₀)).and
        (MainXAux.tendsto_log_nat.eventually (eventually_ge_atTop (1 : ℝ)))))
  refine ⟨max (max (max d5 dA) (max dG dF)) (max dC (max dE 1)), fun d hd => ?_⟩
  obtain ⟨⟨⟨hd5, hdA⟩, hdG, hdF⟩, hdC, hdE, hd1⟩ := by simpa only [max_le_iff] using hd
  obtain ⟨hXi, hHd, hT1⟩ := hE d hdE
  obtain ⟨Pm, hPeps, hPCX, hPm⟩ := hgood d hdG
  have hepsle : eps ≤ Pm.eps := hPeps.ge
  have hCX : Pm.CX ≤ CX₀ := hPCX.le
  refine ⟨Pm, ?_⟩
  obtain ⟨hfin, hmult2, hU, hMd, hpj, hL0, hLp, hLp2, hk₀, hfib⟩ :=
    hfacts d hdF Pm hPm hepsle (by rw [hPeps]; exact hepsβ) hCX
  have hT : Pm.T = Real.log d := hPm.1
  have hdpos : 0 < d := hd1
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hL3 : ∀ (j : Fin Pm.c.n) (I : Finset (Fin Pm.c.n)), j ∈ I →
      SPX.Hfib (Pm.c.p j) (Pm.c.k j) (Pm.u (I.erase j)) (Pm.u I) (Pm.fpar j I) Finset.univ true = 0 ∧
      ∀ 𝓛 e, SPX.rhs9 (Pm.c.p j) (Pm.c.k j) (Pm.u (I.erase j)) (Pm.u I) (Pm.fpar j I)
          (Pm.beta I.card) Cerr 𝓛 e ≤
        SPX.Hfib (Pm.c.p j) (Pm.c.k j) (Pm.u (I.erase j)) (Pm.u I) (Pm.fpar j I) 𝓛 e := by
    intro j I hj
    obtain ⟨c1, c2, c3⟩ := hfib j I hj
    exact hlem3 (Pm.c.p j) (Pm.c.k j) (hpj j).1 (hpj j).2.1 (hk₀ j) (hpj j).2.2 _ _ _ _ (hU _)
      (Finset.card_pos.mpr ⟨j, hj⟩) hL0 (hLp j) (hLp2 j) c1 c2 c3
  obtain ⟨⟨hdisc, hlat⟩, -, hrat, hcov, hsecf⟩ :=
    Pm.Gamma0_props d hfin hdpos hU (fun j I hj => (hL3 j I hj).1)
  have hH5 : ∀ (b : ℕ) (hb : b ≤ Pm.c.n), 1 ≤ b → ∀ S : Finset (Pm.c.pre b hb).Comp,
      ((Pm.c.pre b hb).dS (Pm.multPre b hb) S : ℝ) *
          Real.log (Pm.Cb b hb / (Pm.c.pre b hb).dS (Pm.multPre b hb) S) +
        c₀ * Pm.L / Pm.Q * min ((Pm.c.pre b hb).dS (Pm.multPre b hb) S : ℝ)
          (Pm.Cb b hb - (Pm.c.pre b hb).dS (Pm.multPre b hb) S) ≤
      (Pm.c.pre b hb).fiberSum (Pm.HsX b hb) S := by
    intro b hb hb1
    refine hlem5 d hd5 Pm hPm hepsle hCX (by rw [hPeps]; exact hepsC) b hb hb1 (Pm.HsX b hb) ?_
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
  have hasyd := hasy d hdA Pm hPm hepsle hCX hfin hU
    (fun b hb S => (Pm.c.pre b hb).fiberSum (Pm.HsX b hb) S) hH5
  have hKpos : 0 < (d : ℝ) * vball d := mul_pos hdR (LatXAux.Count.vball_pos d)
  have hcrit : ∀ S : Finset Pm.c.Comp, S.Nonempty → S ≠ Finset.univ →
      (Pm.c.dS Pm.mult S : ℝ) * Real.log ((d : ℝ) / (Pm.c.dS Pm.mult S : ℝ)) +
        (Real.log d) ^ 2 * min (S.card : ℝ) ((Sᶜ.card : ℕ) : ℝ) ≤
        2 * Real.log (Pm.c.secCovol Pm.mult (Pm.Gamma0 d) S) -
          2 * ((Pm.c.dS Pm.mult S : ℝ) / d) * Real.log ((d : ℝ) * vball d) := by
    intro S hne hnu
    have h1 := hasyd.1 S hne hnu
    rw [hT] at h1
    have e : 2 * Real.log (Pm.c.secCovol Pm.mult (Pm.Gamma0 d) S) -
        2 * ((Pm.c.dS Pm.mult S : ℝ) / d) * Real.log ((d : ℝ) * vball d) =
        ∑ b ∈ (Finset.Icc 1 Pm.c.n).attach, (Pm.R b : ℝ) *
          (Pm.c.pre b (Finset.mem_Icc.mp b.2).2).fiberSum (Pm.HsX b (Finset.mem_Icc.mp b.2).2)
            (Pm.c.secPre b (Finset.mem_Icc.mp b.2).2 S) := by
      rw [hsecf S hne, Real.log_mul (Real.rpow_pos_of_pos hKpos _).ne' (Real.exp_pos _).ne',
        Real.log_rpow hKpos, Real.log_exp]
      ring
    rw [e]
    exact h1
  have hg := PrimesX6Aux.PXc.goodFacts hPm
  have hHB : PrimesX6Aux.HBig Pm.H eps CX₀ := by
    refine hH₀ _ ?_
    have : Pm.H = Real.log (Real.log d) := by unfold PX.H; rw [hT]
    rw [this]
    exact hHd
  have hp := PrimesX6Aux.PXc.pfacts hg eps CX₀ hCX hHB
  obtain ⟨hHpos, hLpos, hL10, hK3, hKpos, hKE, hne, hnK⟩ := hp.basics hHB
  have hHeq : Pm.H = Hd d := by unfold PX.H Hd Td; rw [hT]
  have hMpos : (0 : ℝ) < Pm.c.M := by
    unfold Config.M
    exact_mod_cast Finset.prod_pos fun j _ => pow_pos (Pm.c.prime j).pos _
  have hDpos : 0 < Pm.D := mul_pos hKpos hLpos
  have hlogM : Real.log (Pm.c.M : ℝ) = ∑ j, (Pm.c.k j : ℝ) * Pm.Lj j :=
    PrimesX6Aux.PXc.log_M Pm
  have hlogMlt : Real.log (Pm.c.M : ℝ) < Real.log d := by
    rw [hlogM, ← hT]
    linarith [hg.hsum2]
  have hMlt : (Pm.c.M : ℝ) < d := (Real.log_lt_log_iff hMpos hdR).1 hlogMlt
  have hD : Pm.D ≤ 2.5 * Real.exp (Pm.H / 3) * Pm.H :=
    mul_le_mul hp.hK2 hp.hLle hLpos.le (by positivity)
  have hm2 : 2 ≤ Pm.mult Pm.c.allTriv := hmult2 _
  have hm2R : (0 : ℝ) < Pm.mult Pm.c.allTriv := by
    have : (2 : ℝ) ≤ Pm.mult Pm.c.allTriv := by exact_mod_cast hm2
    linarith
  have hT0 : 0 < Pm.T := by rw [hT]; linarith
  have hH0 : 0 ≤ Pm.H := by rw [hHeq]; unfold Hd Td; exact Real.log_nonneg hT1
  have hprod : (d : ℝ) ^ 3 * Real.exp (-(Cstar * Pm.T ^ ((2 : ℝ) / 3) * Pm.H ^ ((1 : ℝ) / 3) *
      MainXAux.Xi C₂ Pm.H)) ≤ (Pm.mult Pm.c.allTriv : ℝ) ^ 2 * Pm.c.M := by
    have h := hfinal d hdC Pm hPm hepsle hCX
    convert h using 3
    unfold MainXAux.Xi
    ring
  have hXi' : MainXAux.Xi C₂ Pm.H ≤ 2 := by rw [hHeq]; exact hXi
  have hab : 0 ≤ Cstar * Pm.T ^ ((2 : ℝ) / 3) * Pm.H ^ ((1 : ℝ) / 3) :=
    mul_nonneg (mul_nonneg MainXAux.Cstar_pos.le (Real.rpow_nonneg hT0.le _))
      (Real.rpow_nonneg hH0 _)
  have hE : Cstar * Pm.T ^ ((2 : ℝ) / 3) * Pm.H ^ ((1 : ℝ) / 3) * MainXAux.Xi C₂ Pm.H ≤
      2 * (Cstar * Pm.T ^ ((2 : ℝ) / 3) * Pm.H ^ ((1 : ℝ) / 3)) := by
    nlinarith
  have hlogprod : 3 * Real.log d - Cstar * Pm.T ^ ((2 : ℝ) / 3) * Pm.H ^ ((1 : ℝ) / 3) *
      MainXAux.Xi C₂ Pm.H ≤ 2 * Real.log (Pm.mult Pm.c.allTriv : ℝ) + Real.log (Pm.c.M : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hprod
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
      Real.log_mul (by positivity) hMpos.ne', Real.log_pow] at h1
    push_cast at h1
    linarith
  refine ⟨hfin, hmult2, ⟨hdisc, hlat⟩, hcov, hrat, hcrit, odd_M Pm.c, ?_, ?_, ?_⟩
  · exact_mod_cast hMlt
  · rw [Real.log_div hdR.ne' hMpos.ne', ← hT]
    have h1 : Pm.T - Real.log (Pm.c.M : ℝ) ≤ 11 * Pm.D := by
      rw [hlogM]; linarith [hg.hsum1]
    rw [hHeq] at hD
    linarith
  · rw [Real.log_div hdR.ne' hm2R.ne']
    have hlogMle : Real.log (Pm.c.M : ℝ) ≤ Real.log d := hlogMlt.le
    have hRd : Rd d = Pm.T ^ ((2 : ℝ) / 3) * Pm.H ^ ((1 : ℝ) / 3) := by
      rw [hHeq]; unfold Rd Hd Td; rw [hT]
    rw [hRd]
    have ha : Cstar * (Pm.T ^ ((2 : ℝ) / 3) * Pm.H ^ ((1 : ℝ) / 3)) =
        Cstar * Pm.T ^ ((2 : ℝ) / 3) * Pm.H ^ ((1 : ℝ) / 3) := by ring
    linarith [hlogprod, hE, hlogMle, ha]

end X
end SpherePack
