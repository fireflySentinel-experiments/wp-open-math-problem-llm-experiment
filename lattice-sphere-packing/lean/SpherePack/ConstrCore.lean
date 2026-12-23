module

public import SpherePack.ConstrMain
public import SpherePack.ConstrConfig
public import SpherePack.ConstrData
public import SpherePack.Rational
public import SpherePack.ParamsX

@[expose] public section

open Module
noncomputable section
namespace SpherePack
namespace X

theorem construction_core : ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∃ (G : Type) (_ : CommGroup G) (_ : Fintype G) (A : G →* Matrix.orthogonalGroup (Fin d) ℝ)
      (Λ : Submodule ℤ (RE d)),
      (∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ ∧ ZLattice.covolume Λ = 1) ∧
      Odd (Fintype.card G) ∧ Fintype.card G < d ∧ Function.Injective A ∧
      PreservesLattice A Λ ∧ MultiplicityAtLeastTwo A Λ ∧
      SectionCriterion A Λ ((Real.log d) ^ 2) ∧ 0 < finrank ℝ (fixedSpace A) ∧
      finrank ℝ (fixedSpace A) ≤ d ∧
      Real.log ((d : ℝ) / Fintype.card G) ≤ 27.5 * Real.exp (Hd d / 3) * Hd d ∧
      Real.log ((d : ℝ) / finrank ℝ (fixedSpace A)) ≤ Cstar * Rd d := by
  obtain ⟨d₀, h₀⟩ := concrete_main
  refine ⟨max d₀ 1, fun d hd => ?_⟩
  have hd0 : 0 < d := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hd)
  obtain ⟨Pm, hfin, hmult2, ⟨hdisc, hlat⟩, hcov, hrat, hcrit, hodd, hMlt, hlogM, hlogm⟩ :=
    h₀ d (le_trans (le_max_left _ _) hd)
  have := hdisc
  have := hlat
  obtain ⟨b, hpart⟩ := Pm.c.rationalBlocks Pm.mult (Pm.Gamma0 d) hrat hmult2
  have hmult1 : ∀ i, 1 ≤ Pm.mult i := fun i => by have := hmult2 i; omega
  have hNI := Config.NIg_of_config Pm.c Pm.mult hmult1 b hpart
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hKpos : 0 < (d : ℝ) * vball d := mul_pos hdR (LatXAux.Count.vball_pos d)
  have hfr : ∀ S, finrank ℝ (b.part S) = Pm.c.dS Pm.mult S := by
    intro S
    rw [hpart S]
    exact AvgAux.finrank_VS Pm.c Pm.mult S
  have hvol : ∀ S, b.vol S = Pm.c.secCovol Pm.mult (Pm.Gamma0 d) S := by
    intro S
    let Φ : Submodule ℝ (Pm.c.V Pm.mult) → ℝ := fun W =>
      @ZLattice.covolume ↥W _ (Subtype.instMeasurableSpace : MeasurableSpace ↥W)
        ((Pm.Gamma0 d).comap (W.subtype.restrictScalars ℤ))
        (@MeasureTheory.MeasureSpace.volume ↥W (@measureSpaceOfInnerProductSpace ↥W _ _ _
          (Subtype.instMeasurableSpace : MeasurableSpace ↥W) _))
    exact congrArg Φ (hpart S)
  obtain ⟨A, Λ, hΛ, hAinj, hpres, hmult, hsec, hfix⟩ := Bridge.bridge_main hd0 hfin
    (Pm.c.actV Pm.mult) (Pm.Gamma0 d) b hNI (Pm.c.actV_injective Pm.mult hmult2)
    ((d : ℝ) * vball d) hKpos hcov ((Real.log d) ^ 2) Pm.c.allTriv
    (fun g x hx => by
      rw [hpart] at hx
      exact Config.fixed_of_shift_zero Pm.c Pm.mult (Multiplicative.toAdd g) Pm.c.allTriv
        (by funext j; simp [Config.shift, Config.allTriv]) x hx)
    (fun S hne hnu => by
      rw [hfr S, hvol S]
      exact hcrit S hne hnu)
  have hcard : Fintype.card (Multiplicative Pm.c.Grp) = Pm.c.M := MainXAux.card_Grp Pm.c
  have hm' : Pm.mult Pm.c.allTriv ≤ finrank ℝ (fixedSpace A) := by
    refine le_trans (le_of_eq ?_) hfix
    rw [hfr, Config.dS]
    simp [AsyXAux.adim_allTriv]
  have hm'2 := hmult2 Pm.c.allTriv
  have hmle : finrank ℝ (fixedSpace A) ≤ d := by
    have := Submodule.finrank_le (fixedSpace A)
    simpa using this
  have hmpos : 0 < finrank ℝ (fixedSpace A) := by omega
  refine ⟨Multiplicative Pm.c.Grp, inferInstance, inferInstance, A, Λ, hΛ, ?_, ?_, hAinj, hpres,
    hmult, hsec, hmpos, hmle, ?_, ?_⟩
  · rw [hcard]; exact hodd
  · rw [hcard]; exact hMlt
  · rw [hcard]; exact hlogM
  · refine le_trans (Real.log_le_log ?_ ?_) hlogm
    · exact div_pos hdR (by exact_mod_cast hmpos)
    · refine div_le_div_of_nonneg_left hdR.le ?_ ?_
      · have : (0 : ℝ) < Pm.mult Pm.c.allTriv := by exact_mod_cast (by omega : 0 < Pm.mult Pm.c.allTriv)
        exact this
      · exact_mod_cast hm'

end X
end SpherePack
