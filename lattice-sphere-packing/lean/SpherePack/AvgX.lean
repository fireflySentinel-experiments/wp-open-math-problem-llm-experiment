module

public import SpherePack.AvgMainX3

@[expose] public section

open Module Real
noncomputable section
namespace SpherePack
namespace X
namespace Config
variable (c : Config)

theorem avgHyp_of_rat (mult : c.Comp → ℕ) (hmult : ∀ i, 2 ≤ mult i) (Γ : Submodule ℤ (c.V mult))
    [DiscreteTopology Γ] [IsZLattice ℝ Γ] (hrat : c.IsRatLattice mult Γ)
    (hcov : ZLattice.covolume Γ = finrank ℝ (c.V mult) * vball (finrank ℝ (c.V mult)))
    (hprop : ∑ S ∈ Finset.univ.filter (fun S : Finset c.Comp => S.Nonempty ∧ S ≠ Finset.univ),
        vball (c.dS mult S) / c.secCovol mult Γ S ≤ 1 / (finrank ℝ (c.V mult) : ℝ) ^ 3) :
    AveragingBound (Multiplicative c.Grp) (c.actV mult) (c.full mult)
      (1 / (finrank ℝ (c.V mult) : ℝ) ^ 3) :=
  AvgAux.avgHyp_main hmult hrat hcov hprop

end Config
end X
end SpherePack
