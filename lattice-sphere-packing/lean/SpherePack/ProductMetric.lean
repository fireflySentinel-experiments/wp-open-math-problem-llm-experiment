module

public import SpherePack.ProductCoordinates

@[expose] public section

open Module MeasureTheory Real Submodule ZSpan
noncomputable section
namespace SpherePack.X.ProductData

open LatGen LatXAux.Y LatXAux.Fib Config SPX

variable {c : Config} {u : Finset (Fin c.n) → ℕ} (D : ProductData c u) {j : Fin c.n}

def localWeight (j : Fin c.n) (i : c.Comp) (a : Option (Line (c.p j) (c.k j)))
    (n : ℕ) : ℝ :=
  if hi : i j = none then
    match a with
    | some ℓ => if hn : n < u ((c.trivSet i).erase j) then
        (D.piece j i hi).weight (Sum.inl (ℓ, ⟨n, hn⟩, 0)) else 0
    | none => if hn : n < D.mult i then
        (D.piece j i hi).weight (Sum.inr ⟨n, hn⟩) else 0
  else 0

def phiJ (j : Fin c.n) (i : c.Comp) (κ : Fin (D.mult i)) : ℝ :=
  D.localWeight j (Function.update i j none) (i j) κ.val

theorem phiJ_Ψ (S : Finset c.Comp) (o : FibIdx c j) (pos : D.YFo S o) :
    D.phiJ j (D.Ψ S o pos).1.1 (D.Ψ S o pos).1.2.1 = (D.pieceAt o).weight pos.1 := by
  have hu : Function.update (oi o) j none = oi o := Function.update_eq_self_iff.2 (ohi o).symm
  rcases pos with ⟨⟨ℓ, κ, t⟩ | m, hpos⟩
  · simp only [phiJ, Ψ, Function.update_idem, hu, Function.update_self, Fin.val_cast]
    rw [localWeight, dite_eq_left (ohi o)]
    simp only [dite_eq_left κ.isLt]
    unfold pieceAt LocalLattice.weight
    rw [(D.piece j (oi o) (ohi o)).constant ℓ κ 0 t]
    rfl
  · simp only [phiJ, Ψ, hu, ohi]
    rw [localWeight, dite_eq_left (ohi o)]
    simp only [dite_eq_left m.isLt]
    rfl

theorem sum_phiJ (S : Finset c.Comp) :
    ∑ y : YS c D.mult S, D.phiJ j y.1.1 y.1.2.1 =
      ∑ o : FibIdx c j, ∑ pos : D.YFo S o, (D.pieceAt o).weight pos.1 := by
  classical
  rw [← Fintype.sum_fiberwise (D.βj S j) (fun y => D.phiJ j y.1.1 y.1.2.1)]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← (D.blockEquiv S o).sum_comp]
  exact Finset.sum_congr rfl fun pos _ => D.phiJ_Ψ S o pos

def logτ (i : c.Comp) (κ : Fin (D.mult i)) : ℝ :=
  ∑ j, D.phiJ j i κ - ψG c D.mult ⟨i, κ, 0⟩

def τ (i : c.Comp) (κ : Fin (D.mult i)) : ℝ := Real.exp (D.logτ i κ)

theorem τ_pos (i : c.Comp) (κ : Fin (D.mult i)) : 0 < D.τ i κ :=
  Real.exp_pos _

def glued : Submodule ℤ (c.V D.mult) := D.GammaT D.τ (fun i κ => (D.τ_pos i κ).ne')

def inverseScale (S : Finset c.Comp) : (YS c D.mult S → ℝ) ≃ₗ[ℝ] (YS c D.mult S → ℝ) :=
  diagEquiv (fun y : YS c D.mult S => (D.τ y.1.1 y.1.2.1)⁻¹)
    (fun _ => inv_ne_zero (D.τ_pos _ _).ne')

theorem glued_comap (S : Finset c.Comp) :
    D.glued.comap ((D.ψS S).restrictScalars ℤ) =
      ZLattice.comap ℝ (D.MΛ S) (D.inverseScale S).toContinuousLinearEquiv.toLinearMap := by
  ext f
  show D.ψS S f ∈ D.glued ↔ D.ψS S (D.inverseScale S f) ∈ D.Λtot
  rw [glued, GammaT_eq]
  show (scaleV D.τ (fun i κ => (D.τ_pos i κ).ne')).symm (D.ψS S f) ∈ D.Λtot ↔ _
  rw [scaleV_symm_ψS]
  rfl

theorem glued_comap_lat (S : Finset c.Comp) :
    ∃ _ : DiscreteTopology (D.glued.comap ((D.ψS S).restrictScalars ℤ)),
      IsZLattice ℝ (D.glued.comap ((D.ψS S).restrictScalars ℤ)) := by
  obtain ⟨_, _, _⟩ := D.MΛ_covol S
  have := instIsZLatticeComap ℝ (D.MΛ S) (D.inverseScale S).toContinuousLinearEquiv
  exact zlat_of_eq (D.glued_comap S)

end SpherePack.X.ProductData
