module

public import Mathlib

@[expose] public section

open MeasureTheory Module Real Metric Filter
noncomputable section
namespace SpherePack

structure BallPacking (d : ℕ) where
  r : ℝ
  r_pos : 0 < r
  centers : Set (EuclideanSpace ℝ (Fin d))
  sep : ∀ x ∈ centers, ∀ y ∈ centers, x ≠ y → 2 * r ≤ dist x y

def BallPacking.density {d : ℕ} (P : BallPacking d) : ENNReal :=
  limsup (fun R : ℝ => volume ((⋃ x ∈ P.centers, ball x P.r) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) R) /
    volume (ball (0 : EuclideanSpace ℝ (Fin d)) R)) atTop

def packingDensity (d : ℕ) : ENNReal := ⨆ P : BallPacking d, P.density

structure FullRankLattice (d : ℕ) where
  L : Submodule ℤ (EuclideanSpace ℝ (Fin d))
  [discrete : DiscreteTopology L]
  [isLattice : IsZLattice ℝ L]

def FullRankLattice.lambda1 {d : ℕ} (P : FullRankLattice d) : ℝ :=
  sInf {t : ℝ | ∃ v ∈ P.L, v ≠ 0 ∧ t = ‖v‖}

def unitBallVolume (d : ℕ) : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

def FullRankLattice.ratio {d : ℕ} (P : FullRankLattice d) : ℝ :=
  unitBallVolume d * P.lambda1 ^ d / ZLattice.covolume P.L

def latticeDensity (d : ℕ) : ℝ := (⨆ P : FullRankLattice d, P.ratio) / 2 ^ d

end SpherePack
