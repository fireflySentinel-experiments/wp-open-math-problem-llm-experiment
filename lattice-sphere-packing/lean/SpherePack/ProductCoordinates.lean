module

public import SpherePack.ProductSlices

@[expose] public section

open Module MeasureTheory Real Submodule ZSpan
noncomputable section
namespace SpherePack.X.ProductData

open LatGen LatXAux.Y LatXAux.Fib Config SPX

variable {c : Config} {u : Finset (Fin c.n) → ℕ} (D : ProductData c u) {j : Fin c.n}

theorem Mj_sandwich (S : Finset c.Comp) :
    (∀ f ∈ Zpi (YS c D.mult S), (qj c j : ℝ) • f ∈ D.Mj j S) ∧
      (∀ f ∈ D.Mj j S, (qj c j : ℝ) • f ∈ Zpi (YS c D.mult S)) := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · show D.ψS S ((qj c j : ℝ) • f) ∈ D.Lj j
    rw [map_smul]
    exact D.Zint_le_Lj j _ (show D.ψS S f ∈ c.Zint D.mult from (extG_Zint _ _ S f).1 hf)
  · rw [extG_Zint]
    have := D.Lj_le j _ hf
    intro z
    obtain ⟨m, hm⟩ := this z
    refine ⟨m, ?_⟩
    rw [map_smul]
    exact hm

theorem Mj_lat (S : Finset c.Comp) : ∃ _ : DiscreteTopology (D.Mj j S), IsZLattice ℝ (D.Mj j S) :=
  sandwich _ _ _ (qj_pos c j) (D.Mj_sandwich S).1 (D.Mj_sandwich S).2


theorem covol_Mj (S : Finset c.Comp) :
    ZLattice.covolume (D.Mj j S) = ∏ o : FibIdx c j,
      ZLattice.covolume ((D.pieceAt o).coords (secL S o) (secE S o)) := by
  classical
  obtain ⟨_, _⟩ := D.Mj_lat (j := j) S
  let M : ∀ o : FibIdx c j, Submodule ℤ ({y // D.βj S j y = o} → ℝ) := fun o =>
    ((D.pieceAt o).coords (secL S o) (secE S o)).comap
      ((LinearEquiv.funCongrLeft ℝ ℝ (D.blockEquiv S o)).toLinearMap.restrictScalars ℤ)
  have hM : ∀ o, ∃ _ : DiscreteTopology (M o), IsZLattice ℝ (M o) := by
    intro o
    obtain ⟨_, _⟩ := (D.pieceAt o).coords_lat (secL S o) (secE S o)
    have := instIsZLatticeComap ℝ ((D.pieceAt o).coords (secL S o) (secE S o))
      (LinearEquiv.funCongrLeft ℝ ℝ (D.blockEquiv S o)).toContinuousLinearEquiv
    exact zlat_of_eq (L' := ZLattice.comap ℝ _
      (LinearEquiv.funCongrLeft ℝ ℝ (D.blockEquiv S o)).toContinuousLinearEquiv.toLinearMap) rfl
  have : ∀ o, DiscreteTopology (M o) := fun o => (hM o).fst
  have : ∀ o, IsZLattice ℝ (M o) := fun o => (hM o).snd
  rw [covol_blocks (D.βj S j) M (D.Mj j S) (fun f => D.mem_Mj S f)]
  refine Finset.prod_congr rfl fun o _ => ?_
  obtain ⟨_, _⟩ := (D.pieceAt o).coords_lat (secL S o) (secE S o)
  exact covol_reindex (D.blockEquiv S o).symm _ (M o) (fun g => Iff.rfl)

def MΛ (S : Finset c.Comp) : Submodule ℤ (YS c D.mult S → ℝ) :=
  (Λtot D).comap ((D.ψS S).restrictScalars ℤ)

theorem qj_coprime (i j : Fin c.n) (h : i ≠ j) : Nat.Coprime (qj c i) (qj c j) :=
  Nat.Coprime.pow _ _ ((Nat.coprime_primes (c.prime i) (c.prime j)).2
    (fun he => h (c.inj he)))

theorem MΛ_eq (S : Finset c.Comp) : D.MΛ S = crtLat (qj c) (fun j => D.Mj j S) Finset.univ := by
  ext f
  show D.ψS S f ∈ Λtot D ↔ _
  rw [mem_crtLat]
  have hZ : ∀ n : ℕ, (n : ℝ) • D.ψS S f ∈ c.Zint D.mult ↔ (n : ℝ) • f ∈ Zpi _ := by
    intro n
    rw [← map_smul, extG_Zint]
    rfl
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(hZ _).1 h1, fun j _ => ?_⟩
    show D.ψS S _ ∈ D.Lj j
    rw [map_smul]; exact h2 j
  · rintro ⟨h1, h2⟩
    refine ⟨(hZ _).2 h1, fun j => ?_⟩
    have := h2 j (Finset.mem_univ j)
    have h' : D.ψS S ((((∏ j' ∈ Finset.univ.erase j, qj c j' : ℕ)) : ℝ) • f) ∈ D.Lj j := this
    rwa [map_smul] at h'

theorem MΛ_covol (S : Finset c.Comp) :
    (∃ (_ : DiscreteTopology (D.MΛ S)) (_ : IsZLattice ℝ (D.MΛ S)),
      ZLattice.covolume (D.MΛ S) = ∏ j, ZLattice.covolume (D.Mj j S)) := by
  rw [MΛ_eq]
  exact crt (fun j => qj_pos c j) qj_coprime (fun j => (D.Mj_sandwich S).1)
    (fun j => (D.Mj_sandwich S).2) Finset.univ

theorem secCovol_eq (Γ : Submodule ℤ (c.V D.mult)) (S : Finset c.Comp)
    [DiscreteTopology (Γ.comap ((D.ψS S).restrictScalars ℤ))]
    [IsZLattice ℝ (Γ.comap ((D.ψS S).restrictScalars ℤ))] :
    c.secCovol D.mult Γ S = ZLattice.covolume (Γ.comap ((D.ψS S).restrictScalars ℤ)) *
      √(Matrix.gram ℝ (fun y : YS c D.mult S => vecG c D.mult y.1)).det := by
  let ips : InnerProductSpace ℝ ↥(c.VS D.mult S) := inferInstance
  have h := @covol_ips _ _ ips _ _ _ _ _ (φG c D.mult S)
    (Γ.comap ((c.VS D.mult S).subtype.restrictScalars ℤ))
    (Γ.comap ((D.ψS S).restrictScalars ℤ)) _ _ (fun f => Iff.rfl)
  refine h.trans (congrArg (fun G => _ * √(Matrix.det G)) ?_)
  ext y y'
  show inner ℝ (extG c D.mult S (Pi.single y 1)) (extG c D.mult S (Pi.single y' 1)) = _
  rw [extG_single, extG_single]
  rfl

theorem scaleV_symm_ψS (τ' : (i : c.Comp) → Fin (D.mult i) → ℝ) (hτ : ∀ i κ, τ' i κ ≠ 0)
    (S : Finset c.Comp) (f : YS c D.mult S → ℝ) :
    (scaleV τ' hτ).symm (D.ψS S f) = D.ψS S (diagEquiv (fun y : YS c D.mult S => (τ' y.1.1 y.1.2.1)⁻¹)
      (fun _y => inv_ne_zero (hτ _ _)) f) := by
  apply Subtype.ext
  ext z
  rw [scaleV_symm_apply, scaleE_apply, ψS_apply, ψS_apply, extG_apply, extG_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [diagEquiv_apply]
  by_cases hv : vecG c D.mult y.1 z = 0
  · simp [hv]
  · have hs := vecG_supp c D.mult y.1 z hv
    have : τ' z.1 z.2.1 = τ' y.1.1 y.1.2.1 :=
      congrArg (fun a : Σ i, Fin (D.mult i) => τ' a.1 a.2) hs
    rw [this]; ring

end SpherePack.X.ProductData
