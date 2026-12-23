module

public import SpherePack.SymDim

@[expose] public section

open MeasureTheory Module Real Metric Filter Topology Asymptotics
noncomputable section
namespace SpherePack

theorem sectionCriterion_mono {d : ℕ} {G : Type} [Group G]
    (A : G →* Matrix.orthogonalGroup (Fin d) ℝ) (Λ : Submodule ℤ (RE d)) {τ τ' : ℝ}
    (h : τ ≤ τ') (H : SectionCriterion A Λ τ') : SectionCriterion A Λ τ := by
  intro S h1 h2 h3
  have h4 := H S h1 h2 h3
  have hm : 0 ≤ min (S.ncard : ℝ) ((Components A Λ \ S).ncard : ℝ) :=
    le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right h hm]

theorem latticeDensity_nonneg' (d : ℕ) : 0 ≤ latticeDensity d := by
  unfold latticeDensity
  refine div_nonneg (Real.iSup_nonneg fun P => ?_) (by positivity)
  unfold FullRankLattice.ratio
  have h1 : 0 ≤ unitBallVolume d := ENNReal.toReal_nonneg
  have h2 : 0 ≤ P.lambda1 := by
    unfold FullRankLattice.lambda1
    exact Real.sInf_nonneg (by rintro _ ⟨v, -, -, rfl⟩; exact norm_nonneg v)
  have h3 : 0 ≤ ZLattice.covolume P.L := by
    have := P.discrete
    have := P.isLattice
    exact ZLattice.covolume_pos P.L volume |>.le
  positivity

theorem exists_eps_of_forall {D : Set ℕ} (hD : D.Infinite) (X Y : D → ℝ)
    (hY : ∀ d, 0 ≤ Y d)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ d : D, N ≤ (d : ℕ) → (1 - ε) * X d ≤ Y d) :
    ∃ ε : D → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ d, (1 - ε d) * X d ≤ Y d := by
  have : Nonempty D := hD.to_subtype.nonempty
  choose N hN using fun k : ℕ => h (1 / ((k : ℝ) + 1)) (by positivity)
  let kk : ℕ → ℕ := fun d => Nat.findGreatest (fun k => N k ≤ d) d
  let e : ℕ → ℝ := fun d => if N 0 ≤ d then 1 / ((kk d : ℝ) + 1) else 1
  refine ⟨fun d => e d, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    obtain ⟨b, hbD, hb⟩ := hD.exists_gt (max (N 0) (max (N m) m))
    refine ⟨⟨b, hbD⟩, fun d hd => ?_⟩
    have hd' : b ≤ (d : ℕ) := hd
    have h0 : N 0 ≤ (d : ℕ) := by
      have := le_max_left (N 0) (max (N m) m); omega
    have hNm : N m ≤ (d : ℕ) := by
      have := le_max_left (N m) m
      have := le_max_right (N 0) (max (N m) m); omega
    have hmd : m ≤ (d : ℕ) := by
      have := le_max_right (N m) m
      have := le_max_right (N 0) (max (N m) m); omega
    have hk : m ≤ kk d := Nat.le_findGreatest hmd hNm
    have : e d = 1 / ((kk d : ℝ) + 1) := by simp [e, h0]
    rw [Real.dist_eq, sub_zero, this, abs_of_nonneg (by positivity)]
    refine lt_of_le_of_lt ?_ hm
    gcongr
  · intro d
    by_cases h0 : N 0 ≤ (d : ℕ)
    · have : e d = 1 / ((kk d : ℝ) + 1) := by simp [e, h0]
      show (1 - e d) * X d ≤ Y d
      rw [this]
      exact hN (kk d) d (Nat.findGreatest_spec (P := fun k => N k ≤ (d : ℕ)) (Nat.zero_le _) h0)
    · have : e d = 1 := by simp [e, h0]
      show (1 - e d) * X d ≤ Y d
      rw [this]
      simpa using hY d

theorem sym_main (D : Set ℕ) (hD : D.Infinite) (Λ : (d : D) → Submodule ℤ (RE d))
    (G : D → Type) [∀ d, CommGroup (G d)] [∀ d, Fintype (G d)]
    (A : (d : D) → G d →* Matrix.orthogonalGroup (Fin d) ℝ)
    (hΛ : ∀ d, ∃ _ : DiscreteTopology (Λ d), IsZLattice ℝ (Λ d) ∧ ZLattice.covolume (Λ d) = 1)
    (hG : ∀ d, Odd (Fintype.card (G d)) ∧ Fintype.card (G d) < d ∧
      Function.Injective (A d) ∧ PreservesLattice (A d) (Λ d) ∧ MultiplicityAtLeastTwo (A d) (Λ d))
    (hM : ∃ ε : D → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ d, (Fintype.card (G d) : ℝ) = ((d : ℕ) : ℝ) ^ (1 - ε d))
    (hq : ∃ ε : D → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ d, (finrank ℝ (Q0 (A d)) : ℝ) = ((d : ℕ) : ℝ) ^ (2 - ε d))
    (hτ : ∃ τ : D → ℝ, Tendsto (fun d : D => τ d / Real.log (d : ℕ)) atTop atTop ∧
      ∀ d, SectionCriterion (A d) (Λ d) (τ d)) :
    ∃ ε : D → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ d : D,
      (1 - ε d) * ((Fintype.card (G d) : ℝ) * (finrank ℝ (Q0 (A d)) : ℝ) / Real.exp 1) ≤
        (2 : ℝ) ^ (d : ℕ) * latticeDensity d := by
  have : Nonempty D := hD.to_subtype.nonempty
  obtain ⟨_, -, -⟩ := hM
  obtain ⟨εq, hεq, hqe⟩ := hq
  obtain ⟨τ, hτl, hτs⟩ := hτ
  obtain ⟨Bq, hBq⟩ := Filter.eventually_atTop.1
    ((tendsto_order.1 hεq).2 (1 / 10) (by norm_num))
  obtain ⟨Bτ, hBτ⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hτl 20)
  refine exists_eps_of_forall hD
    (fun d => (Fintype.card (G d) : ℝ) * (finrank ℝ (Q0 (A d)) : ℝ) / Real.exp 1)
    (fun d => (2 : ℝ) ^ (d : ℕ) * latticeDensity d)
    (fun d => mul_nonneg (by positivity) (latticeDensity_nonneg' _)) ?_
  intro ε hε
  obtain ⟨d₀, hd₀⟩ := sym_dim ε hε
  refine ⟨max d₀ (max (Bq : ℕ) (max (Bτ : ℕ) 2)), fun d hd => ?_⟩
  have hd0 : d₀ ≤ (d : ℕ) := le_trans (le_max_left _ _) hd
  have hdq : (Bq : ℕ) ≤ (d : ℕ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hdτ : (Bτ : ℕ) ≤ (d : ℕ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hd
  have hd2 : 2 ≤ (d : ℕ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hd
  obtain ⟨hdisc, hlat, hcov⟩ := hΛ d
  have := hdisc
  have := hlat
  obtain ⟨hodd, hlt, hinj, hpres, hmult⟩ := hG d
  have hq1 : εq d < 1 / 10 := hBq d hdq
  have hd1 : (1 : ℝ) ≤ (d : ℕ) := by exact_mod_cast (by omega : 1 ≤ (d : ℕ))
  have hq2 : ((d : ℕ) : ℝ) ^ ((19 : ℝ) / 10) ≤ (finrank ℝ (Q0 (A d)) : ℝ) := by
    rw [hqe d]
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
  have hlog : 0 < Real.log ((d : ℕ) : ℝ) := Real.log_pos (by
    have : (2 : ℝ) ≤ (d : ℕ) := by exact_mod_cast hd2
    linarith)
  have hτ2 : 20 * Real.log ((d : ℕ) : ℝ) ≤ τ d := by
    have := hBτ d hdτ
    rw [le_div_iff₀ hlog] at this
    linarith
  have hsc := sectionCriterion_mono (A d) (Λ d) hτ2 (hτs d)
  have key := hd₀ (d : ℕ) hd0 (A d) (Λ d) hcov hodd hlt hinj hpres hmult hq2 hsc
  calc (1 - ε) * ((Fintype.card (G d) : ℝ) * (finrank ℝ (Q0 (A d)) : ℝ) / Real.exp 1)
      = (1 - ε) * (Fintype.card (G d) : ℝ) * (finrank ℝ (Q0 (A d)) : ℝ) / Real.exp 1 := by ring
    _ ≤ _ := key

end SpherePack
