module

public import SpherePack.ConstrCore
public import SpherePack.MainXAux

@[expose] public section

open Module Filter Asymptotics Topology
noncomputable section
namespace SpherePack
namespace X

lemma eventually_rho_le (ε : ℝ) (hε : 0 < ε) : ∀ᶠ d : ℕ in atTop,
    27.5 * Real.exp (Hd d / 3) * Hd d ≤ ε * Rd d := by
  have hδ : (0 : ℝ) < (ε / 27.5) ^ 3 := by positivity
  have h1 : ∀ᶠ T : ℝ in atTop, Real.log T ^ 2 ≤ (ε / 27.5) ^ 3 * T :=
    (((Real.isLittleO_pow_log_id_atTop (n := 2)).def hδ).and (eventually_ge_atTop (1 : ℝ))).mono
      fun T ⟨h, hT⟩ => by
        simp only [Real.norm_eq_abs, id_eq] at h
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)] at h
        exact h
  have h2 : ∀ᶠ T : ℝ in atTop, Real.exp 1 ≤ T := eventually_ge_atTop _
  filter_upwards [MainXAux.tendsto_log_nat.eventually (h1.and h2)] with d hd
  obtain ⟨hd1, hd2⟩ := hd
  have hd1' : Real.log (Td d) ^ 2 ≤ (ε / 27.5) ^ 3 * Td d := hd1
  have hd2' : Real.exp 1 ≤ Td d := hd2
  clear hd1 hd2
  set T := Td d with hT
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hd2'
  have hH1 : 1 ≤ Real.log T := MainXAux.one_le_log_of_exp_le hd2'
  have hHdef : Hd d = Real.log T := rfl
  rw [hHdef]
  set H := Real.log T with hH
  have hH0 : 0 < H := by linarith
  have hexp : Real.exp (H / 3) = T ^ ((1 : ℝ) / 3) := by
    rw [Real.rpow_def_of_pos hT0]
    congr 1
    ring
  have hRd : Rd d = T ^ ((2 : ℝ) / 3) * H ^ ((1 : ℝ) / 3) := rfl
  rw [hexp, hRd]
  have hA : 27.5 * H ^ ((2 : ℝ) / 3) ≤ ε * T ^ ((1 : ℝ) / 3) := by
    have ha : 0 ≤ 27.5 * H ^ ((2 : ℝ) / 3) := by positivity
    have hb : 0 ≤ ε * T ^ ((1 : ℝ) / 3) := by positivity
    refine (pow_le_pow_iff_left₀ ha hb (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
    have e1 : (H ^ ((2 : ℝ) / 3)) ^ 3 = H ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le]
      norm_num
    have e2 : (T ^ ((1 : ℝ) / 3)) ^ 3 = T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
      norm_num
    rw [mul_pow, mul_pow, e1, e2]
    have : (27.5 : ℝ) ^ 3 * H ^ 2 ≤ (27.5 : ℝ) ^ 3 * ((ε / 27.5) ^ 3 * T) :=
      mul_le_mul_of_nonneg_left hd1' (by positivity)
    calc (27.5 : ℝ) ^ 3 * H ^ 2 ≤ (27.5 : ℝ) ^ 3 * ((ε / 27.5) ^ 3 * T) := this
      _ = ε ^ 3 * T := by field_simp
  have eH : H = H ^ ((2 : ℝ) / 3) * H ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add hH0]
    norm_num
  have eT : T ^ ((2 : ℝ) / 3) = T ^ ((1 : ℝ) / 3) * T ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add hT0]
    norm_num
  have hnn : 0 ≤ T ^ ((1 : ℝ) / 3) * H ^ ((1 : ℝ) / 3) := by positivity
  calc 27.5 * T ^ ((1 : ℝ) / 3) * H
      = (27.5 * H ^ ((2 : ℝ) / 3)) * (T ^ ((1 : ℝ) / 3) * H ^ ((1 : ℝ) / 3)) := by
        conv_lhs => rw [eH]
        ring
    _ ≤ (ε * T ^ ((1 : ℝ) / 3)) * (T ^ ((1 : ℝ) / 3) * H ^ ((1 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_right hA hnn
    _ = ε * (T ^ ((2 : ℝ) / 3) * H ^ ((1 : ℝ) / 3)) := by rw [eT]; ring

theorem construction_solution : ∃ (τ : ℕ → ℝ) (M m : ℕ → ℕ),
    Tendsto (fun d : ℕ => τ d / Real.log d) atTop atTop ∧
    (fun d : ℕ => Real.log ((d : ℝ) / M d)) =o[atTop] Rd ∧
    (fun d : ℕ => Real.log ((d : ℝ) / m d)) =O[atTop] Rd ∧
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∃ (G : Type) (_ : CommGroup G) (_ : Fintype G) (A : G →* Matrix.orthogonalGroup (Fin d) ℝ)
        (Λ : Submodule ℤ (RE d)),
        (∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ ∧ ZLattice.covolume Λ = 1) ∧
        Odd (Fintype.card G) ∧ Fintype.card G < d ∧ Function.Injective A ∧
        PreservesLattice A Λ ∧ MultiplicityAtLeastTwo A Λ ∧ SectionCriterion A Λ (τ d) ∧
        Fintype.card G = M d ∧ finrank ℝ (fixedSpace A) = m d := by
  obtain ⟨d₀, h⟩ := construction_core
  have key : ∀ d : ℕ, ∃ M m : ℕ, d₀ ≤ d →
      ∃ (G : Type) (_ : CommGroup G) (_ : Fintype G) (A : G →* Matrix.orthogonalGroup (Fin d) ℝ)
        (Λ : Submodule ℤ (RE d)),
        (∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ ∧ ZLattice.covolume Λ = 1) ∧
        Odd (Fintype.card G) ∧ Fintype.card G < d ∧ Function.Injective A ∧
        PreservesLattice A Λ ∧ MultiplicityAtLeastTwo A Λ ∧ SectionCriterion A Λ ((Real.log d) ^ 2) ∧
        Fintype.card G = M ∧ finrank ℝ (fixedSpace A) = m ∧ 0 < m ∧ m ≤ d ∧
        Real.log ((d : ℝ) / M) ≤ 27.5 * Real.exp (Hd d / 3) * Hd d ∧
        Real.log ((d : ℝ) / m) ≤ Cstar * Rd d := by
    intro d
    by_cases hd : d₀ ≤ d
    · obtain ⟨G, hG, hF, A, Λ, hΛ, hodd, hlt, hinj, hpres, hmult, hsec, hmpos, hmle, hlogM, hlogm⟩ :=
        h d hd
      exact ⟨Fintype.card G, finrank ℝ (fixedSpace A), fun _ =>
        ⟨G, hG, hF, A, Λ, hΛ, hodd, hlt, hinj, hpres, hmult, hsec, rfl, rfl, hmpos, hmle, hlogM,
          hlogm⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' hd⟩
  choose M m hMm using key
  refine ⟨fun d => (Real.log d) ^ 2, M, m, ?_, ?_, ?_, d₀, fun d hd => ?_⟩
  · refine Tendsto.congr' ?_ MainXAux.tendsto_log_nat
    filter_upwards [eventually_ge_atTop 2] with d hd
    have : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast hd)
    field_simp
  · refine isLittleO_iff.2 fun ε hε => ?_
    filter_upwards [eventually_ge_atTop d₀, eventually_rho_le ε hε] with d hd hρ
    obtain ⟨G, hG, hF, A, Λ, hΛ, hodd, hlt, hinj, hpres, hmult, hsec, hcard, hm, hmpos, hmle, hlogM,
      hlogm⟩ := hMm d hd
    have hMpos : 0 < M d := hcard ▸ Fintype.card_pos
    have hMlt : M d < d := hcard ▸ hlt
    have h0 : 0 ≤ Real.log ((d : ℝ) / M d) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (by exact_mod_cast hMpos)]
      simpa using (by exact_mod_cast hMlt.le : (M d : ℝ) ≤ d)
    rw [Real.norm_eq_abs, abs_of_nonneg h0, Real.norm_eq_abs]
    calc Real.log ((d : ℝ) / M d) ≤ ε * Rd d := hlogM.trans hρ
      _ ≤ ε * |Rd d| := mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
  · refine IsBigO.of_bound Cstar ?_
    filter_upwards [eventually_ge_atTop d₀] with d hd
    obtain ⟨G, hG, hF, A, Λ, hΛ, hodd, hlt, hinj, hpres, hmult, hsec, hcard, hm, hmpos, hmle, hlogM,
      hlogm⟩ := hMm d hd
    have h0 : 0 ≤ Real.log ((d : ℝ) / m d) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (by exact_mod_cast hmpos)]
      simpa using (by exact_mod_cast hmle : (m d : ℝ) ≤ d)
    rw [Real.norm_eq_abs, abs_of_nonneg h0, Real.norm_eq_abs]
    calc Real.log ((d : ℝ) / m d) ≤ Cstar * Rd d := hlogm
      _ ≤ Cstar * |Rd d| := mul_le_mul_of_nonneg_left (le_abs_self _) MainXAux.Cstar_pos.le
  · obtain ⟨G, hG, hF, A, Λ, hΛ, hodd, hlt, hinj, hpres, hmult, hsec, hcard, hm, -⟩ := hMm d hd
    exact ⟨G, hG, hF, A, Λ, hΛ, hodd, hlt, hinj, hpres, hmult, hsec, hcard, hm⟩

end X
end SpherePack
