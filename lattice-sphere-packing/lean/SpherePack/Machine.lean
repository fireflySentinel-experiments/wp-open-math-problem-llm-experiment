module

public import SpherePack.SharpShell
public import SpherePack.SelectLattice
public import SpherePack.MachCore

@[expose] public section

open MeasureTheory Real Module Metric
noncomputable section
namespace SpherePack

private lemma selection_bound {δ D n M I T : ℝ}
    (hδ : 0 < δ) (hδ12 : δ ≤ 1 / 12) (hD : 0 < D) (hδD : 10 / δ ^ 2 ≤ D)
    (hn : 1 ≤ n) (hnD : n ≤ D) (hm : 0 < M)
    (hI : I = 2 * Real.exp (Real.log (M * D * n) - 5 * δ + δ))
    (hT : T = 2 * M * n * (1 - 2 * δ)) :
    (I + T * Real.exp 1) / (D * T) + (I + T * Real.exp 1) * (1 / D ^ 3) / (δ * M) < 1 := by
  have hn0 : 0 < n := by linarith
  have hT0 : 0 < T := by rw [hT]; exact mul_pos (by positivity) (by linarith)
  have he : Real.exp (-(4 * δ)) ≤ 1 - 3 * δ := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (4 * δ)) (show 0 ≤ 1 - 3 * δ by linarith)
    nlinarith
  have hI' : I ≤ D * T * (1 - δ) := by
    rw [hI, show Real.log (M * D * n) - 5 * δ + δ = Real.log (M * D * n) + -(4 * δ) by ring,
      Real.exp_add, Real.exp_log (by positivity), hT]
    calc
      _ = 2 * (M * D * n) * Real.exp (-(4 * δ)) := by ring
      _ ≤ 2 * (M * D * n) * ((1 - 2 * δ) * (1 - δ)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = _ := by ring
  have hδ2 : 10 ≤ D * δ ^ 2 := (div_le_iff₀ (by positivity)).mp hδD
  have hδ1 : 10 ≤ D * δ := hδ2.trans (mul_le_mul_of_nonneg_left (by nlinarith) hD.le)
  have h1 : I + T * Real.exp 1 ≤ D * T * (1 - δ / 2) := by
    have he' : Real.exp 1 ≤ D * δ / 2 := by linarith [Real.exp_one_lt_d9]
    linarith [mul_le_mul_of_nonneg_left he' hT0.le]
  have h2 : I + T * Real.exp 1 ≤ 2 * M * D ^ 2 := by
    calc
      _ ≤ D * T := h1.trans (mul_le_of_le_one_right (by positivity) (by linarith))
      _ ≤ D * (2 * M * D) := by
        refine mul_le_mul_of_nonneg_left ?_ hD.le
        rw [hT]
        exact (mul_le_of_le_one_right (by positivity) (by linarith)).trans
          (mul_le_mul_of_nonneg_left hnD (by positivity))
      _ = _ := by ring
  have h3 : (I + T * Real.exp 1) / (D * T) ≤ 1 - δ / 2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h4 : (I + T * Real.exp 1) * (1 / D ^ 3) / (δ * M) < δ / 2 := by
    calc
      _ ≤ 2 * M * D ^ 2 * (1 / D ^ 3) / (δ * M) := by gcongr
      _ = 2 / (D * δ) := by field_simp
      _ < δ / 2 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  linarith

set_option maxHeartbeats 1000000 in
theorem ellipsoid_machine (δ : ℝ) (hδ : 0 < δ) (hδ12 : δ ≤ 1 / 12) : ∃ d₀ : ℕ, ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V], d₀ ≤ finrank ℝ V →
    ∀ (G : Type) [Group G] [Fintype G] (act : G →* (V ≃ₗᵢ[ℝ] V)) {m : ℕ}
      (H : Fin m → V →ₗ[ℝ] V), IsDeformFamily H → (∀ k (g : G) v, H k (act g v) = act g (H k v)) →
    (finrank ℝ V : ℝ) ^ ((19 : ℝ) / 10) ≤ m →
    (Fintype.card G : ℝ) ≤ finrank ℝ V →
    ∀ full : Set V, (∀ v ∈ full, ∀ g, act g v ∈ full) → (∀ v ∈ full, -v ∈ full) →
    (∀ v ∈ full, Function.Injective (fun p : G × Bool => (if p.2 then (-1 : ℝ) else 1) • act p.1 v)) →
    AveragingBound G act full (1 / (finrank ℝ V : ℝ) ^ 3) →
    ∃ L : Submodule ℤ V, (∃ (_ : DiscreteTopology L), IsZLattice ℝ L) ∧ (∀ v ∈ L, v ≠ 0 → 1 ≤ ‖v‖) ∧
      ZLattice.covolume L ≤ Real.exp (1 + 6 * δ) * vball (finrank ℝ V) / (m * Fintype.card G) := by
  obtain ⟨d₁, hshell⟩ := sharp_shell_majorant δ hδ
  obtain ⟨d₂, hasym⟩ := Mach.asymp_facts
  have hev : ∀ᶠ D : ℝ in Filter.atTop,
      10 / δ ^ 2 ≤ D ∧ Real.log D ≤ δ / 4 * D ^ ((1 : ℝ) / 3) := by
    filter_upwards [Filter.eventually_ge_atTop (10 / δ ^ 2), Filter.eventually_ge_atTop 1,
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).bound
        (show 0 < δ / 4 by positivity)] with D hD hD1 hl
    rw [Real.norm_of_nonneg (Real.log_nonneg hD1), Real.norm_of_nonneg (by positivity)] at hl
    exact ⟨hD, hl⟩
  obtain ⟨d₃, hd₃⟩ := Filter.eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨max (max d₁ d₂) d₃, ?_⟩
  intro V _ _ _ _ _ hd G _ _ act m H hH hcomm hm hG full hfG hfneg hinj hAvg
  classical
  obtain ⟨hδD, hlogδ⟩ := hd₃ (finrank ℝ V) (le_of_max_le_right hd)
  replace hd := le_of_max_le_left hd
  obtain ⟨hl3, hl40, hnetD⟩ := hasym (finrank ℝ V) (le_of_max_le_right hd)
  set d := finrank ℝ V with hd_def
  set D : ℝ := (d : ℝ) with hD_def
  set ℓ := Real.log D with hℓ
  set M : ℝ := (m : ℝ) with hM
  set n := Fintype.card G with hn
  set κ := D ^ (-(1 : ℝ) / 3) with hκ

  have hDpos : 0 < D := by
    rcases (Nat.cast_nonneg d : (0 : ℝ) ≤ d).lt_or_eq with h | h
    · exact h
    · rw [hℓ, hD_def, ← h, Real.log_zero] at hl3; norm_num at hl3
  have hDe : Real.exp 3 ≤ D := by
    rw [← Real.exp_log hDpos]; exact Real.exp_le_exp.2 hl3
  have hD20 : 20 ≤ D := by linarith [Mach.exp_three_gt]
  have hD1 : 1 ≤ D := by linarith
  have hd11 : 11 ≤ d := by exact_mod_cast (show (11 : ℝ) ≤ d by linarith)
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hMD : D ≤ M := by
    calc D = D ^ (1 : ℝ) := (Real.rpow_one D).symm
      _ ≤ D ^ ((19 : ℝ) / 10) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      _ ≤ M := hm
  have hMpos : 0 < M := by linarith
  have hm0 : 0 < m := Nat.cast_pos.1 hMpos
  have hMD2 : M ≤ D ^ 2 := by
    rw [sq]
    exact (Nat.cast_le.2 (Mach.IsDeformFamily.card_le hH)).trans_eq (by push_cast; rfl)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos
  have hnD : (n : ℝ) ≤ D := hG

  have hκpos : 0 < κ := Real.rpow_pos_of_pos hDpos _
  have hκD : κ * D ^ ((1 : ℝ) / 3) = 1 := by
    rw [hκ, ← Real.rpow_add hDpos]; norm_num
  have hκhalf : κ ≤ 1 / 2 := by
    have h120 : 120 ≤ D ^ ((1 : ℝ) / 3) := by linarith
    have : κ * 120 ≤ 1 := by rw [← hκD]; gcongr
    linarith

  set s := Real.log (M * D * n) - 5 * δ with hs
  have hMDn : 0 < M * D * n := by positivity
  have e2 : Real.log (D ^ 2) = 2 * ℓ := by rw [Real.log_pow]; push_cast; ring
  have e4 : Real.log (D ^ 4) = 4 * ℓ := by rw [Real.log_pow]; push_cast; ring
  have hlo : 2 * ℓ ≤ Real.log (M * D * n) := by
    rw [← e2]
    apply Real.log_le_log (by positivity)
    calc D ^ 2 = D * D * 1 := by ring
      _ ≤ M * D * n := by gcongr
  have hhi : Real.log (M * D * n) ≤ 4 * ℓ := by
    rw [← e4]
    apply Real.log_le_log hMDn
    calc M * D * n ≤ D ^ 2 * D * D := by gcongr
      _ = D ^ 4 := by ring
  have hs1 : 1 ≤ s := by linarith
  have hs4 : s ≤ 4 * ℓ := by linarith
  have hs20 : s ≤ 20 * Real.log d := by linarith
  have hκs : κ * s ≤ δ := by
    calc κ * s ≤ κ * (δ * D ^ ((1 : ℝ) / 3)) := mul_le_mul_of_nonneg_left (by linarith) hκpos.le
      _ = δ := by rw [mul_left_comm, hκD, mul_one]

  obtain ⟨g, hg0, ⟨K, hgL⟩, hg2, hgF, hgI, hgW⟩ :=
    hshell (le_of_max_le_left hd) H hH hm s (by linarith) hs20 κ hκpos.le le_rfl

  set I := 2 * Real.exp (s + δ) with hI
  set T := 2 * M * n * (1 - 2 * δ) with hT
  have hIpos : 0 < I := by positivity
  have hTpos : 0 < T := by rw [hT]; exact mul_pos (by positivity) (by linarith)
  have hτ₂T : δ * M ≤ T := by
    calc δ * M ≤ 2 * M * 1 * (1 - 2 * δ) := by nlinarith
      _ ≤ T := by rw [hT]; gcongr; linarith
  have hsel := selection_bound hδ hδ12 hDpos hδD hn1 hnD hMpos (I := I) (T := T) rfl rfl
  obtain ⟨L, hDisc, hZL, hcov, hLG, hL1, hgt, hgt₂⟩ :=
    Mach.select_lattice G act full _ hAvg hd11 g hg0 K hgL hg2 I hIpos hgI hgW
      T (δ * M) hTpos (by positivity) hτ₂T hsel
  let _ := hDisc
  let _ := hZL
  have hδM : 1 ≤ δ * M := by
    have hδ2 : 10 ≤ D * δ ^ 2 := (div_le_iff₀ (by positivity)).mp hδD
    have hδ1 : 10 ≤ D * δ := hδ2.trans (mul_le_mul_of_nonneg_left (by nlinarith) hDpos.le)
    nlinarith
  set β := κ / 2 * √(M / 2) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hnetb : 2 * 9 ^ d * Ft s β ≤ 1 := by
    have hs0 : 0 < s := by linarith
    have hβ2 : β ^ 2 = κ ^ 2 * M / 8 := by
      rw [hβ, mul_pow, div_pow, Real.sq_sqrt (by positivity)]; ring
    have hκ2 : κ ^ 2 = D ^ (-(2 : ℝ) / 3) := by
      rw [hκ, ← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]; norm_num
    have hκM : D ^ ((6 : ℝ) / 5) ≤ κ ^ 2 * M := by
      calc D ^ ((6 : ℝ) / 5) ≤ D ^ ((37 : ℝ) / 30) :=
            Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
        _ = D ^ (-(2 : ℝ) / 3) * D ^ ((19 : ℝ) / 10) := by
            rw [← Real.rpow_add hDpos]; norm_num
        _ ≤ κ ^ 2 * M := by rw [hκ2]; gcongr
    have key : D ^ ((6 : ℝ) / 5) / (128 * ℓ) ≤ β ^ 2 / (4 * s) := by
      have hℓpos : 0 < ℓ := by linarith
      rw [hβ2, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : D ^ ((6 : ℝ) / 5) * (4 * s) ≤ D ^ ((6 : ℝ) / 5) * (16 * ℓ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : D ^ ((6 : ℝ) / 5) * (16 * ℓ) ≤ κ ^ 2 * M * (16 * ℓ) := by gcongr
      linarith
    have hF : Ft s β ≤ 4 * ℓ * Real.exp (-(D ^ ((6 : ℝ) / 5)) / (128 * ℓ)) := by
      calc Ft s β ≤ s * Real.exp (-β ^ 2 / (4 * s)) := Ft_le_exp hs0 hβ0
        _ ≤ 4 * ℓ * Real.exp (-(D ^ ((6 : ℝ) / 5)) / (128 * ℓ)) := by
            apply mul_le_mul hs4 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by linarith)
            rw [neg_div, neg_div]
            exact neg_le_neg key
    calc 2 * 9 ^ d * Ft s β ≤ 2 * 9 ^ d * (4 * ℓ * Real.exp (-(D ^ ((6 : ℝ) / 5)) / (128 * ℓ))) := by
          gcongr
      _ = 2 * 9 ^ d * (4 * ℓ) * Real.exp (-(D ^ ((6 : ℝ) / 5)) / (128 * ℓ)) := by ring
      _ ≤ 1 := hnetD
  have hbudget : T / (2 * n) + δ * M + 2 * 9 ^ d * Ft s β ≤ M := by
    have hne : (n : ℝ) ≠ 0 := by linarith
    have h1 : T / (2 * n) = M * (1 - 2 * δ) := by rw [hT]; field_simp
    rw [h1]
    linarith

  obtain ⟨L', hL'Z, hmin, hcov'⟩ :=
    Mach.machine_core G act hm0 H hH hcomm full hfG hfneg hinj s κ T (δ * M) hs1 hκpos
      hκhalf L hLG hL1 g hgF hgt hgt₂ hbudget
  refine ⟨L', hL'Z, hmin, ?_⟩
  calc ZLattice.covolume L' ≤ Real.exp (-(1 - κ) * (s - 1)) * ZLattice.covolume L := hcov'
    _ = Real.exp (-(1 - κ) * (s - 1)) * (D * vball d) := by rw [hcov]
    _ ≤ Real.exp (1 + 6 * δ - Real.log (M * D * n)) * (D * vball d) := by
        have := Mach.vball_pos d
        gcongr
        have e : -(1 - κ) * (s - 1) = -(s - 1) + κ * s - 1 * κ := by ring
        rw [e]
        linarith
    _ = Real.exp (1 + 6 * δ) * vball d / (M * n) := by
        rw [Real.exp_sub, Real.exp_log hMDn]
        field_simp

end SpherePack
