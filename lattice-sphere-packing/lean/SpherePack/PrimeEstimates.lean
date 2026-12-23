module

public import SpherePack.PrimesX
public import SpherePack.PrimesX6Aux12
public import SpherePack.EntXBasic
public import SpherePack.MainXAux

@[expose] public section

open Finset Real Filter

noncomputable section
namespace SpherePack.X.PX

open PrimesXAux PrimesX6Aux.PXc

theorem input_eventually (eps : ℝ) (he : 0 < eps) :
    ∀ᶠ d : ℕ in atTop, ∀ P : PX, P.Good d → P.eps = eps → P.CX = 1 → Inp P 1 eps 0 0 := by
  filter_upwards [MainXAux.tendsto_loglog_nat.eventually
    (eventually_HBig (Real.log 1 + Real.log (1 / eps) + 20) 0 0),
    MainXAux.tendsto_log_nat.eventually (eventually_gt_atTop 1)] with d hH hT
  intro P hG heps hCX
  have g := goodFacts hG
  have hT1 : 1 < P.T := by rw [g.hT]; exact hT
  have hHB : HBig (Real.log 1 + Real.log (1 / eps) + 20) 0 0 P.H := by
    rw [H, g.hT]
    exact hH
  have hXw : 0 < P.Xw := by
    have hH0 : 0 < P.H := by linarith [hHB.big]
    have hlH : 0 < Real.log P.H := by linarith [hHB.logH1]
    unfold Xw
    rw [hCX]
    positivity
  obtain ⟨hp1, hp2, hL1, hL2⟩ := g.hp ⟨0, g.hn⟩
  have h1 := Real.log_le_log hXw hp1
  have h2 := Real.log_le_log (hXw.trans_le hp1) hp2
  rw [Real.log_mul (by norm_num) hXw.ne'] at h2
  unfold Lj at hL1 hL2
  exact
    { T1 := hT1, CX1 := g.hCX, CX2 := hCX.le, e0 := he, eps0 := heps.ge,
      eps1 := g.heps1, Lw1 := by linarith, Lw2 := by linarith, H := hHB, n1 := g.hn,
      pw := g.hp, kf := g.hk, sum1 := g.hsum1, sum2 := g.hsum2 }

variable {P : PX} {eps : ℝ}

theorem E_pow_bound (h : Inp P 1 eps 0 0) (m : ℕ)
    (hpow : 2 * (P.L + 1) ^ (m + 1) ≤ Real.exp (0.27 * P.L)) :
    P.E * P.L ^ m ≤ P.K := by
  have hL := h.L0
  have hE := (PrimesX6Aux.PXc.E_bounds hL.le h.w1 h.w0.le).2
  calc
    _ ≤ (2 * Real.exp (0.06 * P.L) * (P.L + 1)) * (P.L + 1) ^ m := by
      gcongr
      linarith
    _ = Real.exp (0.06 * P.L) * (2 * (P.L + 1) ^ (m + 1)) := by ring
    _ ≤ Real.exp (0.06 * P.L) * Real.exp (0.27 * P.L) := by gcongr
    _ ≤ Real.exp (0.33 * P.H) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [h.L_bounds.2, h.Hbig])
    _ ≤ P.K := h.K_ge_exp

theorem relative_k (h : Inp P 1 eps 0 0) (hE : P.E ≤ P.K) (j : Fin P.c.n) :
    |(P.c.k j : ℝ) / P.K - 1| ≤ 2 / P.L := by
  have hK := h.K_pos
  have hL := h.L0
  have hk := (h.k_K j).2
  have h1 := (h.kL j).1
  unfold D at h1
  have h2 : (P.c.k j : ℝ) * P.Lj j ≤ (P.c.k j : ℝ) * (P.L + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [(h.pw j).2.2.2, h.w1]) (Nat.cast_nonneg _)
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one hK).mpr hk))]
  field_simp
  nlinarith

theorem relative_n {d : ℕ} (hg : P.Good d) (h : Inp P 1 eps 0 0) (hE : P.E * P.L ^ 3 ≤ P.K) :
    |(P.c.n : ℝ) / (xstar * P.B0 ^ 2) - 1| ≤ 1 / P.L ^ 3 := by
  have hL := h.L0
  have hL1 : 1 ≤ P.L := by linarith [h.L4000]
  have hK := h.K_pos
  have hD : 0 < P.D := mul_pos hK hL
  have hE0 := h.rechyp.E0
  have hEK := h.E_le
  have hKD : P.K ≤ P.D := le_mul_of_one_le_right hK.le hL1
  have ht : P.T / P.D = xstar ^ 3 * P.K ^ 2 := by
    rw [h.T_K, D]
    field_simp
  have hx := PrimesXAux.xstar_pos
  have hx' : xstar * P.B0 ^ 2 = xstar ^ 3 * P.K ^ 2 := by
    unfold K
    field_simp
  have hq : 0 < xstar ^ 3 * P.K ^ 2 := by positivity
  obtain ⟨hlo, hhi⟩ := PrimesX6Aux.PXc.n_bounds (goodFacts hg) hD hL (by linarith) h.w1 h.w0
  have hu := n_upper_aux _ _ _ (P.L ^ 3) _ _ (one_le_pow₀ hL1) hD hE0 (hE.trans hKD) hhi ht hq.le
  have hlow : 11 * P.L ^ 3 ≤ xstar ^ 3 * P.K ^ 2 := by
    have hK' : 10000 ≤ P.K := by linarith [h.K_ge_H, h.Hbig]
    have h1 := mul_le_mul_of_nonneg_right EntXAux.xstar_cube_bounds.1 (sq_nonneg P.K)
    nlinarith [h.rechyp.KL3]
  rw [ht] at hlo
  rw [hx', abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hq]
    have hi : 11 ≤ xstar ^ 3 * P.K ^ 2 / P.L ^ 3 := (le_div_iff₀ (by positivity)).mpr hlow
    rw [add_mul, neg_mul, one_mul, one_div, inv_mul_eq_div]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hq]
    linarith

theorem log_U_le (h : Inp P 1 eps 0 0) (hE : P.E ≤ P.K) : Real.log P.U ≤ 32 * P.K := by
  have hU : (0 : ℝ) < P.U := by exact_mod_cast h.regU.U1
  rw [Real.log_le_iff_le_exp hU]
  unfold U
  push_cast
  have hT := h.T_eq
  have hK := h.K_pos
  set x := P.T ^ (8 : ℕ) * Real.exp (4 * P.E) with hx
  have hx1 : 1 ≤ x := by
    rw [hx]
    have hT1 : 1 ≤ P.T ^ (8 : ℕ) := one_le_pow₀ h.T1.le
    have : 1 ≤ Real.exp (4 * P.E) := Real.one_le_exp (by linarith [h.E_ge])
    nlinarith
  have hc : (⌈x⌉₊ : ℝ) ≤ 2 * x := by have := Nat.ceil_lt_add_one (by linarith : 0 ≤ x); linarith
  have hl : (lcmUpTo ⌈P.K⌉₊ : ℝ) ≤ Real.exp (5.4 * (P.K + 1)) := by
    rw [← Real.exp_log (show (0 : ℝ) < lcmUpTo ⌈P.K⌉₊ by exact_mod_cast lcmUpTo_pos _)]
    apply Real.exp_le_exp.mpr
    have h1 := log_lcmUpTo_le ⌈P.K⌉₊
    have h2 := (Nat.ceil_lt_add_one hK.le).le
    nlinarith
  have hxe : x = Real.exp (8 * P.H + 4 * P.E) := by
    rw [hx, hT, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have hl0 : (0 : ℝ) ≤ lcmUpTo ⌈P.K⌉₊ := by positivity
  calc
    _ ≤ 2 * x * Real.exp (5.4 * (P.K + 1)) := by gcongr
    _ = Real.exp (Real.log 2 + (8 * P.H + 4 * P.E) + 5.4 * (P.K + 1)) := by
      rw [hxe, Real.exp_add (_ + _) (5.4 * _), Real.exp_add (Real.log 2), Real.exp_log (by norm_num)]
    _ ≤ Real.exp (32 * P.K) := by
      exact Real.exp_le_exp.mpr (by linarith [h.K_ge_H, h.Hbig, Real.log_two_lt_d9])

def PrimeBounds (P : PX) (d : ℕ) : Prop :=
  P.T = Real.log d ∧ P.CX = 1 ∧ |P.L - Real.log P.Xw| ≤ 16 ∧
  1 ≤ P.c.n ∧ (∀ j, (P.c.p j).Prime) ∧ Function.Injective P.c.p ∧
  (∀ j, P.Dh ∣ P.c.k j ∧ P.L ≤ P.Lj j ∧ P.Lj j ≤ P.L + P.w ∧
    P.D - P.E ≤ Real.log (P.Aj j) ∧ Real.log (P.Aj j) ≤ P.c.k j * P.Lj j ∧
    (P.c.k j : ℝ) * P.Lj j ≤ P.D ∧ 16 ≤ P.c.k j ∧
    (P.c.k j : ℝ) ≤ (P.c.p j : ℝ) ^ ((2 : ℝ) / 3) ∧ P.hstar ≤ Real.log (P.c.k j)) ∧
  P.T - 11 * P.D ≤ Real.log P.c.M ∧ Real.log P.c.M ≤ P.T - 10 * P.D ∧
  ∃ r : ℝ, |r| ≤ 1 / P.L ^ 3 ∧ (P.c.n : ℝ) = xstar * P.B0 ^ 2 * (1 + r)

theorem prime_bounds {d : ℕ} (hg : P.Good d) (h : Inp P 1 eps 0 0) (hE : P.E * P.L ^ 3 ≤ P.K) :
    P.PrimeBounds d := by
  refine ⟨hg.1, le_antisymm h.CX2 h.CX1, ?_, h.n1, P.c.prime, P.c.inj, ?_, ?_, ?_,
    ⟨_, relative_n hg h hE, ?_⟩⟩
  · rw [abs_le]
    constructor <;> linarith [h.Lw1, h.w1, h.Lw2, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)]
  · intro j
    refine ⟨⟨_, h.kf j⟩, (h.pw j).2.2.1, (h.pw j).2.2.2, h.regU.Alow j, ?_, (h.kL j).2,
      ?_, h.k_le_p j, ?_⟩
    · rw [Real.log_le_iff_le_exp (by linarith [h.regU.A1 j]), ← Inp.pk_eq]
      unfold Aj
      linarith
    · have h0 := h.k0_le j
      norm_num at h0
      exact_mod_cast h0
    · linarith [h.logk j, Nat.cast_nonneg (α := ℝ) P.hstar]
  · rw [log_M]
    exact h.sum1
  · rw [log_M]
    exact h.sum2
  · have hx := PrimesXAux.xstar_pos
    have hB : 0 < P.B0 := by
      have hT : 0 < P.T := by linarith [h.T1]
      have hL := h.L0
      unfold B0
      positivity
    field_simp
    ring

open Asymptotics

def PrimeParameters (A : ℕ → PX) : Prop :=
  Tendsto (fun d => (A d).L) atTop atTop ∧
  (∀ᶠ d in atTop, (A d).PrimeBounds d) ∧
  (∀ η : ℝ, 0 < η → ∀ᶠ d in atTop, ∀ j, |((A d).c.k j : ℝ) / (A d).K - 1| ≤ η) ∧
  ∀ a : ℝ, 0 < a → (fun d => (A d).E) =o[atTop] (fun d => (A d).K / (A d).L ^ a)

theorem choose_primes (eps : ℝ) (he : 0 < eps) (he1 : eps ≤ 1 / 16) :
    ∃ A : ℕ → PX, PrimeParameters A ∧
      ∀ᶠ d in atTop, (A d).Good d ∧ (A d).eps = eps ∧ (A d).CX = 1 ∧
        Inp (A d) 1 eps 0 0 ∧ (A d).E ≤ (A d).K := by
  obtain ⟨d₀, h⟩ := exists_good eps he he1
  have hA : ∀ d : ℕ, ∃ P : PX, d₀ ≤ d → P.eps = eps ∧ P.CX = 1 ∧ P.Good d := by
    intro d
    by_cases hd : d₀ ≤ d
    · obtain ⟨P, hP⟩ := h d hd
      exact ⟨P, fun _ => hP⟩
    · obtain ⟨P, _⟩ := h d₀ le_rfl
      exact ⟨P, fun hd' => (hd hd').elim⟩
  choose A hA using hA
  have hI : ∀ᶠ d in atTop, (A d).Good d ∧ (A d).eps = eps ∧ (A d).CX = 1 ∧
      Inp (A d) 1 eps 0 0 := by
    filter_upwards [eventually_ge_atTop d₀, input_eventually eps he] with d hd hi
    obtain ⟨heps, hcx, hg⟩ := hA d hd
    exact ⟨hg, heps, hcx, hi _ hg heps hcx⟩
  have hL : Tendsto (fun d => (A d).L) atTop atTop := by
    refine tendsto_atTop.2 (fun x => ?_)
    filter_upwards [hI, MainXAux.tendsto_loglog_nat.eventually_ge_atTop (2 * (|x| + 1))]
      with d hi hb
    have hh := hi.2.2.2.L_bounds.1
    rw [H, hi.1.1] at hh
    change 2 * (|x| + 1) ≤ Real.log (Real.log d) at hb
    linarith [le_abs_self x, abs_nonneg x]
  have hEL (m : ℕ) : ∀ᶠ d in atTop, (A d).E * (A d).L ^ m ≤ (A d).K := by
    filter_upwards [hI, hL.eventually (EntXAux.ev_poly_exp 0.27 2 (by norm_num) (m + 1))]
      with d hi hp
    exact E_pow_bound hi.2.2.2 m hp
  have hE : ∀ᶠ d in atTop, (A d).E ≤ (A d).K := by simpa using hEL 0
  refine ⟨A, ⟨hL, ?_, ?_, ?_⟩, ?_⟩
  · filter_upwards [hI, hEL 3] with d hi h3
    exact prime_bounds hi.1 hi.2.2.2 h3
  · intro η hη
    filter_upwards [hI, hE, hL.eventually_ge_atTop (2 / η)] with d hi hE' hl
    intro j
    apply (relative_k hi.2.2.2 hE' j).trans
    exact (div_le_iff₀ hi.2.2.2.L0).mpr (by linarith [(div_le_iff₀ hη).mp hl])
  · intro a _
    rw [isLittleO_iff]
    intro c hc
    filter_upwards [hI, hEL (⌈a⌉₊ + 1), hL.eventually_ge_atTop (1 / c)] with d hi he' hl
    have h := hi.2.2.2
    have hL0 := h.L0
    have hK := h.K_pos
    have hE0 := h.rechyp.E0
    have hpow : (A d).L ^ a ≤ (A d).L ^ ⌈a⌉₊ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [h.L4000]) (Nat.le_ceil a)
    have hcl := (div_le_iff₀ hc).mp hl
    simp only [Real.norm_eq_abs, abs_of_nonneg hE0,
      abs_of_pos (show 0 < (A d).K / (A d).L ^ a by positivity)]
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc
      _ ≤ (A d).E * (A d).L ^ ⌈a⌉₊ := by gcongr
      _ ≤ (A d).E * (A d).L ^ ⌈a⌉₊ * ((A d).L * c) :=
        le_mul_of_one_le_right (by positivity) hcl
      _ = c * ((A d).E * (A d).L ^ (⌈a⌉₊ + 1)) := by ring
      _ ≤ c * (A d).K := by gcongr
  · filter_upwards [hI, hE] with d hi he'
    exact ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, he'⟩

theorem lemma_primes : ∃ A : ℕ → PX, PrimeParameters A := by
  obtain ⟨A, hA, _⟩ := choose_primes (1 / 16) (by norm_num) le_rfl
  exact ⟨A, hA⟩

end SpherePack.X.PX
