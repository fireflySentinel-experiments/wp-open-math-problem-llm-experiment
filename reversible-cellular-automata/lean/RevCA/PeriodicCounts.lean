module

public import RevCA.StripCount
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Set.Card

@[expose] public section

namespace RevCA

def torusFix {A : Type*} (S : Set (Config2 A)) (m n : ℕ) : Set (Config2 A) :=
  { c | c ∈ S ∧ shift2 ((m : ℤ), 0) c = c ∧ shift2 (0, (n : ℤ)) c = c }

lemma periodic_modFin {α : Type*} (f : ℤ → α) (p : ℕ) (hp : 0 < p)
    (h : Function.Periodic f (p : ℤ)) (z : ℤ) : f z = f ((modFin p hp z).val : ℤ) := by
  have h0 : (0 : ℤ) ≤ z % (p : ℤ) := Int.emod_nonneg z (by omega)
  have hv : ((modFin p hp z).val : ℤ) = z % (p : ℤ) := Int.toNat_of_nonneg h0
  have hz : z = z % (p : ℤ) + (z / (p : ℤ)) * (p : ℤ) := by
    rw [mul_comm]
    exact (Int.emod_add_mul_ediv z p).symm
  rw [hv]
  conv_lhs => rw [hz]
  exact h.int_mul (z / (p : ℤ)) _

def cyclicSucc (n : ℕ) (hn : 0 < n) (k : Fin n) : Fin n :=
  ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩

lemma modFin_add_one (n : ℕ) (hn : 0 < n) (z : ℤ) :
    modFin n hn (z + 1) = cyclicSucc n hn (modFin n hn z) := by
  rw [← modFin_add_modFin n hn z 1,
    show (((modFin n hn z).val : ℤ) + 1) = (((modFin n hn z).val + 1 : ℕ) : ℤ) by push_cast; ring,
    modFin_nat]
  rfl

lemma modFin_val (n : ℕ) (hn : 0 < n) (k : Fin n) : modFin n hn (k.val : ℤ) = k := by
  rw [modFin_nat]
  ext
  exact Nat.mod_eq_of_lt k.isLt

lemma periodic_val_add_one {α : Type*} (f : ℤ → α) (p : ℕ) (hp : 0 < p)
    (h : Function.Periodic f (p : ℤ)) (k : Fin p) :
    f ((k.val : ℤ) + 1) = f ((cyclicSucc p hp k).val : ℤ) := by
  rw [periodic_modFin f p hp h, modFin_add_one, modFin_val]

noncomputable def ZMat (n : ℕ) : Matrix (Fin n → Fin 4) (Fin n → Fin 4) ℕ :=
  Matrix.of (ZCount n)

lemma trace_ZMat {n : ℕ} (hn : 0 < n) : Matrix.trace (ZMat n) = lambdaVal ^ n := by
  simpa [Matrix.trace, Matrix.diag, ZMat] using sum_ZCount_diag hn

lemma ZMat_mul_self {n : ℕ} (hn : 0 < n) : ZMat n * ZMat n = lambdaVal ^ n • ZMat n := by
  ext s t
  simp only [Matrix.mul_apply, ZMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun w _ => ZCount_rank_one hn s w t, ← Finset.mul_sum,
    sum_ZCount_diag hn, mul_comm]

lemma ZMat_pow_succ {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ZMat n ^ (k + 1) = (lambdaVal ^ n) ^ k • ZMat n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Matrix.smul_mul, ZMat_mul_self hn, smul_smul, ← pow_succ]

lemma trace_ZMat_pow {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Matrix.trace (ZMat n ^ m) = lambdaVal ^ (m * n) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [ZMat_pow_succ hn, Matrix.trace_smul, trace_ZMat hn, smul_eq_mul, ← pow_mul, ← pow_add]
  congr 1
  ring

lemma matProdFin_const {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [Semiring R]
    (M : Matrix V V R) (k : ℕ) : matProdFin (fun _ : Fin k => M) = M ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, matProdFin, ih]

abbrev TorusData (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :=
  Σ w : Fin m → Fin n → Fin 4, ∀ i : Fin m, Σ p : Fin n → Fin 4, ∀ j : Fin n,
    Fin (MMat (w i j) (w (cyclicSucc m hm i) j) (p j) (p (cyclicSucc n hn j)))

lemma card_torusData {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Fintype.card (TorusData m n hm hn) = lambdaVal ^ (m * n) := by
  have h1 : ∀ w : Fin m → Fin n → Fin 4,
      (∏ i : Fin m, ∑ p : Fin n → Fin 4, ∏ j : Fin n,
        MMat (w i j) (w (cyclicSucc m hm i) j) (p j) (p (cyclicSucc n hn j))) =
      ∏ i : Fin m, ZMat n (w i) (w (cyclicSucc m hm i)) := by
    intro w
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (trace_matProdFin_eq_closed_walks hn _).symm
  simp only [TorusData, Fintype.card_sigma, Fintype.card_pi, Fintype.card_fin, h1]
  rw [← trace_ZMat_pow hm hn, ← matProdFin_const, trace_matProdFin_eq_closed_walks hm]
  rfl

variable {m n : ℕ} {hm : 0 < m} {hn : 0 < n}

lemma torusFix_periodic_fst {A : Type*} {S : Set (Config2 A)} {c : Config2 A}
    (hc : c ∈ torusFix S m n) (y : ℤ) : Function.Periodic (fun x => c (x, y)) (m : ℤ) := by
  intro x
  simpa [shift2] using congr_fun hc.2.1 (x, y)

lemma torusFix_periodic_snd {A : Type*} {S : Set (Config2 A)} {c : Config2 A}
    (hc : c ∈ torusFix S m n) (x : ℤ) : Function.Periodic (fun y => c (x, y)) (n : ℤ) := by
  intro y
  simpa [shift2] using congr_fun hc.2.2 (x, y)

lemma torusFix_reduce {A : Type*} {S : Set (Config2 A)} {c : Config2 A}
    (hc : c ∈ torusFix S m n) (hm : 0 < m) (hn : 0 < n) (x y : ℤ) :
    c (x, y) = c (((modFin m hm x).val : ℤ), ((modFin n hn y).val : ℤ)) :=
  (periodic_modFin (fun x => c (x, y)) m hm (torusFix_periodic_fst hc y) x).trans
    (periodic_modFin (fun y => c (((modFin m hm x).val : ℤ), y)) n hn
      (torusFix_periodic_snd hc _) y)

lemma torusFix_X_lt {c : Config2 SymX} (hc : c ∈ torusFix ShiftX m n) (i : Fin m) (j : Fin n) :
    (c ((i.val : ℤ), (j.val : ℤ))).2.2.val <
      MMat (c ((i.val : ℤ), (j.val : ℤ))).1
        (c (((cyclicSucc m hm i).val : ℤ), (j.val : ℤ))).1
        (c ((i.val : ℤ), (j.val : ℤ))).2.1
        (c ((i.val : ℤ), ((cyclicSucc n hn j).val : ℤ))).2.1 := by
  have h := hc.1 (i.val : ℤ) (j.val : ℤ)
  have h1 : c ((i.val : ℤ) + 1, (j.val : ℤ)) = c (((cyclicSucc m hm i).val : ℤ), (j.val : ℤ)) :=
    periodic_val_add_one (fun x => c (x, (j.val : ℤ))) m hm (torusFix_periodic_fst hc _) i
  have h2 : c ((i.val : ℤ), (j.val : ℤ) + 1) = c ((i.val : ℤ), ((cyclicSucc n hn j).val : ℤ)) :=
    periodic_val_add_one (fun y => c ((i.val : ℤ), y)) n hn (torusFix_periodic_snd hc _) j
  rwa [h1, h2] at h

noncomputable def torusDecode (d : TorusData m n hm hn) : Config2 SymX :=
  fun q => (d.1 (modFin m hm q.1) (modFin n hn q.2),
    (d.2 (modFin m hm q.1)).1 (modFin n hn q.2),
    Fin.castLE (MMat_le_MMax _ _ _ _) ((d.2 (modFin m hm q.1)).2 (modFin n hn q.2)))

lemma torusData_congr (d : TorusData m n hm hn) {i i' : Fin m} (h : i = i') {j j' : Fin n}
    (h' : j = j') :
    (d.2 i).1 j = (d.2 i').1 j' ∧ ((d.2 i).2 j).val = ((d.2 i').2 j').val := by
  subst h h'
  exact ⟨rfl, rfl⟩

lemma torusDecode_congr (d : TorusData m n hm hn) {x x' y y' : ℤ}
    (h : modFin m hm x = modFin m hm x') (h' : modFin n hn y = modFin n hn y') :
    torusDecode d (x, y) = torusDecode d (x', y') := by
  refine Prod.ext (by simp only [torusDecode, h, h']) (Prod.ext ?_ (Fin.ext ?_))
  · exact (torusData_congr d h h').1
  · exact (torusData_congr d h h').2

lemma torusDecode_mem (d : TorusData m n hm hn) : torusDecode d ∈ torusFix ShiftX m n := by
  refine ⟨fun x y => ?_, ?_, ?_⟩
  · simp only [torusDecode, Fin.val_castLE, modFin_add_one]
    exact ((d.2 (modFin m hm x)).2 (modFin n hn y)).isLt
  · funext ⟨x, y⟩
    have h : modFin m hm (x + (m : ℤ)) = modFin m hm x := by
      rw [← modFin_add_mul m hm x 1, mul_one]
    exact torusDecode_congr d h (by rw [add_zero])
  · funext ⟨x, y⟩
    have h : modFin n hn (y + (n : ℤ)) = modFin n hn y := by
      rw [← modFin_add_mul n hn y 1, mul_one]
    exact torusDecode_congr d (by rw [add_zero]) h

noncomputable def torusEncode (c : torusFix ShiftX m n) : TorusData m n hm hn :=
  ⟨fun i j => (c.1 ((i.val : ℤ), (j.val : ℤ))).1, fun i =>
    ⟨fun j => (c.1 ((i.val : ℤ), (j.val : ℤ))).2.1, fun j =>
      ⟨(c.1 ((i.val : ℤ), (j.val : ℤ))).2.2.val, torusFix_X_lt c.2 i j⟩⟩⟩

lemma torusData_ext (d e : TorusData m n hm hn) (h1 : ∀ i j, d.1 i j = e.1 i j)
    (h2 : ∀ i j, (d.2 i).1 j = (e.2 i).1 j)
    (h3 : ∀ i j, ((d.2 i).2 j).val = ((e.2 i).2 j).val) : d = e := by
  obtain ⟨w, f⟩ := d
  obtain ⟨w', g⟩ := e
  obtain rfl : w = w' := funext fun i => funext (h1 i)
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  change f i = g i
  have h2i := h2 i
  have h3i := h3 i
  dsimp only at h2i h3i
  revert h2i h3i
  generalize f i = a
  generalize g i = b
  intro h2i h3i
  obtain ⟨p, k⟩ := a
  obtain ⟨p', k'⟩ := b
  obtain rfl : p = p' := funext h2i
  exact Sigma.ext rfl (heq_of_eq (funext fun j => Fin.ext (h3i j)))

noncomputable def torusEquiv (hm : 0 < m) (hn : 0 < n) :
    torusFix ShiftX m n ≃ TorusData m n hm hn where
  toFun := torusEncode
  invFun d := ⟨torusDecode d, torusDecode_mem d⟩
  left_inv c := by
    refine Subtype.ext (funext fun q => ?_)
    obtain ⟨x, y⟩ := q
    rw [torusFix_reduce c.2 hm hn x y]
    rfl
  right_inv d := by
    refine torusData_ext _ _ (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
    · simp only [torusEncode, torusDecode, modFin_val]
    · exact (torusData_congr d (modFin_val m hm i) (modFin_val n hn j)).1
    · exact (torusData_congr d (modFin_val m hm i) (modFin_val n hn j)).2

lemma ncard_torusFix_X (hm : 0 < m) (hn : 0 < n) :
    (torusFix ShiftX m n).ncard = lambdaVal ^ (m * n) := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (torusEquiv hm hn), Nat.card_eq_fintype_card,
    card_torusData]

def reflectConfig (c : Config2 SymX) : Config2 SymX :=
  fun q => ((c (-q.1, q.2)).1, (c (-q.1 - 1, q.2)).2)

lemma reflectConfig_reflectConfig (c : Config2 SymX) : reflectConfig (reflectConfig c) = c := by
  funext ⟨x, y⟩
  have h1 : - -x = x := neg_neg x
  have h2 : -(-x - 1) - 1 = x := by ring
  simp only [reflectConfig, h1, h2]

lemma reflectConfig_periodic {S T : Set (Config2 SymX)} {c : Config2 SymX}
    (hc : c ∈ torusFix S m n) (h : reflectConfig c ∈ T) : reflectConfig c ∈ torusFix T m n := by
  refine ⟨h, ?_, ?_⟩
  · funext ⟨x, y⟩
    have h1 : c (-(x + (m : ℤ)), y) = c (-x, y) := by
      rw [neg_add, ← sub_eq_add_neg]
      exact (torusFix_periodic_fst hc y).sub_eq (-x)
    have h2 : c (-(x + (m : ℤ)) - 1, y) = c (-x - 1, y) := by
      rw [show -(x + (m : ℤ)) - 1 = -x - 1 - (m : ℤ) by ring]
      exact (torusFix_periodic_fst hc y).sub_eq (-x - 1)
    simp only [shift2, reflectConfig, add_zero, h1, h2]
  · funext ⟨x, y⟩
    have h1 : ∀ z : ℤ, c (z, y + (n : ℤ)) = c (z, y) := fun z => torusFix_periodic_snd hc z y
    simp only [shift2, reflectConfig, add_zero, h1]

lemma reflectConfig_X {c : Config2 SymX} (hc : c ∈ ShiftX) : reflectConfig c ∈ ShiftY := by
  intro x y
  have h := hc (-x - 1) y
  rw [show -x - 1 + 1 = -x by ring] at h
  simp only [reflectConfig]
  rw [show -(x + 1) = -x - 1 by ring]
  exact h

lemma reflectConfig_Y {c : Config2 SymX} (hc : c ∈ ShiftY) : reflectConfig c ∈ ShiftX := by
  intro x y
  have h := hc (-x - 1) y
  rw [show -x - 1 + 1 = -x by ring] at h
  simp only [reflectConfig]
  rw [show -(x + 1) = -x - 1 by ring]
  exact h

def reflectEquiv (m n : ℕ) : torusFix ShiftY m n ≃ torusFix ShiftX m n where
  toFun c := ⟨reflectConfig c.1, reflectConfig_periodic c.2 (reflectConfig_Y c.2.1)⟩
  invFun c := ⟨reflectConfig c.1, reflectConfig_periodic c.2 (reflectConfig_X c.2.1)⟩
  left_inv c := Subtype.ext (reflectConfig_reflectConfig c.1)
  right_inv c := Subtype.ext (reflectConfig_reflectConfig c.1)

lemma ncard_torusFix_Y (hm : 0 < m) (hn : 0 < n) :
    (torusFix ShiftY m n).ncard = lambdaVal ^ (m * n) := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (reflectEquiv m n), Nat.card_coe_set_eq,
    ncard_torusFix_X hm hn]

lemma one_lt_lambdaVal : 1 < lambdaVal := by
  have h1 : 1 ≤ HMat 0 0 := by
    rw [HMat, Matrix.sum_apply]
    exact le_trans (MMat_pos 0 0 0 0)
      (Finset.single_le_sum (f := fun s => MMat s s 0 0) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ 0))
  have h2 : 1 ≤ HMat 1 1 := by
    rw [HMat, Matrix.sum_apply]
    exact le_trans (MMat_pos 0 0 1 1)
      (Finset.single_le_sum (f := fun s => MMat s s 1 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ 0))
  have h3 : HMat 0 0 + HMat 1 1 ≤ lambdaVal := by
    unfold lambdaVal Matrix.trace
    rw [Fin.sum_univ_four]
    simp only [Matrix.diag_apply]
    omega
  omega

end RevCA
