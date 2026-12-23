module

public import SpherePack.Blocks

@[expose] public section

open Filter Topology
noncomputable section
namespace SpherePack.Blocks

def normalFactor (n p : ℕ) : ℝ := ((p : ℝ) ^ n - p) / ((p : ℝ) ^ n - 1)

theorem normalFactor_bounds {n p : ℕ} (hn : 2 ≤ n) (hp : 1 < p) :
    1 - (p : ℝ)⁻¹ ≤ normalFactor n p ∧ normalFactor n p ≤ 1 := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hd := sub_pos.mpr (one_lt_pow₀ hp' (show n ≠ 0 by omega))
  have h2 : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ n := pow_le_pow_right₀ hp'.le hn
  unfold normalFactor
  rw [le_div_iff₀ hd, div_le_iff₀ hd]
  constructor
  · field_simp
    linarith
  · linarith

theorem tendsto_normalFactor {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (normalFactor n) atTop (𝓝 1) := by
  have h : Tendsto (fun p : ℕ => 1 - (p : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_sub 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    ((eventually_gt_atTop 1).mono fun _ hp => (normalFactor_bounds hn hp).1)
    ((eventually_gt_atTop 1).mono fun _ hp => (normalFactor_bounds hn hp).2)

theorem normal_count_exact {n p : ℕ} [Fact p.Prime] (x : Fin n → ZMod p) (hx : x ≠ 0) :
    ((Finset.univ.filter (fun y : {y : Fin n → ZMod p // y ≠ 0} => ∑ k, y.1 k * x k = 0)).card : ℝ) =
      Fintype.card {y : Fin n → ZMod p // y ≠ 0} * (normalFactor n p * (p : ℝ)⁻¹) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  change x k ≠ 0 at hk
  let φ : (Fin n → ZMod p) →+ ZMod p :=
    { toFun := fun y => ∑ j, y j * x j
      map_zero' := by simp
      map_add' := fun _ _ => by simp [add_mul, Finset.sum_add_distrib] }
  have hφ : Function.Surjective φ := by
    intro c
    refine ⟨Pi.single k (c / x k), ?_⟩
    change ∑ j, (Pi.single k (c / x k) : Fin n → ZMod p) j * x j = c
    rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zero_mul]
    · simp
  let K := Finset.univ.filter (fun y : Fin n → ZMod p => φ y = 0)
  have hcard := AddSubgroup.card_mul_index φ.ker
  have hK : Nat.card φ.ker = K.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun y => by simp [K, AddMonoidHom.mem_ker]))
  rw [hK, AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective _ hφ,
    AddSubgroup.card_top, Nat.card_zmod, Nat.card_fun, Nat.card_zmod, Nat.card_fin] at hcard
  have h0K : (0 : Fin n → ZMod p) ∈ K := by simp [K]
  have hsub : ((Finset.univ.filter
      (fun y : {y : Fin n → ZMod p // y ≠ 0} => ∑ j, y.1 j * x j = 0)).map
      (Function.Embedding.subtype _)) = K.erase 0 := by
    ext y
    simp only [Finset.mem_map, Function.Embedding.subtype_apply, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_erase, K]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.2, hz⟩
    · rintro ⟨hy, hy'⟩
      exact ⟨⟨y, hy⟩, hy', rfl⟩
  have hAll : Fintype.card {y : Fin n → ZMod p // y ≠ 0} = p ^ n - 1 := by
    rw [Fintype.card_subtype_compl (fun y : Fin n → ZMod p => y = 0), Fintype.card_subtype_eq,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hd : (p : ℝ) ^ n - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hp (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)))).ne'
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hcard' : (K.card : ℝ) * p = (p : ℝ) ^ n := by exact_mod_cast hcard
  have hn : 1 ≤ p ^ n := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  rw [← Finset.card_map, hsub, Finset.card_erase_of_mem h0K, hAll,
    Nat.cast_sub (Finset.card_pos.mpr ⟨0, h0K⟩), Nat.cast_sub hn, Nat.cast_pow, Nat.cast_one,
    normalFactor, ← mul_assoc, mul_div_cancel₀ _ hd, ← hcard']
  field_simp

end SpherePack.Blocks
