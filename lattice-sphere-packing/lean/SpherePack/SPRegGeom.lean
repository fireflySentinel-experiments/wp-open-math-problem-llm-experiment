module

public import SpherePack.SPRegGram

@[expose] public section

open Module Matrix Finset
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section
namespace SpherePack
namespace SPRegGeom
open SPRegGram

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → F)

def sub (T : Finset ι) : T → F := fun x => u x

def gd (T : Finset ι) : ℝ := (gram ℝ (sub u T)).det

def IsB (T : Finset ι) : Prop := T.card = finrank ℝ F ∧ ⊤ ≤ Submodule.span ℝ (u '' ↑T)

omit [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Fintype ι] [DecidableEq ι] in
lemma range_sub (T : Finset ι) : Set.range (sub u T) = u '' ↑T := by
  ext y
  simp [sub]

variable {u}

omit [FiniteDimensional ℝ F] [Fintype ι] [DecidableEq ι] in
lemma IsB.li {T : Finset ι} (h : IsB u T) : LinearIndependent ℝ (sub u T) :=
  linearIndependent_of_top_le_span_of_card_eq_finrank (by rw [range_sub]; exact h.2)
    (by rw [Fintype.card_coe]; exact h.1)

variable (u)

omit [Fintype ι] in
omit [FiniteDimensional ℝ F] in
lemma gd_union {A B : Finset ι} (h : Disjoint A B) :
    gd u (A ∪ B) = (gram ℝ (Sum.elim (sub u A) (sub u B))).det := by
  rw [gd, ← det_gram_comp_equiv (sub u (A ∪ B)) (Equiv.Finset.union A B h)]
  congr 2
  funext k
  rcases k with x | x <;> rfl

omit [Fintype ι] in
lemma gd_le {θ : ℝ} (hθ : ∀ x, ‖u x‖ ^ 2 = θ) (T : Finset ι) : gd u T ≤ θ ^ T.card := by
  refine (SPRegGram.hadamard _).trans (le_of_eq ?_)
  simp [sub, hθ, Finset.prod_const]

omit [FiniteDimensional ℝ F] [Fintype ι] in
lemma exists_expansion {T : Finset ι} (hT : ⊤ ≤ Submodule.span ℝ (u '' ↑T)) (y : F) :
    ∃ c : ι → ℝ, y = ∑ z ∈ T, c z • u z := by
  have hy : y ∈ Submodule.span ℝ (u '' ↑T) := hT trivial
  obtain ⟨c, hc⟩ := (Fintype.mem_span_image_iff_exists_fun ℝ).1 hy
  refine ⟨fun z => if h : z ∈ T then c ⟨z, h⟩ else 0, ?_⟩
  rw [← hc, ← Finset.sum_coe_sort T]
  exact Finset.sum_congr rfl fun z _ => by simp

variable {u}

omit [Fintype ι] in
omit [FiniteDimensional ℝ F] in
lemma isB_exchange {T : Finset ι} (hT : IsB u T) {x y : ι} (hx : x ∉ T) (hy : y ∈ T)
    (c : ι → ℝ) (hc : u x = ∑ z ∈ T, c z • u z) (hcy : c y ≠ 0) :
    IsB u (insert x (T.erase y)) := by
  refine ⟨?_, hT.2.trans (span_exchange u T hy c hc hcy)⟩
  rw [Finset.card_insert_of_notMem (fun h => hx (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem hy, ← hT.1]
  have := Finset.card_pos.2 ⟨y, hy⟩
  omega

lemma resid_add' (M : Submodule ℝ F) (y z : F) : resid M (y + z) = resid M y + resid M z := by
  simp only [resid, map_add]; abel

lemma resid_smul' (M : Submodule ℝ F) (c : ℝ) (y : F) : resid M (c • y) = c • resid M y := by
  simp only [resid, map_smul, smul_sub]

lemma resid_of_mem (M : Submodule ℝ F) {y : F} (hy : y ∈ M) : resid M y = 0 := by
  simp only [resid, (Submodule.starProjection_eq_self_iff).2 hy, sub_self]

lemma resid_eq_zero_iff (M : Submodule ℝ F) (y : F) : resid M y = 0 ↔ y ∈ M := by
  refine ⟨fun h => ?_, resid_of_mem M⟩
  have := sub_resid_mem M y
  rwa [h, sub_zero] at this

omit [Fintype ι] in
lemma gd_split (I0 S : Finset ι) (hdisj : Disjoint I0 S) :
    gd u (I0 ∪ S) =
      gd u I0 * (gram ℝ (fun k : S => resid (Submodule.span ℝ (u '' ↑I0)) (u k))).det := by
  rw [gd_union u hdisj, gd]
  refine det_gram_sum_elim _ _ _ (fun k => ?_) (fun i k => ?_)
  · rw [range_sub]; exact sub_resid_mem _ (u k)
  · exact inner_resid _ (u k) _ (Submodule.subset_span ⟨i, i.2, rfl⟩)

omit [Fintype ι] in
lemma gd_insert (T : Finset ι) {x : ι} (hx : x ∉ T) :
    gd u (insert x T) = gd u T * ‖resid (Submodule.span ℝ (u '' ↑T)) (u x)‖ ^ 2 := by
  have h := gd_split (u := u) T {x} (Finset.disjoint_singleton_right.2 hx)
  rw [Finset.union_comm, ← Finset.insert_eq] at h
  rw [h]
  congr 1
  have : Unique ↥({x} : Finset ι) :=
    ⟨⟨⟨x, Finset.mem_singleton_self x⟩⟩, fun a => Subtype.ext (Finset.mem_singleton.1 a.2)⟩
  have hd : ((default : ↥({x} : Finset ι)) : ι) = x :=
    Finset.mem_singleton.1 (default : ↥({x} : Finset ι)).2
  rw [Matrix.det_unique, gram_apply, real_inner_self_eq_norm_sq, hd]

omit [Fintype ι] in
lemma resid_insert (T : Finset ι) (x : ι) (z : F) :
    ‖resid (Submodule.span ℝ (u '' ↑(insert x T))) z‖ ^ 2 =
      ‖resid (Submodule.span ℝ (u '' ↑T)) z‖ ^ 2 -
        ⟪resid (Submodule.span ℝ (u '' ↑T)) (u x), z⟫_ℝ ^ 2 /
          ‖resid (Submodule.span ℝ (u '' ↑T)) (u x)‖ ^ 2 := by
  set M := Submodule.span ℝ (u '' ↑T) with hM
  set N := Submodule.span ℝ (u '' ↑(insert x T)) with hN
  set w := resid M (u x) with hw
  set c := ⟪w, z⟫_ℝ / ‖w‖ ^ 2 with hc
  have hMN : M ≤ N := Submodule.span_mono (Set.image_mono (by simp))
  have hxN : u x ∈ N := Submodule.subset_span ⟨x, by simp, rfl⟩
  have hwN : w ∈ N := by
    have e : w = u x - (u x - w) := by abel
    rw [e]
    exact N.sub_mem hxN (hMN (sub_resid_mem M (u x)))
  have hwz : ⟪resid M z, w⟫_ℝ = ⟪w, z⟫_ℝ := by
    have h0 : ⟪z - resid M z, w⟫_ℝ = 0 := inner_resid M (u x) _ (sub_resid_mem M z)
    rw [inner_sub_left] at h0
    have := real_inner_comm w z
    linarith
  have hww : ⟪w, u x⟫_ℝ = ‖w‖ ^ 2 := by
    have h0 : ⟪u x - w, w⟫_ℝ = 0 := inner_resid M (u x) _ (sub_resid_mem M (u x))
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at h0
    have := real_inner_comm w (u x)
    linarith
  have hcw : c * ‖w‖ ^ 2 = ⟪w, z⟫_ℝ := by
    rcases eq_or_ne w 0 with h0 | h0
    · rw [h0]; simp
    · have : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
      rw [hc]
      field_simp
  have hres : resid N z = resid M z - c • w := by
    have hP : N.starProjection z = (z - resid M z) + c • w := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
        (N.add_mem (hMN (sub_resid_mem M z)) (N.smul_mem c hwN)) fun v hv => ?_
      have e : z - ((z - resid M z) + c • w) = resid M z - c • w := by abel
      rw [e]
      have hle : N ≤ (ℝ ∙ (resid M z - c • w))ᗮ := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨y, hy, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left,
          real_inner_smul_left]
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hy) with rfl | hyT
        · have h1 : ⟪resid M z, u y - w⟫_ℝ = 0 := by
            rw [real_inner_comm]; exact inner_resid M z _ (sub_resid_mem M (u y))
          rw [inner_sub_right] at h1
          rw [hww]
          linarith
        · have hm : u y ∈ M := Submodule.subset_span ⟨y, Finset.mem_coe.2 hyT, rfl⟩
          have h1 : ⟪u y, resid M z⟫_ℝ = 0 := inner_resid M z _ hm
          have h2 : ⟪u y, w⟫_ℝ = 0 := inner_resid M (u x) _ hm
          rw [real_inner_comm] at h1 h2
          rw [h1, h2]
          ring
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hv)
    show z - N.starProjection z = _
    rw [hP]
    abel
  rw [hres, norm_sub_sq_real, real_inner_smul_right, hwz, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  have e1 : c ^ 2 * ‖w‖ ^ 2 = c * ⟪w, z⟫_ℝ := by rw [← hcw]; ring
  have e2 : ⟪w, z⟫_ℝ ^ 2 / ‖w‖ ^ 2 = c * ⟪w, z⟫_ℝ := by rw [hc]; ring
  rw [e1, e2]
  ring

omit [Fintype ι] in
lemma gd_pair (T : Finset ι) {a b : ι} (ha : a ∉ T) (hb : b ∉ T) (hab : a ≠ b) :
    gd u (insert a (insert b T)) = gd u T *
      (‖resid (Submodule.span ℝ (u '' ↑T)) (u a)‖ ^ 2 *
          ‖resid (Submodule.span ℝ (u '' ↑T)) (u b)‖ ^ 2 -
        ⟪resid (Submodule.span ℝ (u '' ↑T)) (u a),
          resid (Submodule.span ℝ (u '' ↑T)) (u b)⟫_ℝ ^ 2) := by
  have ha' : a ∉ insert b T := by simp [hab, ha]
  rw [gd_insert (insert b T) ha', gd_insert T hb, resid_insert T b (u a)]
  set M := Submodule.span ℝ (u '' ↑T)
  set wa := resid M (u a)
  set wb := resid M (u b)
  have hq : ⟪wb, u a⟫_ℝ = ⟪wa, wb⟫_ℝ := by
    have h1 : ⟪u a - wa, wb⟫_ℝ = 0 := inner_resid M (u b) _ (sub_resid_mem M (u a))
    rw [inner_sub_left] at h1
    have := real_inner_comm wb (u a)
    linarith
  rw [hq]
  rcases eq_or_ne wb 0 with h0 | h0
  · rw [h0]; simp
  · have : ‖wb‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
    field_simp

variable (u) in

omit [FiniteDimensional ℝ F] in
lemma exists_isB (hsp : ⊤ ≤ Submodule.span ℝ (Set.range u)) : ∃ I : Finset ι, IsB u I := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ u
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  let I : Finset ι := Finset.univ.image a
  have himg : u '' ↑I = Set.range (u ∘ a) := by
    ext y; simp [I]
  refine ⟨I, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ha, Finset.card_univ]
    have : Submodule.span ℝ (Set.range (u ∘ a)) = ⊤ := by rw [hspan]; exact eq_top_iff.2 hsp
    rw [← finrank_span_eq_card hli, this, finrank_top]
  · rw [himg, hspan]; exact hsp

omit [DecidableEq ι] in
lemma span_of_frame (hframe : ∀ w : F, ∑ x, ⟪u x, w⟫_ℝ ^ 2 = ‖w‖ ^ 2) :
    ⊤ ≤ Submodule.span ℝ (Set.range u) := by
  have : (Submodule.span ℝ (Set.range u))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    have h0 : ∀ x, ⟪u x, w⟫_ℝ = 0 := fun x =>
      (Submodule.mem_orthogonal _ w).1 hw (u x) (Submodule.subset_span ⟨x, rfl⟩)
    have := hframe w
    simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this.symm)
  rw [Submodule.orthogonal_eq_bot_iff] at this
  rw [this]

lemma three_lines {w₁ w₂ w₃ : F} (h₃ : w₃ ∈ Submodule.span ℝ (Set.range ![w₁, w₂])) :
    ‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 ≤ 4 * ⟪w₁, w₂⟫_ℝ ^ 2 ∨ ‖w₃‖ ^ 2 * ‖w₂‖ ^ 2 ≤ 4 * ⟪w₃, w₂⟫_ℝ ^ 2 ∨
      ‖w₃‖ ^ 2 * ‖w₁‖ ^ 2 ≤ 4 * ⟪w₃, w₁⟫_ℝ ^ 2 := by
  rcases eq_or_ne w₁ 0 with h1 | h1
  · left; simp [h1]
  rcases eq_or_ne w₂ 0 with h2 | h2
  · left; simp [h2]
  rcases eq_or_ne w₃ 0 with h3 | h3
  · right; left; simp [h3]
  have n1 : 0 < ‖w₁‖ := norm_pos_iff.2 h1
  have n2 : 0 < ‖w₂‖ := norm_pos_iff.2 h2
  have n3 : 0 < ‖w₃‖ := norm_pos_iff.2 h3
  set K := Submodule.span ℝ (Set.range ![w₁, w₂]) with hK
  have hdim : (finrank ℝ K : ℝ) ≤ 2 := by
    have := finrank_range_le_card (R := ℝ) ![w₁, w₂]
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hm1 : w₁ ∈ K := Submodule.subset_span ⟨0, rfl⟩
  have hm2 : w₂ ∈ K := Submodule.subset_span ⟨1, rfl⟩

  have unit : ∀ w : F, 0 < ‖w‖ → ‖‖w‖⁻¹ • w‖ ^ 2 = 1 := by
    intro w hw
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw.ne', one_pow]
  have cos : ∀ w w' : F, 0 < ‖w‖ → 0 < ‖w'‖ →
      ⟪‖w‖⁻¹ • w, ‖w'‖⁻¹ • w'⟫_ℝ ^ 2 * (‖w‖ ^ 2 * ‖w'‖ ^ 2) = ⟪w, w'⟫_ℝ ^ 2 := by
    intro w w' hw hw'
    rw [real_inner_smul_left, real_inner_smul_right]
    calc (‖w‖⁻¹ * (‖w'‖⁻¹ * ⟪w, w'⟫_ℝ)) ^ 2 * (‖w‖ ^ 2 * ‖w'‖ ^ 2)
        = ⟪w, w'⟫_ℝ ^ 2 * (‖w‖⁻¹ * ‖w‖) ^ 2 * (‖w'‖⁻¹ * ‖w'‖) ^ 2 := by ring
      _ = ⟪w, w'⟫_ℝ ^ 2 := by rw [inv_mul_cancel₀ hw.ne', inv_mul_cancel₀ hw'.ne']; ring
  let e : Fin 3 → F := ![‖w₁‖⁻¹ • w₁, ‖w₂‖⁻¹ • w₂, ‖w₃‖⁻¹ • w₃]
  have he : ∀ s, e s ∈ K := by
    intro s
    fin_cases s
    · exact K.smul_mem _ hm1
    · exact K.smul_mem _ hm2
    · exact K.smul_mem _ h₃
  have u0 : ‖e 0‖ ^ 2 = 1 := unit _ n1
  have u1 : ‖e 1‖ ^ 2 = 1 := unit _ n2
  have u2 : ‖e 2‖ ^ 2 = 1 := unit _ n3
  have d0 : ⟪e 0, e 0⟫_ℝ ^ 2 = 1 := by rw [real_inner_self_eq_norm_sq, u0]; norm_num
  have d1 : ⟪e 1, e 1⟫_ℝ ^ 2 = 1 := by rw [real_inner_self_eq_norm_sq, u1]; norm_num
  have d2 : ⟪e 2, e 2⟫_ℝ ^ 2 = 1 := by rw [real_inner_self_eq_norm_sq, u2]; norm_num
  have c10 : ⟪e 1, e 0⟫_ℝ ^ 2 = ⟪e 0, e 1⟫_ℝ ^ 2 := by rw [real_inner_comm]
  have c02 : ⟪e 0, e 2⟫_ℝ ^ 2 = ⟪e 2, e 0⟫_ℝ ^ 2 := by rw [real_inner_comm]
  have c12 : ⟪e 1, e 2⟫_ℝ ^ 2 = ⟪e 2, e 1⟫_ℝ ^ 2 := by rw [real_inner_comm]
  have hN : ∑ s, ‖e s‖ ^ 2 = 3 := by
    simp only [Fin.sum_univ_three]; rw [u0, u1, u2]; norm_num
  have hS : ∑ s, ∑ t, ⟪e s, e t⟫_ℝ ^ 2 =
      3 + 2 * (⟪e 0, e 1⟫_ℝ ^ 2 + ⟪e 2, e 1⟫_ℝ ^ 2 + ⟪e 2, e 0⟫_ℝ ^ 2) := by
    simp only [Fin.sum_univ_three]; rw [d0, d1, d2, c10, c02, c12]; ring
  have hfp := frame_potential K e he
  rw [hN, hS] at hfp
  have hX : 3 / 4 ≤ ⟪e 0, e 1⟫_ℝ ^ 2 + ⟪e 2, e 1⟫_ℝ ^ 2 + ⟪e 2, e 0⟫_ℝ ^ 2 := by
    have hX0 : 0 ≤ 3 + 2 * (⟪e 0, e 1⟫_ℝ ^ 2 + ⟪e 2, e 1⟫_ℝ ^ 2 + ⟪e 2, e 0⟫_ℝ ^ 2) := by
      positivity
    nlinarith [mul_le_mul_of_nonneg_right hdim hX0]
  have tr : ∀ w w' : F, 0 < ‖w‖ → 0 < ‖w'‖ → 1 / 4 ≤ ⟪‖w‖⁻¹ • w, ‖w'‖⁻¹ • w'⟫_ℝ ^ 2 →
      ‖w‖ ^ 2 * ‖w'‖ ^ 2 ≤ 4 * ⟪w, w'⟫_ℝ ^ 2 := by
    intro w w' hw hw' h
    have h1 := cos w w' hw hw'
    have h2 : 0 ≤ ‖w‖ ^ 2 * ‖w'‖ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h h2]
  by_cases k1 : 1 / 4 ≤ ⟪e 0, e 1⟫_ℝ ^ 2
  · exact Or.inl (tr w₁ w₂ n1 n2 k1)
  by_cases k2 : 1 / 4 ≤ ⟪e 2, e 1⟫_ℝ ^ 2
  · exact Or.inr (Or.inl (tr w₃ w₂ n3 n2 k2))
  have k3 : 1 / 4 ≤ ⟪e 2, e 0⟫_ℝ ^ 2 := by linarith
  exact Or.inr (Or.inr (tr w₃ w₁ n3 n1 k3))

theorem lemma1a_core {θ γ : ℝ} (hθ : ∀ x, ‖u x‖ ^ 2 = θ) (hθpos : 0 < θ)
    (hγ : ∀ T, IsB u T → γ ≤ gd u T) (hsp : ⊤ ≤ Submodule.span ℝ (Set.range u))
    (hneg : ∀ x y, ⟪u x, u y⟫_ℝ ≠ -θ) (hno : ¬ ∃ w : F, ∀ x, ⟪u x, w⟫_ℝ = 1) :
    γ ≤ 3 / 4 * θ ^ finrank ℝ F := by
  obtain ⟨I, hI⟩ := exists_isB u hsp
  by_cases h : ∃ x, x ∉ I ∧ ∃ c : ι → ℝ, u x = ∑ z ∈ I, c z • u z ∧
      ∃ y1 ∈ I, ∃ y2 ∈ I, y1 ≠ y2 ∧ c y1 ≠ 0 ∧ c y2 ≠ 0
  · obtain ⟨x, hxI, c, hc, y1, hy1, y2, hy2, hne, hc1, hc2⟩ := h
    have hy2' : y2 ∈ I.erase y1 := Finset.mem_erase.2 ⟨hne.symm, hy2⟩
    have hy1' : y1 ∈ I.erase y2 := Finset.mem_erase.2 ⟨hne, hy1⟩

    obtain ⟨I0, hI0⟩ : ∃ I0, I0 = (I.erase y1).erase y2 := ⟨_, rfl⟩
    have hI0' : I0 = (I.erase y2).erase y1 := by rw [hI0]; exact Finset.erase_right_comm
    have h1 : y1 ∉ I0 := by rw [hI0']; exact Finset.notMem_erase y1 _
    have h2 : y2 ∉ I0 := by rw [hI0]; exact Finset.notMem_erase y2 _
    have hx : x ∉ I0 := by
      rw [hI0]; exact fun h => hxI (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    have hx1 : x ≠ y1 := fun h => hxI (h ▸ hy1)
    have hx2 : x ≠ y2 := fun h => hxI (h ▸ hy2)
    have e2 : insert y2 I0 = I.erase y1 := by rw [hI0]; exact Finset.insert_erase hy2'
    have e1 : insert y1 I0 = I.erase y2 := by rw [hI0']; exact Finset.insert_erase hy1'

    have hB12 : IsB u (insert y1 (insert y2 I0)) := by rw [e2, Finset.insert_erase hy1]; exact hI
    have hB32 : IsB u (insert x (insert y2 I0)) := by
      rw [e2]; exact isB_exchange hI hxI hy1 c hc hc1
    have hB31 : IsB u (insert x (insert y1 I0)) := by
      rw [e1]; exact isB_exchange hI hxI hy2 c hc hc2
    have hy12 : y1 ∉ insert y2 I0 := by simp [hne, h1]
    have hcard : I0.card + 2 = finrank ℝ F := by
      rw [← hB12.1, Finset.card_insert_of_notMem hy12, Finset.card_insert_of_notMem h2]

    obtain ⟨Z, hZ⟩ : ∃ Z, Z = Submodule.span ℝ (u '' ↑I0) := ⟨_, rfl⟩
    have hw3 : resid Z (u x) = c y1 • resid Z (u y1) + c y2 • resid Z (u y2) := by
      have s1 : c y1 • u y1 + ∑ z ∈ I.erase y1, c z • u z = ∑ z ∈ I, c z • u z :=
        Finset.add_sum_erase I (fun z => c z • u z) hy1
      have s2 : c y2 • u y2 + ∑ z ∈ I0, c z • u z = ∑ z ∈ I.erase y1, c z • u z := by
        rw [hI0]; exact Finset.add_sum_erase (I.erase y1) (fun z => c z • u z) hy2'
      have hmem : ∑ z ∈ I0, c z • u z ∈ Z := by
        rw [hZ]
        exact Submodule.sum_mem _ fun z hz =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, hz, rfl⟩)
      rw [hc, ← s1, ← s2, resid_add', resid_add', resid_of_mem Z hmem, resid_smul', resid_smul',
        add_zero]
    have hspan : resid Z (u x) ∈
        Submodule.span ℝ (Set.range ![resid Z (u y1), resid Z (u y2)]) := by
      rw [hw3]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

    have hres : ∀ y, ‖resid Z (u y)‖ ^ 2 ≤ θ := fun y =>
      (norm_resid_sq_le Z (u y)).trans (hθ y).le
    have hgd0 : 0 ≤ gd u I0 := det_gram_nonneg _
    have hgdI0 : gd u I0 ≤ θ ^ I0.card := gd_le u hθ I0
    have fin : ∀ a b, a ∉ I0 → b ∉ I0 → a ≠ b → IsB u (insert a (insert b I0)) →
        ‖resid Z (u a)‖ ^ 2 * ‖resid Z (u b)‖ ^ 2 ≤ 4 * ⟪resid Z (u a), resid Z (u b)⟫_ℝ ^ 2 →
        γ ≤ 3 / 4 * θ ^ finrank ℝ F := by
      intro a b ha hb hab hB hang
      have hg : gd u (insert a (insert b I0)) = gd u I0 *
          (‖resid Z (u a)‖ ^ 2 * ‖resid Z (u b)‖ ^ 2 - ⟪resid Z (u a), resid Z (u b)⟫_ℝ ^ 2) := by
        rw [hZ]; exact gd_pair I0 ha hb hab
      have hprod : ‖resid Z (u a)‖ ^ 2 * ‖resid Z (u b)‖ ^ 2 ≤ θ * θ :=
        mul_le_mul (hres a) (hres b) (sq_nonneg _) hθpos.le
      have hcd : ‖resid Z (u a)‖ ^ 2 * ‖resid Z (u b)‖ ^ 2 - ⟪resid Z (u a), resid Z (u b)⟫_ℝ ^ 2 ≤
          3 / 4 * (θ * θ) := by linarith
      calc γ ≤ gd u (insert a (insert b I0)) := hγ _ hB
        _ = _ := hg
        _ ≤ gd u I0 * (3 / 4 * (θ * θ)) := mul_le_mul_of_nonneg_left hcd hgd0
        _ ≤ θ ^ I0.card * (3 / 4 * (θ * θ)) :=
            mul_le_mul_of_nonneg_right hgdI0 (by positivity)
        _ = 3 / 4 * θ ^ finrank ℝ F := by rw [← hcard, pow_add]; ring
    rcases three_lines hspan with h | h | h
    · exact fin y1 y2 h1 h2 hne hB12 h
    · exact fin x y2 hx h2 hx2 hB32 h
    · exact fin x y1 hx h1 hx1 hB31 h
  · push Not at h
    exfalso
    apply hno

    let φ : F →ₗ[ℝ] (I → ℝ) :=
      { toFun := fun w y => ⟪u y, w⟫_ℝ
        map_add' := fun w w' => by funext y; simp [inner_add_right]
        map_smul' := fun c w => by funext y; simp [real_inner_smul_right] }
    have hinj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro w hw
      rw [LinearMap.mem_ker] at hw
      rw [Submodule.mem_bot]
      have hle : Submodule.span ℝ (u '' ↑I) ≤ (ℝ ∙ w)ᗮ := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨y, hy, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
        exact congrFun hw ⟨y, hy⟩
      have := Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle (hI.2 (Submodule.mem_top (x := w))))
      exact inner_self_eq_zero.1 this
    have hsurj : Function.Surjective φ := by
      refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hI.1]
    obtain ⟨w, hw⟩ := hsurj (fun _ => 1)
    have hwI : ∀ y ∈ I, ⟪u y, w⟫_ℝ = 1 := fun y hy => congrFun hw ⟨y, hy⟩
    refine ⟨w, fun x => ?_⟩
    by_cases hxI : x ∈ I
    · exact hwI x hxI
    obtain ⟨c, hc⟩ := exists_expansion u hI.2 (u x)
    have hone := h x hxI c hc

    obtain ⟨y, hy, hcy⟩ : ∃ y ∈ I, c y ≠ 0 := by
      by_contra hall
      push Not at hall
      have : u x = 0 := by
        rw [hc]
        exact Finset.sum_eq_zero fun z hz => by rw [hall z hz, zero_smul]
      have := hθ x
      rw [‹u x = 0›, norm_zero] at this
      linarith [hθpos]
    have hux : u x = c y • u y := by
      rw [hc]
      refine Finset.sum_eq_single_of_mem y hy fun z hz hzy => ?_
      have := hone y hy z hz (fun h => hzy h.symm) hcy
      rw [this, zero_smul]
    have hc2 : c y ^ 2 = 1 := by
      have h1 := hθ x
      rw [hux, norm_smul, mul_pow, hθ y, Real.norm_eq_abs, sq_abs] at h1
      have : (c y ^ 2 - 1) * θ = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hθpos.ne'
    have hc2' : c y * c y = 1 := by rw [← sq]; exact hc2
    rcases mul_self_eq_one_iff.1 hc2' with h1 | h1
    · rw [hux, h1, one_smul]; exact hwI y hy
    · exfalso
      apply hneg x y
      rw [hux, h1, neg_one_smul, inner_neg_left, real_inner_self_eq_norm_sq, hθ y]

def chosen (ch : ℕ → ι) (i : ℕ) : Finset ι := (range i).image ch

variable (u) in

def spanC (ch : ℕ → ι) (i : ℕ) : Submodule ℝ F := Submodule.span ℝ (u '' ↑(chosen ch i))

variable (u) in

def prj (ch : ℕ → ι) (i : ℕ) (y : ι) : ℝ := ‖u y - resid (spanC u ch i) (u y)‖ ^ 2

variable (u) in

def rho (ch : ℕ → ι) (i : ℕ) (y : ι) : ℝ := ‖resid (spanC u ch i) (u y)‖ ^ 2

variable (u) in

def Greedy (ch : ℕ → ι) (k : ℕ) : Prop :=
  ∀ i < k, u (ch i) ∉ spanC u ch i ∧ ∀ y, u y ∉ spanC u ch i → prj u ch i y ≤ prj u ch i (ch i)

omit [Fintype ι] in
lemma chosen_succ (ch : ℕ → ι) (i : ℕ) : chosen ch (i + 1) = insert (ch i) (chosen ch i) := by
  rw [chosen, chosen, Finset.range_add_one, Finset.image_insert]

omit [Fintype ι] in
lemma chosen_congr {ch ch' : ℕ → ι} {i : ℕ} (h : ∀ j < i, ch j = ch' j) :
    chosen ch i = chosen ch' i :=
  Finset.image_congr fun j hj => h j (Finset.mem_range.1 hj)

omit [FiniteDimensional ℝ F] [Fintype ι] in
lemma mem_spanC {ch : ℕ → ι} {i : ℕ} {y : ι} (hy : y ∈ chosen ch i) : u y ∈ spanC u ch i :=
  Submodule.subset_span ⟨y, hy, rfl⟩

lemma exists_greedy (hsp : ⊤ ≤ Submodule.span ℝ (Set.range u)) (x₀ : ι) :
    ∀ k ≤ finrank ℝ F, ∃ ch : ℕ → ι, Greedy u ch k := by
  classical
  intro k
  induction k with
  | zero => intro _; exact ⟨fun _ => x₀, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨ch, hch⟩ := ih (by omega)

    have hout : ∃ y, u y ∉ spanC u ch k := by
      by_contra hall
      push Not at hall
      have htop : spanC u ch k = ⊤ := by
        refine eq_top_iff.2 (hsp.trans (Submodule.span_le.2 ?_))
        rintro _ ⟨y, rfl⟩
        exact hall y
      have hle : finrank ℝ (spanC u ch k) ≤ k := by
        have h1 := finrank_span_finset_le_card (R := ℝ) ((chosen ch k).image u)
        rw [Finset.coe_image] at h1
        refine h1.trans (Finset.card_image_le.trans (Finset.card_image_le.trans ?_))
        simp
      rw [htop, finrank_top] at hle
      omega
    obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun y => u y ∉ spanC u ch k) (prj u ch k)
      (by obtain ⟨y, hy⟩ := hout; exact ⟨y, by simpa using hy⟩)
    refine ⟨Function.update ch k x, fun i hi => ?_⟩
    have hsp' : ∀ j ≤ k, spanC u (Function.update ch k x) j = spanC u ch j := by
      intro j hj
      have : chosen (Function.update ch k x) j = chosen ch j :=
        chosen_congr fun l hl => Function.update_of_ne (by omega) _ _
      simp only [spanC, this]
    have hprj : ∀ j ≤ k, ∀ y, prj u (Function.update ch k x) j y = prj u ch j y := by
      intro j hj y
      simp only [prj, hsp' j hj]
    by_cases hik : i < k
    · rw [Function.update_of_ne (by omega), hsp' i hik.le]
      simp only [hprj i hik.le]
      exact hch i hik
    · have hik' : i = k := by omega
      rw [hik', Function.update_self, hsp' k le_rfl]
      simp only [hprj k le_rfl]
      exact ⟨(Finset.mem_filter.1 hx).2, fun y hy => hmax y (by simpa using hy)⟩

section Greedy

variable {ch : ℕ → ι} {k : ℕ}

omit [Fintype ι] in
lemma Greedy.notMem (hG : Greedy u ch k) {i : ℕ} (hi : i < k) : ch i ∉ chosen ch i :=
  fun h => (hG i hi).1 (mem_spanC h)

omit [Fintype ι] in
lemma Greedy.card (hG : Greedy u ch k) : ∀ i ≤ k, (chosen ch i).card = i := by
  intro i
  induction i with
  | zero => intro _; simp [chosen]
  | succ i ih =>
    intro hi
    rw [chosen_succ, Finset.card_insert_of_notMem (hG.notMem (by omega)), ih (by omega)]

omit [Fintype ι] in
lemma Greedy.gd_eq (hG : Greedy u ch k) :
    ∀ i ≤ k, gd u (chosen ch i) = ∏ j ∈ range i, rho u ch j (ch j) := by
  intro i
  induction i with
  | zero =>
    intro _
    have : IsEmpty ↥(chosen ch 0) := ⟨fun a => by simpa [chosen] using a.2⟩
    rw [gd, Matrix.det_isEmpty, Finset.range_zero, Finset.prod_empty]
  | succ i ih =>
    intro hi
    rw [chosen_succ, gd_insert _ (hG.notMem (by omega)), ih (by omega), Finset.prod_range_succ]
    rfl

omit [Fintype ι] in
lemma Greedy.isB (hG : Greedy u ch (finrank ℝ F)) : IsB u (chosen ch (finrank ℝ F)) := by
  have hcard := hG.card (finrank ℝ F) le_rfl
  refine ⟨hcard, ?_⟩
  have hpos : 0 < gd u (chosen ch (finrank ℝ F)) := by
    rw [hG.gd_eq _ le_rfl]
    refine Finset.prod_pos fun j hj => ?_
    have hne : resid (spanC u ch j) (u (ch j)) ≠ 0 := fun h =>
      (hG j (Finset.mem_range.1 hj)).1 ((resid_eq_zero_iff _ _).1 h)
    exact pow_pos (norm_pos_iff.2 hne) 2
  have hli : LinearIndependent ℝ (sub u (chosen ch (finrank ℝ F))) :=
    (det_gram_ne_zero_iff_linearIndependent).1 hpos.ne'
  have hfin := finrank_span_eq_card hli
  rw [range_sub, Fintype.card_coe, hcard] at hfin
  exact (Submodule.eq_top_of_finrank_eq hfin).ge

end Greedy

omit [Fintype ι] [DecidableEq ι] in
lemma step_bound {θ : ℝ} (hθ : ∀ x, ‖u x‖ ^ 2 = θ) (hθpos : 0 < θ)
    (hcorr : ∀ x y, x ≠ y → |⟪u x, u y⟫_ℝ| ≤ θ / 2) (M : Submodule ℝ F) {x y : ι} (hxy : x ≠ y)
    (hpx : ‖u x - resid M (u x)‖ ^ 2 < θ / 10)
    (hpy : ‖u y - resid M (u y)‖ ^ 2 ≤ ‖u x - resid M (u x)‖ ^ 2) :
    ⟪resid M (u x), u y⟫_ℝ ^ 2 ≤ 2 * θ / 5 * ‖resid M (u x)‖ ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s, s = ‖u x - resid M (u x)‖ ^ 2 := ⟨_, rfl⟩
  have hw : ‖resid M (u x)‖ ^ 2 = θ - s := by
    have := norm_sq_eq_resid M (u x)
    rw [hθ x] at this
    linarith
  have hsplit : ⟪resid M (u x), u y⟫_ℝ =
      ⟪u x, u y⟫_ℝ - ⟪u x - resid M (u x), u y - resid M (u y)⟫_ℝ := by
    have h0 : ⟪u x - resid M (u x), resid M (u y)⟫_ℝ = 0 :=
      inner_resid M (u y) _ (sub_resid_mem M (u x))
    have e1 : ⟪u x - resid M (u x), u y⟫_ℝ =
        ⟪u x - resid M (u x), u y - resid M (u y)⟫_ℝ := by
      rw [inner_sub_right (u x - resid M (u x)) (u y) (resid M (u y)), h0, sub_zero]
    rw [← e1, inner_sub_left, sub_sub_cancel]
  have hA := abs_le.1 (hcorr x y hxy)
  have hB : |⟪u x - resid M (u x), u y - resid M (u y)⟫_ℝ| ≤ s := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    nlinarith [sq_nonneg (‖u x - resid M (u x)‖ - ‖u y - resid M (u y)‖),
      norm_nonneg (u x - resid M (u x)), norm_nonneg (u y - resid M (u y))]
  have hB' := abs_le.1 hB
  have hs0 : 0 ≤ s := by rw [hs]; exact sq_nonneg _
  rw [← hs] at hpx
  rw [hw, hsplit]
  have hsq : (⟪u x, u y⟫_ℝ - ⟪u x - resid M (u x), u y - resid M (u y)⟫_ℝ) ^ 2 ≤
      (θ / 2 + s) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  nlinarith [mul_nonneg hs0 (sub_nonneg.2 hpx.le), mul_nonneg hθpos.le (sub_nonneg.2 hpx.le)]

lemma sum_outside_le {θ : ℝ} (hθ : 0 ≤ θ) (r : ℕ) (d : ℕ → ℝ) (p : ℕ → Prop) [DecidablePred p]
    (hd : ∀ i, 0 ≤ d i)
    (hlast : ∀ i < r, ¬ p i → 0 < d i → d i ≤ 2 * θ / 5 ∧ ∑ j ∈ range i, d j < θ / 10) :
    ∑ i ∈ (range r).filter (fun i => ¬ p i), d i ≤ θ / 2 := by
  obtain ⟨K, hK⟩ : ∃ K, K = (range r).filter (fun i => ¬ p i ∧ 0 < d i) := ⟨_, rfl⟩
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · have : ∑ i ∈ (range r).filter (fun i => ¬ p i), d i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      obtain ⟨hir, hip⟩ := Finset.mem_filter.1 hi
      refine le_antisymm (not_lt.1 fun hpos => ?_) (hd i)
      have hiK : i ∈ K := by rw [hK]; exact Finset.mem_filter.2 ⟨hir, hip, hpos⟩
      rw [hK0] at hiK
      exact Finset.notMem_empty i hiK
    linarith
  · obtain ⟨m, hm⟩ : ∃ m, m = K.max' hKne := ⟨_, rfl⟩
    have hmK : m ∈ K := by rw [hm]; exact K.max'_mem hKne
    rw [hK, Finset.mem_filter] at hmK
    obtain ⟨hmr, hmp, hmpos⟩ := hmK
    obtain ⟨hdm, hsm⟩ := hlast m (Finset.mem_range.1 hmr) hmp hmpos
    have hzero : ∀ i ∈ (range r).filter (fun i => ¬ p i), ¬ i ≤ m → d i = 0 := by
      intro i hi him
      obtain ⟨hir, hip⟩ := Finset.mem_filter.1 hi
      refine le_antisymm (not_lt.1 fun hpos => him ?_) (hd i)
      have hiK : i ∈ K := by rw [hK]; exact Finset.mem_filter.2 ⟨hir, hip, hpos⟩
      rw [hm]
      exact K.le_max' i hiK
    have hsplit : ∑ i ∈ ((range r).filter (fun i => ¬ p i)).filter (fun i => i ≤ m), d i +
        ∑ i ∈ ((range r).filter (fun i => ¬ p i)).filter (fun i => ¬ i ≤ m), d i =
        ∑ i ∈ (range r).filter (fun i => ¬ p i), d i :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have h2 : ∑ i ∈ ((range r).filter (fun i => ¬ p i)).filter (fun i => ¬ i ≤ m), d i = 0 :=
      Finset.sum_eq_zero fun i hi => hzero i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2
    have h3 : ∑ i ∈ ((range r).filter (fun i => ¬ p i)).filter (fun i => i ≤ m), d i ≤
        ∑ i ∈ range (m + 1), d i := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hd i
      intro i hi
      rw [Finset.mem_range]
      have := (Finset.mem_filter.1 hi).2
      omega
    rw [Finset.sum_range_succ] at h3
    linarith

theorem lemma1b_core {θ γ : ℝ} (hθ : ∀ x, ‖u x‖ ^ 2 = θ) (hθpos : 0 < θ)
    (hγ : ∀ T, IsB u T → γ ≤ gd u T) (hframe : ∀ w : F, ∑ x, ⟪u x, w⟫_ℝ ^ 2 = ‖w‖ ^ 2)
    (hcorr : ∀ x y, x ≠ y → |⟪u x, u y⟫_ℝ| ≤ θ / 2) (hn : 2 * finrank ℝ F ≤ Fintype.card ι)
    (hr : 1 ≤ finrank ℝ F) :
    γ ≤ θ ^ finrank ℝ F * Real.exp (-(finrank ℝ F : ℝ) / 40) := by
  classical
  have hsp := span_of_frame hframe
  obtain ⟨x₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨ch, hG⟩ := exists_greedy hsp x₀ (finrank ℝ F) le_rfl
  have hB := hG.isB
  set r := finrank ℝ F with hr_def

  have hρθ : ∀ i y, rho u ch i y + prj u ch i y = θ := fun i y => by
    rw [← hθ y]; exact (norm_sq_eq_resid _ _).symm
  have hρnn : ∀ i y, 0 ≤ rho u ch i y := fun i y => sq_nonneg _
  have hρ0 : ∀ y, rho u ch 0 y = θ := by
    intro y
    have h0 : spanC u ch 0 = ⊥ := by simp [spanC, chosen]
    have hm : u y - resid (spanC u ch 0) (u y) = 0 := by
      have h := sub_resid_mem (spanC u ch 0) (u y)
      rw [h0] at h ⊢
      rwa [Submodule.mem_bot] at h
    have := hρθ 0 y
    rw [prj, hm, norm_zero] at this
    linarith
  have hρr : ∀ y, rho u ch r y = 0 := by
    intro y
    have htop : spanC u ch r = ⊤ := top_le_iff.1 hB.2
    rw [rho, htop, resid_of_mem ⊤ Submodule.mem_top]
    simp
  have hρpos : ∀ i < r, 0 < rho u ch i (ch i) := by
    intro i hi
    have hne : resid (spanC u ch i) (u (ch i)) ≠ 0 := fun h =>
      (hG i hi).1 ((resid_eq_zero_iff _ _).1 h)
    exact pow_pos (norm_pos_iff.2 hne) 2
  have hstep : ∀ i y, rho u ch i y - rho u ch (i + 1) y =
      ⟪resid (spanC u ch i) (u (ch i)), u y⟫_ℝ ^ 2 / rho u ch i (ch i) := by
    intro i y
    have h := resid_insert (u := u) (chosen ch i) (ch i) (u y)
    rw [← chosen_succ] at h
    simp only [rho, spanC]
    rw [h]
    ring
  have hdnn : ∀ i y, 0 ≤ rho u ch i y - rho u ch (i + 1) y := fun i y => by
    rw [hstep]; exact div_nonneg (sq_nonneg _) (hρnn _ _)

  have hdsum : ∀ i < r, ∑ y, (rho u ch i y - rho u ch (i + 1) y) = 1 := by
    intro i hi
    simp only [hstep]
    rw [← Finset.sum_div]
    have : ∑ y, ⟪resid (spanC u ch i) (u (ch i)), u y⟫_ℝ ^ 2 = rho u ch i (ch i) := by
      rw [rho, ← hframe]
      exact Finset.sum_congr rfl fun y _ => by rw [real_inner_comm]
    rw [this, div_self (hρpos i hi).ne']
  have htel : ∀ m y, ∑ i ∈ range m, (rho u ch i y - rho u ch (i + 1) y) = θ - rho u ch m y := by
    intro m y
    induction m with
    | zero => simp [hρ0]
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring

  have hθn : θ * Fintype.card ι = r := by
    have h1 : ∑ y : ι, ∑ i ∈ range r, (rho u ch i y - rho u ch (i + 1) y) =
        θ * Fintype.card ι := by
      simp only [htel, hρr, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    have h2 : ∑ i ∈ range r, ∑ y : ι, (rho u ch i y - rho u ch (i + 1) y) = r := by
      rw [Finset.sum_congr rfl fun i hi => hdsum i (Finset.mem_range.1 hi)]
      simp
    rw [← h1, Finset.sum_comm, h2]

  obtain ⟨J, hJ⟩ : ∃ J, J = (range r).filter (fun i => θ / 10 ≤ prj u ch i (ch i)) := ⟨_, rfl⟩

  have hhalf : ∀ y, y ∉ chosen ch r →
      θ / 2 ≤ ∑ i ∈ J, (rho u ch i y - rho u ch (i + 1) y) := by
    intro y hy
    have hout : ∑ i ∈ (range r).filter (fun i => ¬ θ / 10 ≤ prj u ch i (ch i)),
        (rho u ch i y - rho u ch (i + 1) y) ≤ θ / 2 := by
      refine sum_outside_le hθpos.le r (fun i => rho u ch i y - rho u ch (i + 1) y)
        (fun i => θ / 10 ≤ prj u ch i (ch i)) (fun i => hdnn i y) fun i hi hiJ hpos => ?_

      have hρy : 0 < rho u ch i y := by linarith [hρnn (i + 1) y]
      have hyout : u y ∉ spanC u ch i := fun h => by
        have : rho u ch i y = 0 := by rw [rho, resid_of_mem _ h]; simp
        linarith
      have hgr := (hG i hi).2 y hyout
      have hyc : ch i ≠ y := fun h =>
        hy (h ▸ Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩)
      push Not at hiJ
      refine ⟨?_, ?_⟩
      · rw [hstep, div_le_iff₀ (hρpos i hi)]
        exact step_bound hθ hθpos hcorr (spanC u ch i) hyc hiJ hgr
      · rw [htel]
        linarith [hρθ i y]
    have hsplit : ∑ i ∈ J, (rho u ch i y - rho u ch (i + 1) y) +
        ∑ i ∈ (range r).filter (fun i => ¬ θ / 10 ≤ prj u ch i (ch i)),
          (rho u ch i y - rho u ch (i + 1) y) =
        ∑ i ∈ range r, (rho u ch i y - rho u ch (i + 1) y) := by
      rw [hJ]; exact Finset.sum_filter_add_sum_filter_not _ _ _
    rw [htel, hρr] at hsplit
    linarith

  have hJcard : (r : ℝ) / 4 ≤ J.card := by
    have hU : (((chosen ch r)ᶜ).card : ℝ) = Fintype.card ι - r := by
      rw [Finset.card_compl, hG.card r le_rfl, Nat.cast_sub (by omega)]
    have h1 := Finset.card_nsmul_le_sum (chosen ch r)ᶜ
      (fun y => ∑ i ∈ J, (rho u ch i y - rho u ch (i + 1) y)) (θ / 2)
      (fun y hy => hhalf y (Finset.mem_compl.1 hy))
    rw [nsmul_eq_mul, hU] at h1
    have h2 : ∑ y ∈ (chosen ch r)ᶜ, ∑ i ∈ J, (rho u ch i y - rho u ch (i + 1) y) ≤ J.card := by
      calc _ ≤ ∑ y, ∑ i ∈ J, (rho u ch i y - rho u ch (i + 1) y) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun y _ _ => Finset.sum_nonneg fun i _ => hdnn i y
        _ = ∑ i ∈ J, ∑ y, (rho u ch i y - rho u ch (i + 1) y) := Finset.sum_comm
        _ = J.card := by
            rw [Finset.sum_congr rfl fun i hi => hdsum i (Finset.mem_range.1 (by
              rw [hJ] at hi; exact (Finset.mem_filter.1 hi).1))]
            simp
    have hn' : (2 : ℝ) * r ≤ Fintype.card ι := by exact_mod_cast hn
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have hn0 : (0 : ℝ) < Fintype.card ι := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    have hθhalf : θ ≤ 1 / 2 := by
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_right hc hn0
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hθhalf hr0]

  have hlin : ∀ i, rho u ch i (ch i) ≤ θ * Real.exp (-(prj u ch i (ch i) / θ)) := by
    intro i
    have h := Real.add_one_le_exp (-(prj u ch i (ch i) / θ))
    have h2 := hρθ i (ch i)
    have h3 : θ * (prj u ch i (ch i) / θ) = prj u ch i (ch i) := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h hθpos.le]
  have hsumJ : (J.card : ℝ) / 10 ≤ ∑ i ∈ range r, prj u ch i (ch i) / θ := by
    calc (J.card : ℝ) / 10 = ∑ _i ∈ J, (1 / 10 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ J, prj u ch i (ch i) / θ := Finset.sum_le_sum fun i hi => by
          rw [hJ] at hi
          have := (Finset.mem_filter.1 hi).2
          rw [le_div_iff₀ hθpos]
          linarith
      _ ≤ ∑ i ∈ range r, prj u ch i (ch i) / θ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (by rw [hJ]; exact Finset.filter_subset _ _)
            fun i _ _ => div_nonneg (sq_nonneg _) hθpos.le
  calc γ ≤ gd u (chosen ch r) := hγ _ hB
    _ = ∏ i ∈ range r, rho u ch i (ch i) := hG.gd_eq r le_rfl
    _ ≤ ∏ i ∈ range r, (θ * Real.exp (-(prj u ch i (ch i) / θ))) :=
        Finset.prod_le_prod₀ (fun i _ => hρnn i (ch i)) (fun i _ => hlin i)
    _ = θ ^ r * Real.exp (∑ i ∈ range r, -(prj u ch i (ch i) / θ)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Real.exp_sum]
    _ ≤ θ ^ r * Real.exp (-(r : ℝ) / 40) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (pow_nonneg hθpos.le _)
        rw [Finset.sum_neg_distrib]
        linarith

end SPRegGeom
end SpherePack



