module

public import CFree.Closure

@[expose] public section

namespace CherlinShelah

open SimpleGraph CFree

variable {C : List FinGraph} {n d : ℕ}

lemma compatibleOver_of_closureIso {V W : Type} [Countable V] [Countable W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : Avoids C G) (hH : Avoids C H) (a : Fin n ↪ V) (b : Fin n ↪ W)
    (h : ∀ d, ClosureIso C d G a H b) : CompatibleOver C G a H b := by
  classical
  let T : LeveledTree :=
    { Node := fun d => {φ : G.induce (closureSet C G a d) ≃g H.induce (closureSet C H b d) //
        IsClosureMap C d G a H b φ}
      parent := fun {d} φ =>
        ⟨(exists_restrict (Nat.le_succ d) φ.1 φ.2).choose,
          (exists_restrict (Nat.le_succ d) φ.1 φ.2).choose_spec.1⟩ }
  have hfin : ∀ d, Finite (T.Node d) := fun d => by
    have : Finite (G.induce (closureSet C G a d) ≃g H.induce (closureSet C H b d)) :=
      Finite.of_injective (fun φ => φ.toEquiv) RelIso.toEquiv_injective
    exact inferInstanceAs (Finite {φ : G.induce (closureSet C G a d) ≃g
      H.induce (closureSet C H b d) // IsClosureMap C d G a H b φ})
  have hne : ∀ d, Nonempty (T.Node d) := fun d => by
    obtain ⟨φ, hφ⟩ := closureIso_iff.mp (h d)
    exact ⟨⟨φ, hφ⟩⟩
  obtain ⟨br⟩ := LeveledTree.konig_inverse_limit T hne
  have step : ∀ d (x : closureSet C G a d),
      ((br.1 (d + 1)).1 ⟨x.1, closureSet_mono a (Nat.le_succ d) x.2⟩).1 =
        ((br.1 d).1 x).1 := by
    intro d x
    have h1 := (exists_restrict (Nat.le_succ d) (br.1 (d + 1)).1
      (br.1 (d + 1)).2).choose_spec.2 x
    have h2 : (exists_restrict (Nat.le_succ d) (br.1 (d + 1)).1 (br.1 (d + 1)).2).choose =
        (br.1 d).1 := congrArg Subtype.val (br.2 d)
    rw [h2] at h1
    exact h1.symm
  have coh : ∀ d d' (hd : d ≤ d') (x : V) (hx : x ∈ closureSet C G a d),
      ((br.1 d').1 ⟨x, closureSet_mono a hd hx⟩).1 = ((br.1 d).1 ⟨x, hx⟩).1 := by
    intro d d' hd x hx
    induction d', hd using Nat.le_induction with
    | base => rfl
    | succ d' hd ih => exact (step d' ⟨x, closureSet_mono a hd hx⟩).trans ih
  let X : Set V := {x | ∃ d, x ∈ closureSet C G a d}
  let Y : Set W := {y | ∃ d, y ∈ closureSet C H b d}
  let f : X → Y := fun x =>
    ⟨((br.1 x.2.choose).1 ⟨x.1, x.2.choose_spec⟩).1, x.2.choose, Subtype.coe_prop _⟩
  have f_eq : ∀ (x : X) d (hx : x.1 ∈ closureSet C G a d),
      (f x).1 = ((br.1 d).1 ⟨x.1, hx⟩).1 := by
    intro x d hx
    exact (coh _ (max x.2.choose d) (le_max_left _ _) _ x.2.choose_spec).symm.trans
      (coh d (max x.2.choose d) (le_max_right _ _) _ hx)
  have f_bij : Function.Bijective f := by
    constructor
    · intro x x' hxx
      obtain ⟨d, hd⟩ := x.2
      obtain ⟨d', hd'⟩ := x'.2
      have h1 := closureSet_mono (C := C) (G := G) a (le_max_left d d') hd
      have h2 := closureSet_mono (C := C) (G := G) a (le_max_right d d') hd'
      have h3 := congrArg Subtype.val hxx
      rw [f_eq x _ h1, f_eq x' _ h2] at h3
      have h4 := (br.1 (max d d')).1.injective
        (a₁ := ⟨x.1, h1⟩) (a₂ := ⟨x'.1, h2⟩) (Subtype.ext h3)
      exact Subtype.ext (by exact congrArg (fun z : closureSet C G a (max d d') => z.1) h4)
    · rintro ⟨y, d, hd⟩
      let x := (br.1 d).1.symm ⟨y, hd⟩
      refine ⟨⟨x.1, d, x.2⟩, Subtype.ext ?_⟩
      rw [f_eq ⟨x.1, d, x.2⟩ d x.2]
      exact congrArg Subtype.val ((br.1 d).1.apply_symm_apply ⟨y, hd⟩)
  let ψ : X ≃ Y := Equiv.ofBijective f f_bij
  have ψ_eq : ∀ (x : X) d (hx : x.1 ∈ closureSet C G a d),
      (ψ x).1 = ((br.1 d).1 ⟨x.1, hx⟩).1 := f_eq
  have ψ_adj : ∀ x x' : X, H.Adj (ψ x).1 (ψ x').1 ↔ G.Adj x.1 x'.1 := by
    intro x x'
    obtain ⟨d, hd⟩ := x.2
    obtain ⟨d', hd'⟩ := x'.2
    have h1 := closureSet_mono (C := C) (G := G) a (le_max_left d d') hd
    have h2 := closureSet_mono (C := C) (G := G) a (le_max_right d d') hd'
    rw [ψ_eq x _ h1, ψ_eq x' _ h2]
    exact (br.1 (max d d')).1.map_adj_iff
  have aX : ∀ i, a i ∈ X := fun i => ⟨0, i, rfl⟩
  have ψa : ∀ i, (ψ ⟨a i, aX i⟩).1 = b i := fun i => by
    rw [ψ_eq ⟨a i, aX i⟩ 0 ⟨i, rfl⟩]
    exact (br.1 0).2.1 i _ rfl
  let Z : Type := V ⊕ {w : W // w ∉ Y}
  let K : SimpleGraph Z :=
    { Adj := fun p q => match p, q with
        | .inl v, .inl v' => G.Adj v v'
        | .inr w, .inr w' => H.Adj w.1 w'.1
        | .inl v, .inr w => ∃ h : v ∈ X, H.Adj (ψ ⟨v, h⟩).1 w.1
        | .inr w, .inl v => ∃ h : v ∈ X, H.Adj (ψ ⟨v, h⟩).1 w.1
      symm := ⟨fun p q h => by
        rcases p with v | w <;> rcases q with v' | w'
        · exact G.adj_symm h
        · exact h
        · exact h
        · exact H.adj_symm h⟩
      loopless := ⟨fun p h => by
        rcases p with v | w
        · exact G.irrefl h
        · exact H.irrefl h⟩ }
  let fG : G ↪g K := ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩
  let g : W → Z := fun w => if h : w ∈ Y then .inl (ψ.symm ⟨w, h⟩).1 else .inr ⟨w, h⟩
  have gy : ∀ w (h : w ∈ Y), g w = .inl (ψ.symm ⟨w, h⟩).1 := fun w h => dite_eq_left h
  have gn : ∀ w (h : w ∉ Y), g w = .inr ⟨w, h⟩ := fun w h => dite_eq_right h
  have ψψ : ∀ w (h : w ∈ Y), (ψ (ψ.symm ⟨w, h⟩)).1 = w := fun w h => by
    rw [ψ.apply_symm_apply]
  have g_inj : Function.Injective g := by
    intro w w' e
    by_cases hw : w ∈ Y <;> by_cases hw' : w' ∈ Y
    · rw [gy w hw, gy w' hw'] at e
      have h1 := ψ.symm.injective (Subtype.ext (Sum.inl.inj e))
      exact congrArg Subtype.val h1
    · rw [gy w hw, gn w' hw'] at e
      exact (Sum.inl_ne_inr e).elim
    · rw [gn w hw, gy w' hw'] at e
      exact (Sum.inr_ne_inl e).elim
    · rw [gn w hw, gn w' hw'] at e
      exact congrArg Subtype.val (Sum.inr.inj e)
  have mixed : ∀ w w' (hw : w ∈ Y), w' ∉ Y →
      ((∃ h : (ψ.symm ⟨w, hw⟩).1 ∈ X, H.Adj (ψ ⟨(ψ.symm ⟨w, hw⟩).1, h⟩).1 w') ↔
        H.Adj w w') := by
    intro w w' hw _
    constructor
    · rintro ⟨h, ha⟩
      exact ψψ w hw ▸ ha
    · intro ha
      exact ⟨(ψ.symm ⟨w, hw⟩).2, (ψψ w hw).symm ▸ ha⟩
  let gE : H ↪g K :=
    { toFun := g
      inj' := g_inj
      map_rel_iff' := by
        intro w w'
        change K.Adj (g w) (g w') ↔ H.Adj w w'
        by_cases hw : w ∈ Y <;> by_cases hw' : w' ∈ Y
        · rw [gy w hw, gy w' hw']
          have h1 := ψ_adj (ψ.symm ⟨w, hw⟩) (ψ.symm ⟨w', hw'⟩)
          rw [ψψ w hw, ψψ w' hw'] at h1
          exact h1.symm
        · rw [gy w hw, gn w' hw']
          exact mixed w w' hw hw'
        · rw [gn w hw, gy w' hw', K.adj_comm, H.adj_comm]
          exact mixed w' w hw' hw
        · rw [gn w hw, gn w' hw'] }
  have g_inl : ∀ x : X, g (ψ x).1 = .inl x.1 := fun x => by
    rw [gy _ (ψ x).2]
    exact congrArg (fun z : X => Sum.inl z.1) (ψ.symm_apply_apply x)
  refine ⟨Z, K, inferInstance, ?_, fG, gE, fun i => ?_⟩
  swap
  · change Sum.inl (a i) = g (b i)
    rw [← ψa i, g_inl]
  rintro F hF ⟨c⟩
  obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hF
  let cls : Z → Fin 3 := Sum.elim (fun v => if v ∈ X then 1 else 0) fun _ => 2
  let part : Fin (C.get idx).1 → Fin 3 := fun u => cls (c u)
  have p0 : ∀ u, part u = 0 → ∃ v, c u = .inl v ∧ v ∉ X := by
    intro u hu
    rcases h : c u with v | w
    · refine ⟨v, rfl, fun hv => ?_⟩
      simp only [part, cls, h, Sum.elim_inl, ite_eq_left hv] at hu
      exact absurd hu (by decide)
    · simp only [part, cls, h, Sum.elim_inr] at hu
      exact absurd hu (by decide)
  have p1 : ∀ u, part u = 1 → ∃ x : X, c u = .inl x.1 := by
    intro u hu
    rcases h : c u with v | w
    · by_cases hv : v ∈ X
      · exact ⟨⟨v, hv⟩, rfl⟩
      · simp only [part, cls, h, Sum.elim_inl, ite_eq_right hv] at hu
        exact absurd hu (by decide)
    · simp only [part, cls, h, Sum.elim_inr] at hu
      exact absurd hu (by decide)
  have pn2 : ∀ u, part u ≠ 2 → ∃ v : V, c u = fG v := by
    intro u hu
    rcases h : c u with v | w
    · exact ⟨v, rfl⟩
    · exact absurd (by simp only [part, cls, h, Sum.elim_inr]) hu
  have pn0 : ∀ u, part u ≠ 0 → c u ∈ Set.range gE := by
    intro u hu
    rcases h : c u with v | w
    · by_cases hv : v ∈ X
      · exact ⟨(ψ ⟨v, hv⟩).1, g_inl ⟨v, hv⟩⟩
      · exact absurd (by simp only [part, cls, h, Sum.elim_inl, ite_eq_right hv]) hu
    · exact ⟨w.1, gn w.1 w.2⟩
  have hR : ∃ u, part u = 2 := by
    by_contra hno
    have h1 : ∀ u, c u ∈ Set.range fG := fun u => by
      obtain ⟨v, hv⟩ := pn2 u fun h => hno ⟨u, h⟩
      exact ⟨v, hv.symm⟩
    obtain ⟨c', _⟩ := exists_copy_factor fG c h1
    exact hG _ hF ⟨c'⟩
  have hL : ∃ u, part u = 0 := by
    by_contra hno
    obtain ⟨c', _⟩ := exists_copy_factor gE c fun u => pn0 u fun h => hno ⟨u, h⟩
    exact hH _ hF ⟨c'⟩
  have noedge : ∀ u v, part u = 0 → part v = 2 → ¬ (C.get idx).graph.Adj u v := by
    intro u v hu hv huv
    obtain ⟨x, hx, hxX⟩ := p0 u hu
    have h1 : K.Adj (c u) (c v) := c.toHom.map_adj huv
    rcases h : c v with y | w
    · simp only [part, cls, h, Sum.elim_inl] at hv
      split at hv <;> exact absurd hv (by decide)
    · rw [hx, h] at h1
      exact hxX h1.1
  let σ : Separation C := ⟨idx, part, hL, hR, noedge⟩
  have hS : ∀ v : σ.S, ∃ x : X, c v.1 = .inl x.1 := fun v => p1 v.1 v.2
  choose sx hsx using hS
  let s : σ.graphS.Copy G :=
    { toHom :=
        { toFun := fun v => (sx v).1
          map_rel' := fun {u v} huv => by
            have h1 : K.Adj (c u.1) (c v.1) := c.toHom.map_adj huv
            rwa [hsx u, hsx v] at h1 }
      injective' := fun u v huv => by
        change (sx u).1 = (sx v).1 at huv
        exact Subtype.ext (c.injective (show c u.1 = c v.1 by rw [hsx u, hsx v, huv])) }
  let t : σ.graphS.Copy H :=
    { toHom :=
        { toFun := fun v => (ψ (sx v)).1
          map_rel' := fun {u v} huv => (ψ_adj (sx u) (sx v)).mpr (s.toHom.map_adj huv) }
      injective' := fun u v huv => s.injective
        (congrArg (fun x : X => x.1) (ψ.injective (Subtype.ext huv))) }
  obtain ⟨j, hj⟩ : ∃ j, Set.range s ⊆ closureSet C G a j := by
    have : Finite σ.S := inferInstance
    have := Fintype.ofFinite σ.S
    choose dv hdv using fun v => (sx v).2
    refine ⟨Finset.univ.sup dv, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact closureSet_mono a (Finset.le_sup (Finset.mem_univ v)) (hdv v)
  have hPH : ∀ w : σ.swap.P, c w.1 ∈ Set.range gE := fun w => pn0 w.1 (σ.mem_swap_P.mp w.2)
  let cP : σ.swap.graphP.Copy K := c.comp (SimpleGraph.Copy.induce (C.get idx).graph σ.swap.P)
  obtain ⟨qH, hqH⟩ := exists_copy_factor gE cP hPH
  have hqH' : ∀ w, g (qH w) = c w.1 := fun w => DFunLike.congr_fun hqH w
  have hsw : ∀ (v : (σ.swap).S) (w : σ.swap.P), w.val = v.val →
      qH w = σ.swapCopy t v := by
    intro v w hvw
    apply g_inj
    rw [hqH', hvw]
    change c v.1 = g (ψ (sx ⟨v.1, σ.mem_swap_S.mp v.2⟩)).1
    rw [g_inl]
    exact hsx ⟨v.1, σ.mem_swap_S.mp v.2⟩
  have htne : ∅ ∉ σ.swap.tau H (σ.swapCopy t) := by
    rw [σ.swap.empty_mem_tau_iff]
    exact Set.Nonempty.ne_empty ⟨_, qH, hsw, rfl⟩
  have hsne : ∅ ∉ σ.swap.tau G (σ.swapCopy s) := by
    intro h0
    apply htne
    have hrec : Recorded C G a (j + 1) σ.swap (σ.swapCopy s) :=
      ⟨j, Nat.lt_succ_self _, (σ.range_swapCopy s).symm ▸ hj⟩
    refine ((br.1 (j + 1)).2.2.2 σ.swap (σ.swapCopy s) (σ.swapCopy t) hrec (fun v => ?_)
      ∅ ∅ (by simp) (by simp) fun _ => by simp).mp h0
    have hv : (σ.swapCopy s) v ∈ closureSet C G a (j + 1) :=
      hrec.range_subset ⟨v, rfl⟩
    exact ⟨⟨_, hv⟩, rfl, (ψ_eq (sx ⟨v.1, σ.mem_swap_S.mp v.2⟩) (j + 1) hv).symm⟩
  rw [σ.swap.empty_mem_tau_iff] at hsne
  obtain ⟨_, q, hq, _⟩ := Set.nonempty_iff_ne_empty.mpr hsne
  obtain ⟨A, hA, hAR⟩ := σ.exists_mem_tau_subset hG s q fun v w hvw =>
    hq ⟨v.1, σ.mem_swap_S.mpr v.2⟩ w hvw
  have hP : ∀ w : σ.P, ∃ v : V, c w.1 = fG v := fun w => pn2 w.1 w.2
  choose px hpx using hP
  let p : σ.graphP.Copy G :=
    { toHom :=
        { toFun := px
          map_rel' := fun {u v} huv => by
            have h1 : K.Adj (c u.1) (c v.1) := c.toHom.map_adj huv
            rwa [hpx u, hpx v] at h1 }
      injective' := fun u v huv => by
        change px u = px v at huv
        exact Subtype.ext (c.injective (show c u.1 = c v.1 by rw [hpx u, hpx v, huv])) }
  have hps : p '' {v | v.val ∈ σ.L} ∈ σ.edges G s := by
    refine ⟨p, fun v w hvw => ?_, rfl⟩
    have h1 := hpx w
    rw [hvw, hsx v] at h1
    exact (Sum.inl.inj h1).symm
  obtain ⟨x, ⟨w, hw, rfl⟩, hxA⟩ := hA.2.1.2 _ hps
  have hxX : p w ∈ X :=
    ⟨j + 1, Or.inr ⟨σ, s, hj, A, hA, hxA⟩⟩
  obtain ⟨y, hy, hyX⟩ := p0 w.1 hw
  have h1 := hpx w
  rw [hy] at h1
  exact hyX (Sum.inl.inj h1 ▸ hxX)

structure ECModel (C : List FinGraph) (n : ℕ) where
  V : Type
  countable : Countable V
  G : SimpleGraph V
  avoids : Avoids C G
  closed : IsExistentiallyClosed C G
  a : Fin n ↪ V

attribute [instance] ECModel.countable

lemma finite_rooted (n N : ℕ) : {A : RootedGraph n | A.size ≤ N}.Finite := by
  have h : Finite {A : RootedGraph n // A.size ≤ N} :=
    Finite.of_injective (β := Σ m : Fin (N + 1), SimpleGraph (Fin m) × (Fin n ↪ Fin m))
      (fun A => ⟨⟨A.1.size, Nat.lt_succ_of_le A.2⟩, A.1.graph, A.1.root⟩) fun A B h => by
        obtain ⟨⟨s, g, r⟩, hA⟩ := A
        obtain ⟨⟨s', g', r'⟩, hB⟩ := B
        cases h
        rfl
  exact Set.finite_coe_iff.mp h

instance : Finite (Witness C n d) :=
  have : Finite {A : RootedGraph n // A.size ≤ MBound C n d} := (finite_rooted n _).to_subtype
  Finite.of_injective (β := {A : RootedGraph n // A.size ≤ MBound C n d})
    (fun W => ⟨W.toRooted, W.size_le⟩) fun W W' h => by
      cases W
      cases W'
      cases h
      rfl

instance : Finite (Node C n d) := Quot.finite _

lemma quot_eq_iff (p q : Witness C n d) :
    (Quot.mk _ p : Node C n d) = Quot.mk _ q ↔
      ClosureIso C d p.toRooted.graph p.toRooted.root q.toRooted.graph q.toRooted.root := by
  have h : Equivalence fun p q : Witness C n d =>
      ClosureIso C d p.toRooted.graph p.toRooted.root q.toRooted.graph q.toRooted.root :=
    ⟨fun _ => ClosureIso.refl _, ClosureIso.symm, ClosureIso.trans⟩
  exact Quot.eq.trans h.eqvGen_iff

namespace ECModel

variable (M N : ECModel C n)

lemma exists_witness_set (d : ℕ) :
    ∃ T : Finset M.V, (∀ i, M.a i ∈ T) ∧ T.card ≤ MBound C n d ∧
      ∀ (S : Finset M.V), T ⊆ S → ∀ h : ∀ i, M.a i ∈ S,
        ClosureIso C d (inducedRooted M.G M.a S h).graph (inducedRooted M.G M.a S h).root
            M.G M.a ∧
          ∀ (σ : Separation C) (s : σ.graphS.Copy (inducedRooted M.G M.a S h).graph),
            Recorded C (inducedRooted M.G M.a S h).graph (inducedRooted M.G M.a S h).root d σ s →
              σ.Fixed (inducedRooted M.G M.a S h).graph s := by
  classical
  obtain ⟨hXf, hXc⟩ := finite_ncard_closureSet (C := C) (G := M.G) M.a d
  let P : Type := {p : Σ σ : Separation C, σ.graphS.Copy M.G // Recorded C M.G M.a d p.1 p.2}
  obtain ⟨hpf, hpc⟩ := finite_card_pairs (C := C) (G := M.G) (closureSet C M.G M.a d)
  let ι : P → {p : Σ σ : Separation C, σ.graphS.Copy M.G //
      Set.range p.2 ⊆ closureSet C M.G M.a d} := fun p => ⟨p.1, p.2.range_subset⟩
  have hι : Function.Injective ι := fun p q h =>
    Subtype.ext (by exact congrArg (fun z => z.1) h)
  have : Finite P := Finite.of_injective ι hι
  have := Fintype.ofFinite P
  have hPc : Nat.card P ≤ Nat.card (Separation C) * (xBound C n d + 1) ^ maxOrder C := by
    refine (Nat.card_le_card_of_injective ι hι).trans (hpc.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ ?_) _)))
    rwa [Nat.card_coe_set_eq]
  have hK := fun p : P => p.1.1.exists_fixing_set p.1.2
    (p.1.1.fixed_of_existentiallyClosed M.closed p.1.2)
  choose K hKc hK using hK
  let T : Finset M.V := hXf.toFinset ∪ Finset.univ.biUnion K
  have haT : ∀ i, M.a i ∈ T := fun i =>
    Finset.mem_union_left _ (hXf.mem_toFinset.mpr (range_subset_closureSet M.a d ⟨i, rfl⟩))
  refine ⟨T, haT, ?_, fun S hTS h => ?_⟩
  · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rwa [← Set.ncard_eq_toFinset_card _ hXf]
    · refine (Finset.card_biUnion_le_card_mul _ _ (bBound C) fun p _ => hKc p).trans
        (Nat.mul_le_mul_right _ ?_)
      rwa [Finset.card_univ, ← Nat.card_eq_fintype_card]
  let R := inducedRooted M.G M.a S h
  let e : R.graph ↪g M.G := inducedRootedEmbedding M.G M.a S h
  have hroot : R.root.trans e.toEmbedding = M.a := by
    ext i : 1
    exact inducedRootedEmbedding_root M.G M.a S h i
  have hrange : ∀ x ∈ S, x ∈ Set.range e := fun x hx =>
    ⟨S.equivFin ⟨x, hx⟩, congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨x, hx⟩)⟩
  have key : ∀ (σ : Separation C) (s : σ.graphS.Copy R.graph),
      Recorded C M.G M.a d σ (e.toCopy.comp s) →
        σ.tau M.G (e.toCopy.comp s) = (fun A => A.map e.toEmbedding) '' σ.tau R.graph s ∧
          σ.Fixed R.graph s := by
    intro σ s hs
    let p : P := ⟨⟨σ, e.toCopy.comp s⟩, hs⟩
    refine hK p R.graph e s rfl fun x hx => hrange x (hTS ?_)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hx⟩)
  have hpres : ∀ j < d, ∀ (σ : Separation C) (s : σ.graphS.Copy R.graph),
      Set.range s ⊆ closureSet C R.graph R.root j →
      closureSet C M.G (R.root.trans e.toEmbedding) j = e '' closureSet C R.graph R.root j →
      σ.tau M.G (e.toCopy.comp s) = (fun A => A.map e.toEmbedding) '' σ.tau R.graph s := by
    intro j hj σ s hs himg
    refine (key σ s ⟨j, hj, ?_⟩).1
    rw [hroot] at himg
    rw [himg]
    rintro _ ⟨v, rfl⟩
    exact ⟨s v, hs ⟨v, rfl⟩, rfl⟩
  refine ⟨?_, fun σ s hs => ?_⟩
  · have h1 := closureIso_of_embedding e R.root d hpres
    rwa [hroot] at h1
  obtain ⟨j, hj, hsj⟩ := hs
  refine (key σ s ⟨j, hj, ?_⟩).2
  have himg := closureSet_map e R.root d hpres j hj.le
  rw [hroot] at himg
  rw [himg]
  rintro _ ⟨v, rfl⟩
  exact ⟨s v, hsj ⟨v, rfl⟩, rfl⟩

lemma exists_witness (d : ℕ) :
    ∃ W : Witness C n d, ClosureIso C d W.toRooted.graph W.toRooted.root M.G M.a := by
  obtain ⟨T, haT, hTc, h⟩ := M.exists_witness_set d
  obtain ⟨h1, h2⟩ := h T subset_rfl haT
  exact ⟨⟨inducedRooted M.G M.a T haT, hTc, M.avoids.of_embedding
    (inducedRootedEmbedding M.G M.a T haT), h2⟩, h1⟩

noncomputable def node (d : ℕ) : Node C n d := Quot.mk _ (M.exists_witness d).choose

lemma quot_eq_node_iff (W : Witness C n d) :
    Quot.mk _ W = M.node d ↔ ClosureIso C d W.toRooted.graph W.toRooted.root M.G M.a := by
  have h := (M.exists_witness d).choose_spec
  exact (quot_eq_iff _ _).trans ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩

lemma node_eq_node_iff : M.node d = N.node d ↔ ClosureIso C d M.G M.a N.G N.a := by
  have h := (M.exists_witness d).choose_spec
  exact (N.quot_eq_node_iff _).trans ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

lemma isTruncation_node_iff (p : Node C n d) :
    IsTruncation p (M.node (d + 1)) ↔ p = M.node d := by
  constructor
  · rintro ⟨W, W', rfl, hq, h⟩
    refine (M.quot_eq_node_iff W).mpr (h.trans ?_)
    exact ((M.quot_eq_node_iff W').mp hq).mono (Nat.le_succ d)
  · rintro rfl
    have h := (M.exists_witness d).choose_spec
    have h' := (M.exists_witness (d + 1)).choose_spec
    exact ⟨_, _, rfl, rfl, h.trans (h'.mono (Nat.le_succ d)).symm⟩

noncomputable def branch : Branch C n :=
  ⟨M.node, fun _ => (M.isTruncation_node_iff _).mpr rfl⟩

def age : Set (RootedGraph n) := rootedAge M.G M.a

lemma age_eq_iff : M.age = N.age ↔ M.branch = N.branch := by
  constructor
  · intro h
    obtain ⟨U, K, _, hK, f, g, hfg⟩ :=
      (compatibleOver_iff_rootedAge_eq M.avoids M.closed N.closed M.a N.a).mpr h
    have e : M.a.trans f.toEmbedding = N.a.trans g.toEmbedding := by
      ext i : 1
      exact hfg i
    refine Subtype.ext (funext fun d => (M.node_eq_node_iff N).mpr ?_)
    have h1 := closureIso_of_fixed (a := M.a) (d := d)
      (fun σ s _ => σ.fixed_of_existentiallyClosed M.closed s) hK f
    have h2 := closureIso_of_fixed (a := N.a) (d := d)
      (fun σ s _ => σ.fixed_of_existentiallyClosed N.closed s) hK g
    rw [e] at h1
    exact h1.trans h2.symm
  · intro h
    refine (compatibleOver_iff_rootedAge_eq M.avoids M.closed N.closed M.a N.a).mp
      (compatibleOver_of_closureIso M.avoids N.avoids M.a N.a fun d => ?_)
    exact (M.node_eq_node_iff N).mp (congrFun (congrArg Subtype.val h) d)

end ECModel

lemma exists_realization (W : Witness C n d) :
    ∃ M : ECModel C n, M.node d = Quot.mk _ W := by
  obtain ⟨V, hV, H, hH, hHc, ⟨ι⟩⟩ :=
    exists_existentiallyClosed_extension W.toRooted.graph W.avoids
  let M : ECModel C n := ⟨V, hV, H, hH, hHc, W.toRooted.root.trans ι.toEmbedding⟩
  exact ⟨M, ((M.quot_eq_node_iff W).mpr (closureIso_of_fixed W.fixed hH ι)).symm⟩

lemma exists_model_node (p : Node C n d) : ∃ M : ECModel C n, M.node d = p := by
  induction p using Quot.ind with
  | _ W => exact exists_realization W

lemma exists_model_branch (b : Branch C n) : ∃ M : ECModel C n, M.branch = b := by
  classical
  let Nb : ℕ → ℕ := fun i => ∑ l ∈ Finset.range (i + 1), MBound C n l
  let Good : ∀ j : ℕ, (Fin (j + 1) → RootedGraph n) → Prop := fun j R =>
    (∀ i : Fin (j + 1), (R i).size ≤ Nb i ∧ Avoids C (R i).graph ∧
      (∀ (σ : Separation C) (s : σ.graphS.Copy (R i).graph),
        Recorded C (R i).graph (R i).root i σ s → σ.Fixed (R i).graph s) ∧
      ∃ W : Witness C n i, Quot.mk _ W = b.1 i ∧
        ClosureIso C i W.toRooted.graph W.toRooted.root (R i).graph (R i).root) ∧
    ∀ i : Fin j, (R i.castSucc).LE (R i.succ)
  let T : LeveledTree :=
    { Node := fun j => {R : Fin (j + 1) → RootedGraph n // Good j R}
      parent := fun {j} R =>
        ⟨fun i => R.1 i.castSucc, fun i => R.2.1 i.castSucc, fun i => R.2.2 i.castSucc⟩ }
  have hfin : ∀ j, Finite (T.Node j) := fun j => by
    have h1 := Set.Finite.pi' (t := fun i : Fin (j + 1) => {A : RootedGraph n | A.size ≤ Nb i.val})
      fun i => finite_rooted n _
    exact (h1.subset (t := {R | Good j R}) fun R hR i => (hR.1 i).1).to_subtype
  have hne : ∀ j, Nonempty (T.Node j) := by
    intro j
    obtain ⟨M, hM⟩ := exists_model_node (b.1 j)
    have down : ∀ i ≤ j, M.node i = b.1 i := by
      intro i hi
      induction hi using Nat.decreasingInduction with
      | self => exact hM
      | of_succ i _ ih =>
        have h := b.2 i
        rw [← ih] at h
        exact ((M.isTruncation_node_iff _).mp h).symm
    choose Ts haT hTc hTs using M.exists_witness_set
    let S : ℕ → Finset M.V := fun i => (Finset.range (i + 1)).biUnion Ts
    have hTS : ∀ i, Ts i ⊆ S i := fun i x hx =>
      Finset.mem_biUnion.mpr ⟨i, Finset.self_mem_range_succ i, hx⟩
    have haS : ∀ i k, M.a k ∈ S i := fun i k => hTS i (haT i k)
    refine ⟨⟨fun i => inducedRooted M.G M.a (S i) (haS i), fun i => ?_, fun i => ?_⟩⟩
    · obtain ⟨h1, h2⟩ := hTs i (S i) (hTS i) (haS i)
      refine ⟨Finset.card_biUnion_le.trans (Finset.sum_le_sum fun l _ => hTc l),
        M.avoids.of_embedding (inducedRootedEmbedding M.G M.a _ _), h2, ?_⟩
      obtain ⟨W, hW⟩ := M.exists_witness i
      refine ⟨W, ?_, hW.trans h1.symm⟩
      rw [(M.quot_eq_node_iff W).mpr hW]
      exact down i (Nat.le_of_lt_succ i.2)
    · refine le_inducedRooted M.G M.a _ _ _ (inducedRootedEmbedding M.G M.a _ _)
        (inducedRootedEmbedding_root M.G M.a _ _) fun x => ?_
      refine Finset.biUnion_subset_biUnion_of_subset_left _
        (Finset.range_mono (Nat.le_succ _)) ?_
      exact ((S i).equivFin.symm x).2
  obtain ⟨br⟩ := LeveledTree.konig_inverse_limit T hne
  let R : ℕ → RootedGraph n := fun i => (br.1 i).1 (Fin.last i)
  have coh : ∀ i j (h : i ≤ j), (br.1 j).1 ⟨i, Nat.lt_succ_of_le h⟩ = R i := by
    intro i j h
    induction j, h using Nat.le_induction with
    | base => rfl
    | succ j h ih =>
      have h1 := congrFun (congrArg Subtype.val (br.2 j)) ⟨i, Nat.lt_succ_of_le h⟩
      exact h1.trans ih
  have hRle : ∀ i, (R i).LE (R (i + 1)) := by
    intro i
    have h1 := (br.1 (i + 1)).2.2 (Fin.last i)
    have h2 : (br.1 (i + 1)).1 (Fin.last i).castSucc = R i := coh i (i + 1) (Nat.le_succ i)
    rw [h2] at h1
    exact h1
  choose e he using hRle
  let ch : GraphChain :=
    { V := fun i => Fin (R i).size
      G := fun i => (R i).graph
      emb := e }
  have hav : ∀ i, Avoids C (R i).graph := fun i => ((br.1 i).2.1 (Fin.last i)).2.1
  have hlim : Countable ch.LimitV := @GraphChain.countable_limitV ch fun i =>
    inferInstanceAs (Countable (Fin (R i).size))
  obtain ⟨V, hV, H, hH, hHc, ⟨κ⟩⟩ :=
    exists_existentiallyClosed_extension ch.limitGraph (avoids_limit ch hav)
  have roots : ∀ i k, ch.toLimit i ((R i).root k) = ch.toLimit 0 ((R 0).root k) := by
    intro i k
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← he i k]
      exact (ch.toLimit_comp_emb i ((R i).root k)).trans ih
  let M : ECModel C n :=
    ⟨V, hV, H, hH, hHc, (R 0).root.trans ((κ.comp (ch.toLimit 0)).toEmbedding)⟩
  refine ⟨M, Subtype.ext (funext fun i => ?_)⟩
  obtain ⟨_, _, hfix, W, hW, hWR⟩ := (br.1 i).2.1 (Fin.last i)
  let κi : (R i).graph ↪g H := κ.comp (ch.toLimit i)
  have h1 := closureIso_of_fixed (a := (R i).root) (d := i) hfix hH κi
  have h2 : (R i).root.trans κi.toEmbedding = M.a := by
    ext k : 1
    exact congrArg κ (roots i k)
  rw [h2] at h1
  change M.node i = b.1 i
  have hW' : (Quot.mk _ W : Node C n i) = b.1 i := hW
  rw [← hW']
  exact ((M.quot_eq_node_iff W).mpr (hWR.trans h1)).symm

lemma nonempty_branch_equiv (C : List FinGraph) (n : ℕ) :
    Nonempty (Branch C n ≃ existentiallyClosedAges C n) := by
  have hm : ∀ P : existentiallyClosedAges C n, ∃ M : ECModel C n, M.age = P.1 := by
    rintro ⟨P, V, G, a, hV, hG, hGc, rfl⟩
    exact ⟨⟨V, hV, G, hG, hGc, a⟩, rfl⟩
  choose M hM using hm
  refine ⟨(Equiv.ofBijective (fun P => (M P).branch) ⟨fun P Q h => ?_, fun b => ?_⟩).symm⟩
  · exact Subtype.ext ((hM P).symm.trans ((((M P).age_eq_iff (M Q)).mpr h).trans (hM Q)))
  · obtain ⟨N, rfl⟩ := exists_model_branch b
    let P : existentiallyClosedAges C n :=
      ⟨N.age, N.V, N.G, N.a, N.countable, N.avoids, N.closed, rfl⟩
    exact ⟨P, ((M P).age_eq_iff N).mp (hM P)⟩

lemma existsUnique_isTruncation (q : Node C n (d + 1)) : ∃! p : Node C n d, IsTruncation p q := by
  obtain ⟨M, rfl⟩ := exists_model_node q
  exact ⟨M.node d, (M.isTruncation_node_iff _).mpr rfl,
    fun p hp => (M.isTruncation_node_iff p).mp hp⟩

lemma exists_branch_through (p : Node C n d) : ∃ b : Branch C n, b.val d = p := by
  obtain ⟨M, rfl⟩ := exists_model_node p
  exact ⟨M.branch, rfl⟩

noncomputable def nodeTree (C : List FinGraph) (n : ℕ) : LeveledTree where
  Node d := Node C n d
  parent q := (existsUnique_isTruncation q).choose

lemma isTruncation_iff_parent (p : Node C n d) (q : Node C n (d + 1)) :
    IsTruncation p q ↔ (nodeTree C n).parent q = p := by
  have h := (existsUnique_isTruncation q).choose_spec
  constructor
  · intro hp
    exact (h.2 p hp).symm
  · rintro rfl
    exact h.1

lemma ancestor_iff (x y : Σ d, Node C n d) :
    Relation.ReflTransGen (Child C n) x y ↔ (nodeTree C n).Ancestor x y := by
  constructor
  · intro h
    induction h with
    | refl => exact LeveledTree.Ancestor.refl _ _
    | tail _ h ih =>
      refine LeveledTree.Ancestor.trans _ ih ?_
      obtain ⟨d, p, q, rfl, rfl, hpq⟩ := h
      exact ⟨Nat.le_succ d, (LeveledTree.restrict_parent (nodeTree C n) le_rfl q).trans
        ((LeveledTree.restrict_refl _ _).trans ((isTruncation_iff_parent p q).mp hpq))⟩
  · obtain ⟨d, p⟩ := x
    obtain ⟨m, q⟩ := y
    rintro ⟨hle, hr⟩
    change d ≤ m at hle
    change (nodeTree C n).restrict hle q = p at hr
    induction m, hle using Nat.le_induction with
    | base =>
      obtain rfl : q = p := (LeveledTree.restrict_refl (nodeTree C n) q).symm.trans hr
      exact .refl
    | succ m hle ih =>
      have hr' := (LeveledTree.restrict_parent (nodeTree C n) hle q).symm.trans hr
      exact (ih _ hr').tail ⟨m, _, q, rfl, rfl, (isTruncation_iff_parent _ q).mpr rfl⟩

lemma strictDesc_iff (x y : Σ d, Node C n d) :
    Relation.TransGen (Child C n) x y ↔ (nodeTree C n).StrictDesc x y := by
  constructor
  · intro h
    refine ⟨?_, (ancestor_iff x y).mp h.to_reflTransGen⟩
    induction h with
    | single h =>
      obtain ⟨d, p, q, rfl, rfl, _⟩ := h
      exact Nat.lt_succ_self d
    | tail _ h ih =>
      obtain ⟨d, p, q, rfl, rfl, _⟩ := h
      exact Nat.lt_succ_of_lt ih
  · rintro ⟨hlt, h⟩
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp ((ancestor_iff x y).mpr h) with rfl | h'
    · exact absurd hlt (lt_irrefl _)
    · exact h'

lemma hasBinarySubdivision_iff (C : List FinGraph) (n : ℕ) :
    HasBinarySubdivision C n ↔ (nodeTree C n).HasBinarySubdivision := by
  refine exists_congr fun p => forall_congr' fun s => ?_
  rw [strictDesc_iff, strictDesc_iff, ancestor_iff, ancestor_iff]
  rfl

lemma countable_branch_iff (C : List FinGraph) (n : ℕ) :
    Countable (Branch C n) ↔ ¬ HasBinarySubdivision C n := by
  have : ∀ d, Countable ((nodeTree C n).Node d) := fun d =>
    inferInstanceAs (Countable (Node C n d))
  have e : Branch C n ≃ (nodeTree C n).Branch :=
    Equiv.subtypeEquivRight fun b => forall_congr' fun d => isTruncation_iff_parent _ _
  rw [e.countable_iff, hasBinarySubdivision_iff,
    ← LeveledTree.not_countable_branches_iff_hasBinarySubdivision, not_not]

lemma card_node_eq_one_iff (C : List FinGraph) (n : ℕ) :
    (∀ d, Nat.card (Node C n d) = 1) ↔ Nat.card (Branch C n) = 1 := by
  simp only [Nat.card_eq_one_iff_unique]
  constructor
  · intro h
    refine ⟨⟨fun b b' => Subtype.ext (funext fun d => (h d).1.elim _ _)⟩, ?_⟩
    obtain ⟨p⟩ := (h 0).2
    obtain ⟨b, _⟩ := exists_branch_through p
    exact ⟨b⟩
  · rintro ⟨h1, ⟨b⟩⟩ d
    refine ⟨⟨fun p q => ?_⟩, ⟨b.1 d⟩⟩
    obtain ⟨bp, rfl⟩ := exists_branch_through p
    obtain ⟨bq, rfl⟩ := exists_branch_through q
    rw [h1.elim bp bq]

theorem levels (C : List FinGraph) :
    (∀ (n d : ℕ) (q : Node C n (d + 1)), ∃! p : Node C n d, IsTruncation p q) ∧
    (∀ (n d : ℕ) (p : Node C n d), ∃ b : Branch C n, b.val d = p) ∧
    (∀ n, Nonempty (Branch C n ≃ existentiallyClosedAges C n)) ∧
    (HasStrongUniversal C ↔
      (∀ d, Nat.card (Node C 0 d) = 1) ∧ ∀ n, ¬ HasBinarySubdivision C n) := by
  refine ⟨fun _ _ q => existsUnique_isTruncation q, fun _ _ p => exists_branch_through p,
    nonempty_branch_equiv C, ?_⟩
  have h0 : (existentiallyClosedAges C 0).ncard = 1 ↔ ∀ d, Nat.card (Node C 0 d) = 1 := by
    obtain ⟨e⟩ := nonempty_branch_equiv C 0
    rw [card_node_eq_one_iff, Nat.card_congr e, Nat.card_coe_set_eq]
  have hc : ∀ n, (existentiallyClosedAges C n).Countable ↔ ¬ HasBinarySubdivision C n := by
    intro n
    obtain ⟨e⟩ := nonempty_branch_equiv C n
    rw [← countable_branch_iff, e.countable_iff, Set.countable_coe_iff]
  rw [hasStrongUniversal_iff_ages, h0]
  refine and_congr_right fun h => ⟨fun h' n => (hc n).mp ?_, fun h' n _ => (hc n).mpr (h' n)⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (Set.finite_of_ncard_ne_zero (by rw [h0.mpr h]; exact one_ne_zero)).countable
  · exact h' n hn

end CherlinShelah
