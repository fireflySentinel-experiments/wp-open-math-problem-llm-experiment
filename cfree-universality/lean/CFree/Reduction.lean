module

public import CFree.Words
public import CFree.Statement.Closure

@[expose] public section

namespace CherlinShelah

open CFree Nat.Partrec

theorem reduction :
    ∃ Cof : Nat.Partrec.Code → List FinGraph, Computable Cof ∧
      ∀ (D : Set (List ℕ)) (c : Nat.Partrec.Code), IsTree D → Decides c D →
        (∀ F ∈ Cof c, F.Connected ∧ F.HasEdge) ∧
        (¬ HasInfiniteBranch D → CherlinShelah.HasStrongUniversal (Cof c)) ∧
        (HasInfiniteBranch D → ¬ CherlinShelah.HasWeakUniversal (Cof c)) := by
  classical
  obtain ⟨Bof, hB, h⟩ := words
  have hdec : Nat.Partrec fun a => Part.some (Encodable.encode (decodeSeq a)) :=
    Partrec.nat_iff.mp (Computable.encode.comp primrec_decodeSeq.to_comp)
  obtain ⟨d, hd⟩ := Code.exists_code.mp hdec
  let e : Code → ℕ := fun c => Encodable.encode (Code.comp c d)
  have he : Primrec e :=
    Primrec.encode.comp (Code.primrec₂_comp.comp Primrec.id (Primrec.const d))
  refine ⟨fun c => Bof (univTreeMachine (e c)).toRaw,
    hB.comp (primrec_univTreeMachine_raw.comp he).to_comp, fun D c hD hc => ?_⟩
  let Db : List ℕ → Bool := fun s => decide (s ∈ D)
  have hDb : (fun s => Db s = true) = fun s => s ∈ D := by
    funext s
    simp [Db]
  have hEval : ∀ a : ℕ, (Code.ofNatCode (e c)).eval a =
      Part.some (if Db (decodeSeq a) then 1 else 0) := by
    intro a
    have hof : Code.ofNatCode (e c) = Code.comp c d := by
      change Denumerable.ofNat Code (Encodable.encode (Code.comp c d)) = Code.comp c d
      exact Denumerable.ofNat_encode _
    have hcomp : (Code.comp c d).eval a = c.eval (Encodable.encode (decodeSeq a)) := by
      change d.eval a >>= c.eval = _
      rw [hd]
      exact Part.bind_some _ _
    rw [hof, hcomp]
    rcases hc (decodeSeq a) with ⟨hm, hv⟩ | ⟨hm, hv⟩
    · simp [hv, Db, hm]
    · simp [hv, Db, hm]
  obtain ⟨sub, hsub⟩ := univTreeMachine_spec (e c) Db hEval
  have hne : (univTreeMachine (e c)).arrows ≠ [] := by
    rw [hsub]
    refine List.ne_nil_of_length_pos ?_
    change 0 < sub.wrapArrows.length
    rw [sub.wrapArrows_length]
    omega
  obtain ⟨hcon, ht⟩ := h _ hne
  have h12 := ht.out 1 2
  have h13 := ht.out 1 3
  rw [hsub] at h12 h13
  rw [hsub] at hcon
  simp only [hsub]
  have hbranch : HasInfiniteBranch D ↔ HasBranch fun s => Db s = true := by
    rw [hDb]
    refine exists_congr fun x => forall_congr' fun n => ?_
    have hl : (List.range n).map x = List.ofFn fun i : Fin n => x i.1 :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    rw [hl]
  have hTree : IsNatTree fun s => Db s = true := by
    rw [hDb]
    exact fun s t hts hs => hD s t hts hs
  refine ⟨hcon, fun hwf => h12.mp ?_, fun hb => ?_⟩
  · have := wrap_infRun_countable hTree (fun hb => hwf (hbranch.mpr hb)) sub
    exact Set.countable_range _
  · obtain ⟨runs, hinj⟩ := wrap_branch_runs (hbranch.mp hb) sub
    refine fun hw => ?_
    have hcount := (h13.mpr hw).to_subtype
    have : Countable (ℕ → Bool) :=
      Function.Injective.countable
        (f := fun β => (⟨(runs β).arr, runs β, rfl⟩ :
          Set.range fun r : InfRun sub.wrap => r.arr))
        fun a b hab => hinj (congrArg Subtype.val hab)
    obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n, hn⟩ := hg fun k => !g k k
    have := congrFun hn n
    cases hv : g n n <;> simp [hv] at this

end CherlinShelah
