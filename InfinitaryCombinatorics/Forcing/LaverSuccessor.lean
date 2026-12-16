import InfinitaryCombinatorics.Forcing.RelativeLaver

/-! Prune the tree above its stem using the name of the old real.
The bound at each node can vary with the first generic. -/
namespace InfinitaryCombinatorics.Forcing.RelativeLaver
open Invariants

variable {P : Type} [Preorder P]

theorem dominates (v : ℕ → ℕ → Completion P) (hv : PartitionName v) :
    leStar (liftName projection.embed v) (real (P := P)) = ⊤ := by
  refine PrefixNames.relative_tail projection stable extend (D := fun _ => ℕ)
    (fun _ => (· ≤ ·)) v fun p => ?_
  let ok (s : List ℕ) : Completion P :=
    ⨅ n, ⨅ h : n < s.reverse.length, ⨅ _ : p.stem.length ≤ n,
      ⨅ a, ⨅ _ : ¬ a ≤ s.reverse[n], (v n a)ᶜ
  have start : cone p.base ≤ ok p.stem := by
    refine le_iInf fun n => le_iInf fun hn => le_iInf fun l => ?_
    rw [List.length_reverse] at hn
    exact (hn.not_ge l).elim
  have down {s t : List ℕ} (l : s <:+ t) : ok t ≤ ok s := by
    refine le_iInf fun n => le_iInf fun hn => le_iInf fun e => le_iInf fun a =>
      le_iInf fun bad => ?_
    rw [l.reverse.getElem hn] at bad
    exact (iInf_le _ n).trans ((iInf_le _ (hn.trans_le l.reverse.length_le)).trans
      ((iInf_le _ e).trans ((iInf_le _ a).trans (iInf_le _ bad))))
  have child (s : List ℕ) (a i : ℕ) (l : a ≤ i) :
      ok s ⊓ v s.reverse.length a ≤ ok (i :: s) := by
    refine le_iInf fun n => le_iInf fun hn => le_iInf fun e => le_iInf fun b =>
      le_iInf fun bad => ?_
    simp only [List.reverse_cons,List.length_append,List.length_singleton] at hn
    by_cases lt : n < s.reverse.length
    · simp only [List.reverse_cons,List.getElem_append_left lt] at bad
      exact inf_le_left.trans ((iInf_le _ n).trans ((iInf_le _ lt).trans
        ((iInf_le _ e).trans ((iInf_le _ b).trans (iInf_le _ bad)))))
    have eq : n = s.reverse.length := by omega
    subst n
    simp only [List.reverse_cons,List.getElem_append_right le_rfl,Nat.sub_self,
      List.getElem_cons_zero] at bad
    exact inf_le_right.trans (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr
      (hv.2 _ a b (fun h => bad (h ▸ l)))))
  let T (s : List ℕ) := p.tree s ⊓ ok s
  have split (s) (hs : p.stem <:+ s) :
      cone p.base ⊓ T s ≤ infiniteValue (fun i => T (i :: s)) := by
    refine le_iInf fun k => ?_
    let z := cone p.base ⊓ T s
    have many := (show z ≤ cone p.base ⊓ p.tree s from
      le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (p.split s hs)
    calc
      z = z ⊓ ⨆ a, v s.reverse.length a := by rw [hv.1,inf_top_eq]
      _ ≤ _ := by
        rw [inf_iSup_eq]
        refine iSup_le fun a => ?_
        have m := many.trans (iInf_le _ (max a k))
        refine (le_inf le_rfl (inf_le_left.trans m)).trans ?_
        simp only [inf_iSup_eq]
        refine iSup_le fun i => iSup_le fun hi => le_iSup_of_le i
          (le_iSup_of_le ((le_max_right _ _).trans hi) (le_inf inf_le_right ?_))
        exact inf_le_left.trans ((le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right))
          inf_le_right).trans (child s a i ((le_max_left _ _).trans hi)))
  let q : Stage P := ⟨p.base,p.stem,T,le_inf p.root start,
    fun l => inf_le_inf (p.down l) (down l),split⟩
  refine ⟨q,⟨le_rfl,List.suffix_refl _,fun _ _ => inf_le_right.trans inf_le_left⟩,
    p.stem.length,fun r l n e hn a bad => ?_⟩
  have m : cone r.base ≤ T r.stem := (le_inf le_rfl r.root).trans
    (l.2.2 r.stem (List.suffix_refl _))
  exact m.trans (inf_le_right.trans ((iInf_le _ n).trans
    ((iInf_le _ (show n < r.stem.reverse.length by simpa using hn)).trans
      ((iInf_le _ e).trans ((iInf_le _ a).trans (iInf_le _ bad))))))

end InfinitaryCombinatorics.Forcing.RelativeLaver
