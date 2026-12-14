import InfinitaryCombinatorics.Forcing.Reading
import InfinitaryCombinatorics.Forcing.RelativeMiller
import InfinitaryCombinatorics.Forcing.RelativeBounding

/-! One branch escapes every name over the preceding completion.
A split must be located before deciding the old bound at its length. -/
namespace InfinitaryCombinatorics.Forcing.RelativeMiller
open Set

variable {P : Type} [Preorder P]

noncomputable def digit (n i : ℕ) : Completion (Stage P) :=
  ⨆ p : Stage P, ⨆ s : List ℕ, ⨆ _ : s.length = n, ⨆ _ : i :: s <:+ p.stem, cone p

theorem decides {p : Stage P} {i : ℕ} {s : List ℕ} (ext : i :: s <:+ p.stem) :
    cone p ≤ digit s.length i :=
  le_iSup_of_le p (le_iSup_of_le s (le_iSup_of_le rfl (le_iSup_of_le ext le_rfl)))

private theorem at_level (u : List ℕ) (n : ℕ) (lt : n < u.length) :
    ∃ i s, s.length = n ∧ i :: s <:+ u := by
  cases h : u.drop (u.length - (n+1)) with
  | nil =>
    have e := congrArg List.length h
    rw [List.length_drop,List.length_nil] at e
    omega
  | cons i s =>
    have e := congrArg List.length h
    rw [List.length_drop,List.length_cons] at e
    exact ⟨i,s,by omega,h ▸ List.drop_suffix (u.length - (n+1)) u⟩

theorem partition : PartitionName (digit (P := P)) := by
  constructor
  · intro n
    apply top_unique
    apply Heyting.Regular.coe_le_coe.mp
    intro p _
    apply cone_le.mp
    refine cone_le_iSup_iff.mpr fun q _ => ?_
    obtain ⟨r,l,h⟩ := long_stem q (n+1)
    obtain ⟨i,s,e,ext⟩ := at_level r.stem n h
    exact ⟨r,l,i,by rw [← e]; exact decides ext⟩
  intro n i j ne
  by_contra nz
  unfold digit at nz
  obtain ⟨p,nz⟩ := positive_inf_join nz
  obtain ⟨s,nz⟩ := positive_inf_join nz
  obtain ⟨es,nz⟩ := positive_inf_join nz
  obtain ⟨hs,nz⟩ := positive_inf_join nz
  rw [inf_comm] at nz
  obtain ⟨q,nz⟩ := positive_inf_join nz
  obtain ⟨t,nz⟩ := positive_inf_join nz
  obtain ⟨et,nz⟩ := positive_inf_join nz
  obtain ⟨ht,nz⟩ := positive_inf_join nz
  obtain ⟨r,rp,rq⟩ := cone_compat.mp nz
  have e : (i :: t).length = (j :: s).length := congrArg Nat.succ (et.trans es.symm)
  rcases List.suffix_or_suffix_of_suffix (ht.trans rq.2.1) (hs.trans rp.2.1) with l | l
  · exact ne (List.cons.inj (l.eq_of_length e)).1
  exact ne (List.cons.inj (l.eq_of_length e.symm)).1.symm

theorem unbounded {v : ℕ → ℕ → Completion P} (hv : PartitionName v) :
    leStar digit (liftName projection.embed v) = ⊥ := by
  refine iSup_eq_bot.mpr fun k => cone_dense.detect ?_
  rintro _ ⟨p,rfl⟩ le
  obtain ⟨q,l,kq⟩ := long_stem p k
  obtain ⟨b,bq,t,ext,h⟩ := split_above q
  obtain ⟨c,cb,a,ca⟩ := cone_le_iSup_iff.mp
    (show cone b ≤ ⨆ a, v t.length a from le_top.trans (hv.1 _).ge) b le_rfl
  obtain ⟨d,dc,i,ai,hi⟩ := child (p := q) ((cone_mono cb).trans h) (a+1)
  let r := cut q d ((dc.trans cb).trans bq) (i :: t) (ext.trans (List.suffix_cons _ _)) hi
  have rq : r ≤ q := cut_le _ _ _
  have first : cone r ≤ digit t.length i := decides (List.suffix_refl _)
  have second : cone r ≤ liftName projection.embed v t.length a :=
    projection.cone_embed.mpr ((cone_mono dc).trans ca)
  exact (Nat.not_succ_le_self a) (ai.trans (relationValue.decide (cone_pos r) first second
    ((cone_mono (rq.trans l)).trans (le.trans ((iInf_le _ t.length).trans
      (iInf_le _ (kq.trans ext.length_le)))))))

end InfinitaryCombinatorics.Forcing.RelativeMiller
