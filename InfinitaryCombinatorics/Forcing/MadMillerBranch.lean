import InfinitaryCombinatorics.Forcing.MadMiller
import InfinitaryCombinatorics.Forcing.Bounding
import InfinitaryCombinatorics.Forcing.Reading

/-! The rational perfect tree order underlying the MAD test really adds
an unbounded real. We keep all nonsplitting levels and choose the witness
coordinate beyond a prescribed cutoff, not necessarily at that cutoff. -/
namespace InfinitaryCombinatorics.Forcing.MadMiller

open Set Invariants

private def Through (p : Poset) (s : List ℕ) :=
  ∀ t ∈ p.tree, t <:+ s ∨ s <:+ t

/-- Boolean values of the digits on the generic branch. -/
noncomputable def digit (n i : ℕ) : Algebra :=
  ⨆ p : Poset, ⨆ s : List ℕ, ⨆ _ : s.length = n, ⨆ _ : Through p (i :: s), cone p

theorem cut_digit {p : Poset} {s : List ℕ} {i : ℕ} (h : i :: s ∈ p.tree) :
    cone (cut p _ h) ≤ digit s.length i :=
  le_iSup_of_le (cut p _ h) (le_iSup_of_le s (le_iSup_of_le rfl
    (le_iSup_of_le (show Through (cut p _ h) (i :: s) from fun _ a => a.2) le_rfl)))

theorem node_at (p : Poset) (n : ℕ) : ∃ s ∈ p.tree, s.length = n := by
  induction n with
  | zero => exact ⟨[],p.root,rfl⟩
  | succ n ih =>
    obtain ⟨s,hs,e⟩ := ih
    obtain ⟨t,_,l,h⟩ := p.split _ hs
    obtain ⟨i,hi⟩ := h.nonempty
    refine ⟨_,p.down hi (List.drop_suffix (t.length - n) _),?_⟩
    have le := l.length_le
    rw [List.length_drop,List.length_cons]
    omega

theorem digit_total (n : ℕ) : (⨆ i, digit n i) = ⊤ := by
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  intro p _
  apply cone_le.mp
  refine cone_le_iSup_iff.mpr fun q _ => ?_
  obtain ⟨(_ | ⟨i,s⟩),h,e⟩ := node_at q (n+1)
  · simp at e
  exact ⟨_,cut_le h,i,by rw [← Nat.succ.inj e]; exact cut_digit h⟩

theorem digit_exclusive (n i j : ℕ) (ne : i ≠ j) :
    digit n i ⊓ digit n j = ⊥ := by
  by_contra h
  unfold digit at h
  obtain ⟨q,h⟩ := positive_inf_join h
  obtain ⟨t,h⟩ := positive_inf_join h
  obtain ⟨et,h⟩ := positive_inf_join h
  obtain ⟨ft,h⟩ := positive_inf_join h
  rw [inf_comm] at h
  obtain ⟨p,h⟩ := positive_inf_join h
  obtain ⟨s,h⟩ := positive_inf_join h
  obtain ⟨es,h⟩ := positive_inf_join h
  obtain ⟨fs,h⟩ := positive_inf_join h
  obtain ⟨r,rq,rp⟩ := cone_compat.mp h
  have hr : i :: s ∈ r.tree :=
    through_of_comparable fun _ a => fs _ (mem_of_le rp a)
  have e : (i :: s).length = (j :: t).length := congrArg Nat.succ (es.trans et.symm)
  rcases ft _ (mem_of_le rq hr) with l | l
  · exact ne (List.cons.inj (l.eq_of_length e)).1
  exact ne (List.cons.inj (l.eq_of_length e.symm)).1.symm

theorem digit_name : PartitionName digit := ⟨digit_total,digit_exclusive⟩

theorem digit_unbounded (f : ℕ → ℕ) : leStar digit (checkName Algebra f) = ⊥ := by
  rw [leStar_ground_right digit_name]
  refine iSup_eq_bot.mpr fun n => cone_dense.detect ?_
  rintro _ ⟨p,rfl⟩ h
  obtain ⟨s,hs,e⟩ := node_at p n
  obtain ⟨t,_,l,inf⟩ := p.split s hs
  obtain ⟨i,hi,lt⟩ := inf.exists_gt (f t.length)
  have large : n ≤ t.length := e ▸ l.length_le
  have small : cone (cut p _ hi) ≤ belowAt digit t.length (f t.length) :=
    (cone_mono (cut_le hi)).trans
      (h.trans (iInf_le_of_le t.length (iInf_le _ large)))
  exact lt.not_ge (event_of_compatible (T := (· ≤ f t.length)) digit_name
    (by rw [inf_eq_left.mpr (cut_digit hi)]; exact cone_pos _) small)

end InfinitaryCombinatorics.Forcing.MadMiller
