import InfinitaryCombinatorics.Forcing.SacksFusion

/-! The generic branch of Sacks forcing. A perfect condition can
choose either value that occurs in it, by a clopen restriction. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Sacks

noncomputable def digit (n : ℕ) (a : Bool) : Algebra :=
  ⨆ p : Poset, ⨆ _ : ∀ x ∈ p.val, x n = a, cone p

theorem decide_at {p : Poset} {x : Space} (hx : x ∈ p.val) (n : ℕ) :
    ∃ q ≤ p, cone q ≤ digit n (x n) := by
  let U := {y : Space | y n = x n}
  have cl : IsClosed U := isClosed_eq (continuous_apply _) continuous_const
  have cont : Continuous (fun y : Space => y n) := continuous_apply n
  have op : IsOpen U := (isOpen_discrete ({x n} : Set Bool)).preimage cont
  let q : Poset := ⟨U ∩ p.val,⟨cl.inter p.property.1.closed,p.property.1.acc.open_inter op⟩,
    ⟨x,rfl,hx⟩⟩
  have l : ∀ y ∈ q.val, y n = x n := fun _ hy => hy.1
  exact ⟨q,inter_subset_right,le_iSup_of_le q (le_iSup_of_le l le_rfl)⟩

theorem branch : PartitionName digit := by
  constructor
  · intro n
    apply top_unique
    apply Heyting.Regular.coe_le_coe.mp
    intro p _
    apply cone_le.mp
    refine cone_le_iSup_iff.mpr fun q _ => ?_
    obtain ⟨x,hx⟩ := q.property.2
    obtain ⟨r,l,u⟩ := decide_at hx n
    exact ⟨r,l,x n,u⟩
  intro n a b ne
  apply bot_unique
  unfold digit
  rw [iSup_inf_eq]
  refine iSup_le fun p => ?_
  rw [iSup_inf_eq]
  refine iSup_le fun hp => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun q => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun hq => ?_
  by_contra bad
  obtain ⟨r,rp,rq⟩ := cone_compat.mp (show cone p ⊓ cone q ≠ ⊥ from fun e => bad e.le)
  obtain ⟨x,hx⟩ := r.property.2
  exact ne ((hp x (rp hx)).symm.trans (hq x (rq hx)))

theorem new_real (x : Space) : (⨅ n, digit n (x n)) = ⊥ := by
  refine cone_dense.detect ?_
  rintro _ ⟨p,rfl⟩ l
  obtain ⟨y,hy,ne⟩ : ∃ y ∈ p.val, y ≠ x := by
    by_contra! e
    exact uncountable p ((countable_singleton x).mono (fun y h => e y h))
  obtain ⟨n,d⟩ := Function.ne_iff.mp ne
  obtain ⟨q,qp,u⟩ := decide_at hy n
  exact cone_pos q (bot_unique ((le_inf u ((cone_mono qp).trans
    (l.trans (iInf_le _ n)))).trans_eq (branch.2 n _ _ d)))

end Sacks


end InfinitaryCombinatorics.Forcing
