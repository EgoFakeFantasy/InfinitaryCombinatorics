import InfinitaryCombinatorics.Forcing.SacksFusion
import InfinitaryCombinatorics.Forcing.SlalomProperties

/-! Finite reading below a strengthening. The width can oscillate and
the ground alphabet at each position can be uncountable. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

open Filter
variable {P : Type} [Preorder P] {D : ℕ → Type}

theorem PartitionName.decide_initial {v : ∀ n, D n → Completion P} (hv : PartitionName v)
    (N : ℕ) (p : P) : ∃ q ≤ p, ∀ n < N, ∃ a, cone q ≤ v n a := by
  induction N with
  | zero => exact ⟨p,le_rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ N ih =>
    obtain ⟨q,qp,old⟩ := ih
    obtain ⟨r,rq,a,ha⟩ := cone_le_iSup_iff.mp
      (show cone q ≤ ⨆ a, v N a from le_top.trans (hv.1 N).ge) q le_rfl
    refine ⟨r,rq.trans qp,fun n hn => ?_⟩
    rcases (Nat.le_of_lt_succ hn).eq_or_lt with rfl | lt
    · exact ⟨a,ha⟩
    obtain ⟨b,hb⟩ := old n lt
    exact ⟨b,(cone_mono rq).trans hb⟩

namespace Sacks

private theorem schedule {h : ℕ → ℕ} (pos : ∀ n, 0 < h n) (grow : Tendsto h atTop atTop) :
    ∃ bound : ℕ → ℕ, ∀ n, ∃ k, n < bound k ∧ 2^k ≤ h n := by
  choose cut hc using fun k : ℕ => eventually_atTop.1 (grow.eventually (eventually_ge_atTop (2^k)))
  let bound (k) := max (k+1) (cut (k+1))
  refine ⟨bound,fun n => ?_⟩
  have ex : ∃ k, n < bound k := ⟨n,(Nat.lt_succ_self _).trans_le (le_max_left _ _)⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  cases eq : Nat.find ex with
  | zero => exact pos n
  | succ j =>
    have l : j < Nat.find ex := eq.symm ▸ Nat.lt_succ_self j
    exact hc _ n ((le_max_right _ _).trans (le_of_not_gt (Nat.find_min ex l)))

theorem reading {v : ∀ n, D n → Algebra} (hv : PartitionName v)
    {h : ℕ → ℕ} (pos : ∀ n, 0 < h n) (grow : Tendsto h atTop atTop)
    (p : Poset) :
    ∃ q ≤ p, ∃ s : Localization.Slalom D h, ∀ n, cone q ≤ event (v n) (· ∈ s.val n) := by
  classical
  obtain ⟨bound,time⟩ := schedule pos grow
  choose g l dec using fun k => hv.decide_initial (bound k)
  obtain ⟨q,qp,level⟩ := fusion p g l
  have localize (n) : ∃ F : Finset (D n), F.card ≤ h n ∧ cone q ≤ event (v n) (· ∈ F) := by
    obtain ⟨k,kn,le⟩ := time n
    obtain ⟨r,sub⟩ := level k
    choose digit hit using fun s => dec k (r s) n kn
    refine ⟨Finset.univ.image digit,Finset.card_image_le.trans ?_,sub.trans (iSup_le fun s => ?_)⟩
    · simpa only [Finset.card_univ,card_vector,Fintype.card_bool] using le
    exact (hit s).trans (le_iSup_of_le (digit s)
      (le_iSup_of_le (Finset.mem_image_of_mem _ (Finset.mem_univ s)) le_rfl))
  choose s hs ok using localize
  exact ⟨q,qp,⟨s,hs⟩,ok⟩

theorem sacks : SacksProperty Algebra := by
  intro h pos grow v hv b nz
  obtain ⟨_,⟨p,rfl⟩,l⟩ := cone_dense.2 _ nz
  obtain ⟨q,qp,s,ok⟩ := reading hv pos grow p
  exact ⟨_,(cone_mono qp).trans l,cone_pos q,s,ok⟩

theorem bounding : OmegaBounding Algebra := (sacks_iff.mp sacks).1
theorem laver : LaverProperty Algebra := (sacks_iff.mp sacks).2

end Sacks


end InfinitaryCombinatorics.Forcing
