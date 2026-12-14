import InfinitaryCombinatorics.Forcing.Completion
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Data.Fintype.BigOperators

/-! Sacks forcing in its perfect-set presentation. At level n one
may first strengthen each node arbitrarily. The fusion condition
lies below the union of at most 2^n of those strengthenings. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Sacks

abbrev Space := ℕ → Bool
abbrev Poset := {s : Set Space // Perfect s ∧ s.Nonempty}
abbrev Algebra := Completion Poset

theorem large {C : Set Space} {f : Space → Space} (sub : range f ⊆ C)
    (inj : Function.Injective f) : ¬ C.Countable := by
  have eq : #(range f) = 𝔠 := by
    simpa only [Space,lift_id,mk_arrow,mk_bool,mk_nat,two_power_aleph0] using
      mk_range_eq_of_injective inj
  have h := eq.ge.trans (mk_le_mk_of_subset sub)
  exact fun c => aleph0_lt_continuum.not_ge (h.trans (le_aleph0_iff_set_countable.mpr c))

instance : Nonempty Poset := by
  obtain ⟨C,h,n,_⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable
    (show IsClosed (Set.univ : Set Space) from isClosed_univ)
    (large (f := id) (subset_univ _) Function.injective_id)
  exact ⟨⟨C,h,n⟩⟩

theorem uncountable (p : Poset) : ¬ p.val.Countable := by
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable Space
  obtain ⟨_,s,_,inj⟩ := p.property.1.exists_nat_bool_injection p.property.2
  exact large s inj

/-- A countable cover by closed conditions gives a Boolean cover.
The members of the cover need not form an antichain. -/
theorem cover {J : Type} [Countable J] {p : Poset} {v : J → Poset}
    (sub : p.val ⊆ ⋃ j, (v j).val) : cone p ≤ ⨆ j, cone (v j) := by
  refine cone_le_iSup_iff.mpr fun q qp => ?_
  obtain ⟨j,big⟩ : ∃ j, ¬ (q.val ∩ (v j).val).Countable := by
    by_contra! small
    apply uncountable q
    refine (countable_iUnion small).mono ?_
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (sub (qp hx))
    exact mem_iUnion.mpr ⟨j,hx,hj⟩
  obtain ⟨C,h,n,l⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable
    (q.property.1.closed.inter (v j).property.1.closed) big
  exact ⟨⟨C,h,n⟩,fun _ hx => (l hx).1,j,cone_mono (fun _ hx => (l hx).2)⟩

private theorem fork (p : Poset) :
    ∃ c : Bool → Poset, (∀ b, c b ≤ p) ∧ Disjoint (c false).val (c true).val := by
  obtain ⟨a,b,⟨ha,na,la⟩,⟨hb,nb,lb⟩,d⟩ := p.property.1.splitting p.property.2
  refine ⟨fun x => cond x ⟨b,hb,nb⟩ ⟨a,ha,na⟩,?_,d⟩
  rintro (_|_)
  · exact la
  exact lb

/-- Build a closed intersection containing an injection of Cantor
space, then pass to a nonempty perfect subset by Cantor–Bendixson. -/
theorem fusion_in {M : Set Poset} (split : Poset → Bool → Poset)
    (sub : ∀ r b, split r b ≤ r)
    (apart : ∀ r, Disjoint (split r false).val (split r true).val)
    (children : ∀ r ∈ M, ∀ b, split r b ∈ M)
    {p : Poset} (hp : p ∈ M) (g : ℕ → Poset → Poset)
    (le : ∀ n r, g n r ≤ r) (keep : ∀ n r, r ∈ M → g n r ∈ M) :
    ∃ q ≤ p, ∀ n, ∃ v : List.Vector Bool n → Poset,
      (∀ s, v s ∈ M) ∧ cone q ≤ ⨆ s, cone (g n (v s)) := by
  let T : List Bool → Poset := List.rec (motive := fun _ => Poset) p (fun b l r => split (g l.length r) b)
  have inside (l : List Bool) : T l ∈ M := by
    induction l with
    | nil => exact hp
    | cons b l ih => exact children _ (keep l.length _ ih) b
  let D (l : List Bool) := (T l).val
  have step (l : List Bool) (b : Bool) : D (b :: l) ⊆ (g l.length (T l)).val :=
    sub _ b
  have dis : CantorScheme.Disjoint D := by
    rintro l (_|_) (_|_) ne
    · exact (ne rfl).elim
    · exact apart _
    · exact (apart _).symm
    exact (ne rfl).elim
  have dom (x : Space) : x ∈ (CantorScheme.inducedMap D).1 := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => D (PiNat.res x n)) (fun n => ?_) (fun n => (T _).property.2)
      (T (PiNat.res x 0)).property.1.closed.isCompact
      (fun n => (T (PiNat.res x n)).property.1.closed)
    exact (step (PiNat.res x n) (x n)).trans (le _ _)
  let f (x : Space) := (CantorScheme.inducedMap D).2 ⟨x,dom x⟩
  have inj : Function.Injective f := fun _ _ e =>
    congrArg Subtype.val (dis.map_injective e)
  let V (n : ℕ) (s : List.Vector Bool n) := T s.val
  let U (n : ℕ) := ⋃ s : List.Vector Bool n, (g n (V n s)).val
  let C := p.val ∩ ⋂ n, U n
  have closed : IsClosed C := p.property.1.closed.inter (isClosed_iInter fun n =>
    isClosed_iUnion_of_finite fun s => (g n (V n s)).property.1.closed)
  have inc : range f ⊆ C := by
    rintro _ ⟨x,rfl⟩
    have branch (n : ℕ) : f x ∈ D (PiNat.res x n) :=
      CantorScheme.map_mem (A := D) ⟨x,dom x⟩ n
    refine ⟨branch 0,mem_iInter.mpr fun n => mem_iUnion.mpr
      ⟨⟨PiNat.res x n,PiNat.res_length x n⟩,?_⟩⟩
    have mem := step (PiNat.res x n) (x n) (branch (n+1))
    rw [PiNat.res_length] at mem
    exact mem
  obtain ⟨K,h,nk,l⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable closed (large inc inj)
  exact ⟨⟨K,h,nk⟩,fun _ hx => (l hx).1,fun n =>
    ⟨V n,fun s => inside s.val,cover (fun _ hx => mem_iInter.mp (l hx).2 n)⟩⟩

theorem splitting_rule :
    ∃ split : Poset → Bool → Poset, (∀ r b, split r b ≤ r) ∧
      ∀ r, Disjoint (split r false).val (split r true).val := by
  choose split sub apart using fork
  exact ⟨split,sub,apart⟩

theorem fusion (p : Poset) (g : ℕ → Poset → Poset) (le : ∀ n r, g n r ≤ r) :
    ∃ q ≤ p, ∀ n, ∃ v : List.Vector Bool n → Poset,
      cone q ≤ ⨆ s, cone (g n (v s)) := by
  obtain ⟨split,sub,apart⟩ := splitting_rule
  obtain ⟨q,l,level⟩ := fusion_in split sub apart (fun _ _ _ => mem_univ _)
    (mem_univ p) g le (fun _ _ _ => mem_univ _)
  exact ⟨q,l,fun n => (level n).imp fun _ h => h.2⟩

end Sacks

end InfinitaryCombinatorics.Forcing
