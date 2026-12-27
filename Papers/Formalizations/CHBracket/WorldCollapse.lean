import Formalizations.CHBracket.CollectCollapse

/-!
# Recovering members of a transitive cover in any transitive source

Attach the new entry once the graphs for its predecessors have
been collected. The argument does not assume an internal copy of
the well-order of the recursion or a global power-set operation.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

theorem World.adjoin {W : World} {x B : Z} (h : x ∈ W.U) (b : B ∈ W.U) :
    Insert.insert x B ∈ W.U := by
  have e : Insert.insert x B = ZFSet.sUnion ({({x} : Z),B} : Z) := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_insert_iff,ZFSet.mem_sUnion]
    constructor
    · rintro (rfl|a)
      · exact ⟨_,ZFSet.mem_pair.mpr (.inl rfl),ZFSet.mem_singleton.mpr rfl⟩
      exact ⟨_,ZFSet.mem_pair.mpr (.inr rfl),a⟩
    rintro ⟨T,t,m⟩
    rcases ZFSet.mem_pair.mp t with rfl|rfl
    · exact .inl (ZFSet.mem_singleton.mp m)
    exact .inr m
  rw [e]
  exact union (W.two (W.singleton h) b)

namespace Collapse
variable {W : World} {R : Z} {f : Stage κ → Z}

theorem Code.recursion (c : Code f R) (k : K κ ∈ W.U) (r : R ∈ W.U) (i : Stage κ) :
    Reached W R f i := by
  induction i using (InvImage.wf f ZFSet.mem_wf).induction with
  | h i ih =>
    obtain ⟨G,g,v,prev⟩ := c.previous k r i ih
    have m := c.next k r g v i prev
    let H := Insert.insert ((idx i).pair (f i)) G
    have inc : G ⊆ H := fun _ e => ZFSet.mem_insert_iff.mpr (.inr e)
    refine ⟨H,World.adjoin (W.pair (World.down k (entry i)) m) g,?_,
      ZFSet.mem_insert_iff.mpr (.inl rfl)⟩
    intro x hx y hy e
    rcases ZFSet.mem_insert_iff.mp e with l|l
    · obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp l
      constructor
      · intro z hz
        obtain ⟨j,rfl⟩ := c.covers _ _ hz
        exact ⟨_,entry j,(c.relation _ _).mpr hz,inc (prev j hz)⟩
      intro a ha t
      obtain ⟨j,rfl⟩ := entries.mp ha
      have b := (c.relation _ _).mp t
      exact ⟨_,b,inc (prev j b)⟩
    exact v.enlarge inc hx hy l

theorem Code.inside (c : Code f R) (k : K κ ∈ W.U) (r : R ∈ W.U) (i : Stage κ) :
    f i ∈ W.U := by
  obtain ⟨_,g,_,e⟩ := c.recursion k r i
  exact (World.components g e).2

end Collapse

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
