import Formalizations.CHBracket.HostPairing

/-!
# Internal witnesses for a well-founded recursion

Indices may repeat values. A partial graph suffices if the predecessors
of each of its entries map onto the members of the value. Every such
graph agrees with the external recursion by well-founded induction.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace Collapse
variable {W : World} {R G : Z}

/-- The enumeration can have repetitions, but its range must be transitive. -/
structure Code (f : Stage κ → Z) (R : Z) : Prop where
  covers : ∀ i, ∀ z ∈ f i, ∃ j, f j = z
  relation : ∀ i j, (idx i).pair (idx j) ∈ R ↔ f i ∈ f j

def Valid (W : World) (k R G : Z) : Prop :=
  ∀ x ∈ k, ∀ y ∈ W.U, ZFSet.pair x y ∈ G →
    (∀ z ∈ y, ∃ a ∈ k, ZFSet.pair a x ∈ R ∧ ZFSet.pair a z ∈ G) ∧
    (∀ a ∈ k, ZFSet.pair a x ∈ R → ∃ z ∈ y, ZFSet.pair a z ∈ G)

def checkGraph : Test 3 :=
  .allIn 1 (.all (.thenP (.edge 2 1 0) (.both
    (.allIn 0 (.exIn 4 (.both (.edge 6 0 3) (.edge 4 0 1))))
    (.allIn 3 (.thenP (.edge 5 0 2) (.exIn 1 (.edge 4 1 0)))))))

theorem checked (k R G : Z) : checkGraph.eval W ![G,k,R] ↔ Valid W k R G := Iff.rfl

variable {f : Stage κ → Z}

theorem Code.unique (c : Code f R) (v : Valid W (K κ) R G) (i : Stage κ)
    {y} (hy : y ∈ W.U) (e : (idx i).pair y ∈ G) : y = f i := by
  induction i using (InvImage.wf f ZFSet.mem_wf).induction generalizing y with
  | h i ih =>
    obtain ⟨l,r⟩ := v _ (entry i) _ hy e
    apply ZFSet.ext
    intro z
    constructor
    · intro t
      obtain ⟨x,hx,a,b⟩ := l _ t
      obtain ⟨j,rfl⟩ := entries.mp hx
      have m := (c.relation j i).mp a
      rwa [ih j m (World.down hy t) b]
    intro t
    obtain ⟨j,rfl⟩ := c.covers _ _ t
    obtain ⟨z,hz,q⟩ := r _ (entry j) ((c.relation j i).mpr t)
    exact ih j t (World.down hy hz) q ▸ hz

theorem Valid.enlarge {G' : Z} (v : Valid W (K κ) R G) (m : G ⊆ G')
    {x y} (hx : x ∈ K κ) (hy : y ∈ W.U) (a : ZFSet.pair x y ∈ G) :
    (∀ z ∈ y, ∃ b ∈ K κ, ZFSet.pair b x ∈ R ∧ ZFSet.pair b z ∈ G') ∧
    (∀ b ∈ K κ, ZFSet.pair b x ∈ R → ∃ z ∈ y, ZFSet.pair b z ∈ G') := by
  obtain ⟨l,r⟩ := v _ hx _ hy a
  constructor
  · intro z hz
    obtain ⟨b,u,t,p⟩ := l _ hz
    exact ⟨b,u,t,m p⟩
  intro b hb e
  obtain ⟨z,u,p⟩ := r _ hb e
  exact ⟨z,u,m p⟩

theorem join {B : Z} (v : ∀ G ∈ B, Valid W (K κ) R G) :
    Valid W (K κ) R B.sUnion := by
  intro x hx y hy a
  obtain ⟨G,h,e⟩ := ZFSet.mem_sUnion.mp a
  exact (v _ h).enlarge (fun _ t => ZFSet.mem_sUnion.mpr ⟨_,h,t⟩) hx hy e

end Collapse

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
