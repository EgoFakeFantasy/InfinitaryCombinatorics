import Formalizations.CHBracket.GenericNames

/-!
# Comparing the two valuations

Reading the labelled pairs of any ground set and then evaluating the
resulting Boolean tree agrees with direct recursive valuation in the
transitive collapse. In the reverse direction all required sets have
hereditary names on the positive cone.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey
open InfinitaryCombinatorics.Forcing.Boolean
namespace SetForcing
variable {A : Type} [CompleteBooleanAlgebra A] {G : Ground}

theorem read_value (h : PairClosed G.X) (U : Point A) (x : G.X) (t : 𝕍) :
    t ∈ value (filterSet G U) (G.col x) ↔
      ∃ (y : G.X) (a : conditions G A), ZFSet.pair y.val (labels A a.val) ∈ x.val ∧
        U.holds a.val ∧ value (filterSet G U) (G.col y) = t := by
  rw [value_iff]
  constructor
  · rintro ⟨z,p,k,m,rfl⟩
    obtain ⟨a,u,rfl⟩ := (filter_iff _ _).mp m
    obtain ⟨y,v,r,rfl,e⟩ := Ground.read_pair h x k
    have q : v = marked a := G.inj e
    exact ⟨y,a,by subst v;exact r,u,rfl⟩
  rintro ⟨y,a,p,u,rfl⟩
  exact ⟨_,_,(Ground.pair_mem h y (marked a) x).mpr p,(filter_iff _ _).mpr ⟨a,u,rfl⟩,rfl⟩

namespace Linked
variable {E : Evaluation G A} (h : Linked E)

def convert (x : G.X) : E.S := ⟨_,h.trees _ x.property⟩

theorem commute (x : G.X) :
    E.val (h.convert x) = value (filterSet G E.U) (G.col x) := by
  induction x using (InvImage.wf (fun t : G.X => t.val) wf).induction with
  | h x ih =>
    apply ZFSet.ext
    intro t
    rw [read_value h.order.pair]
    constructor
    · intro m
      obtain ⟨i,p,k,u,rfl⟩ := (E.edge_mem _ _).mp m
      let a : SetForcing.conditions G A := ⟨(tree A x.val).weight i,by
        rw [h.conditions] at k
        exact k⟩
      obtain ⟨z,t,r,b⟩ := h.pick _ x.property _ a.property _ p
        ((tree_iff x.val ((tree A x.val).child i) a.val).mp ⟨i,rfl,rfl⟩)
      let y : G.X := ⟨z,t⟩
      exact ⟨y,a,r,u,(ih y ⟨_,r⟩).symm.trans (congrArg E.val (Subtype.ext b))⟩
    rintro ⟨y,a,m,u,rfl⟩
    obtain ⟨i,p,w⟩ := (tree_iff x.val (tree A y.val) a.val).mpr ⟨_,m,rfl⟩
    refine (E.entries _ _).mpr ⟨h.convert y,?_,ih y ⟨_,m⟩⟩
    have q := child_mem E.U (tree A x.val) i (w.symm ▸ u)
    rw [p] at q
    exact q

theorem reconstruct (y : E.S) :
    value (filterSet G E.U) (G.col ⟨_,h.names _ y.property⟩) = E.val y := by
  rw [← h.commute]
  apply E.same
  exact ((E.U.eq _ _).mpr (E.U.mono E.U.top (recode y.val).symm.le)).symm

theorem range_iff (x : 𝕍) :
    x ∈ E.result.V ↔ ∃ z ∈ G.result.V, IsName h.order.P z ∧ value (filterSet G E.U) z = x := by
  constructor
  · intro t
    obtain ⟨y,rfl⟩ := ZFSet.mem_range.mp t
    let a : E.S := y
    exact ⟨_,(G.part.val ⟨_,h.names _ a.property⟩).property,
      ordinary_isName h.order a.val (h.names _ a.property),h.reconstruct a⟩
  rintro ⟨z,t,_,rfl⟩
  obtain ⟨y,rfl⟩ := ZFSet.mem_range.mp t
  exact ZFSet.mem_range.mpr ⟨_,h.commute y⟩

include h in
theorem extends_ground : Extends G.result E.result := by
  refine ⟨h.order.poset E.U,filterSet G E.U,h.order.generic E.U h.generic,?_,h.range_iff⟩
  · exact ZFSet.mem_range.mpr ⟨⟨_,h.dot⟩,generic_value E h.conditions h.dot⟩

end Linked
end SetForcing
end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
