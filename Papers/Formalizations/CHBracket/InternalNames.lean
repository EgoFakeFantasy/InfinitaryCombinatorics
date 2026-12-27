import Formalizations.CHBracket.InternalFilter

/-!
# Hereditary names and internally supported names

For a transitive ground, well-founded induction on the child relation
identifies hereditary names with names admitting a support in the ground.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey
open InfinitaryCombinatorics.Forcing.Boolean
namespace SetForcing
open YesMetaZFC.Model.Forcing.Internal
variable {G N : TransitiveModel}


namespace Poset

variable (Q : Poset G) (zf : G.model.Models ZF)
include zf

theorem name_iff (t : G.model.Domain) :
    Name_d G.model Q.carrier t ↔ IsName Q.P t.val := by
  have aux (x : 𝕍) : ∀ k : x ∈ G.V, Name_d G.model Q.carrier ⟨x,k⟩ ↔ IsName Q.P x := by
    induction x using wf.induction with
    | h x ih =>
      intro k
      refine (name_unfold_l G.model (name_ops_l G.model zf) Q.carrier ⟨x,k⟩).trans ?_
      constructor
      · intro h
        constructor
        · intro z m
          obtain ⟨s,p,j,r,_⟩ := h ⟨_,descend k m⟩ m
          exact ⟨s.val,p.val,r,(ground_kpair _ _ _).mp j⟩
        intro y p e
        obtain ⟨s,b,j,_,r⟩ := h ⟨_,descend k e⟩ e
        have eq : y = s.val := (ZFSet.pair_inj.mp ((ground_kpair _ _ _).mp j)).1
        rw [eq]
        exact (ih s.val ⟨p,eq ▸ e⟩ s.property).mp r
      intro n z m
      cases n with
      | intro _ labels children =>
        obtain ⟨y,p,hp,e⟩ := labels z.val m
        have a : ZFSet.pair y p ∈ x := e ▸ (show z.val ∈ x from m)
        have b := coords k a
        exact ⟨⟨_,b.1⟩,⟨_,b.2⟩,(ground_kpair _ _ _).mpr e,hp,
          (ih y ⟨p,a⟩ b.1).mpr (children _ _ a)⟩
  exact aux t.val t.property

end Poset
end SetForcing
end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
