import Formalizations.CHBracket.GroundEntries

/-!
# The same generic filter for both notions of density

A dense set below a given condition can be enlarged by adding incompatible
conditions. Directedness rules out the latter when the filter contains the
given condition.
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

variable {Q : Poset G} {g : 𝕍}

theorem hit (gen : IsGeneric Q g) {D : G.model.Domain}
    (d : Dense_set_d G.model Q.carrier Q.relation Q.carrier D) :
    ∃ q, holds G g q ∧ G.model.mem q D := by
  have dense : Dense Q D.val := by
    constructor
    · intro x hx
      exact (d.1 ⟨x,descend D.property hx⟩ hx).1
    intro x hx
    let a : G.model.Domain := ⟨x,descend Q.internal.1 hx⟩
    obtain ⟨r,h,k⟩ := d.2 a hx (Q.nz a hx)
    exact ⟨r.val,k,(ground_entry _ _ _).mp h.2.2⟩
  obtain ⟨x,k,t⟩ := gen.meets _ D.property dense
  exact ⟨⟨x,descend D.property t⟩,k,t⟩

theorem internal_filter (zf : G.model.Models ZF) (gen : IsGeneric Q g) :
    Generic_d G.model Q.carrier Q.relation Q.carrier (holds G g) := by
  have inside : ∀ x ∈ g, x ∈ G.V := fun _ t => descend Q.internal.1 (gen.subset t)
  have proper (x : G.model.Domain) (u : holds G g x) :
      G.model.mem x Q.carrier ∧ x ≠ Q.carrier := ⟨gen.subset u,Q.nz x (gen.subset u)⟩
  have directed (x y) (h : holds G g x) (k : holds G g y) :
      ∃ z, holds G g z ∧ Entry_d G.model z x Q.relation ∧ Entry_d G.model z y Q.relation := by
    obtain ⟨z,u,v,w⟩ := gen.directed _ h _ k
    exact ⟨⟨_,inside z u⟩,u,(ground_entry _ _ _).mpr v,(ground_entry _ _ _).mpr w⟩
  refine ⟨proper,?_,fun _ _ k _ e => gen.upward _ k _ ((ground_entry _ _ _).mp e),directed,?_⟩
  · obtain ⟨x,t⟩ := gen.nonempty
    exact ⟨⟨_,inside x t⟩,t⟩
  intro p hp D hd
  obtain ⟨E,d,f⟩ := dense_globalize_l zf Q.order (proper p hp).1 hd
  obtain ⟨q,hq,e⟩ := hit gen d
  rcases ((f q).mp e).2.2 with neg|k
  · obtain ⟨r,hr,a,b⟩ := directed q p hq hp
    exact False.elim (neg ⟨r,⟨(proper _ hr).1,(proper _ hr).2,a⟩,b⟩)
  exact ⟨q,hq,k.2⟩

end Poset
end SetForcing
end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
