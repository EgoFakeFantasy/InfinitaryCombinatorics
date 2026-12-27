import MorassTwoMarkedLine

/-! # Marking the transport by the common ordinal

A label z of the common order is placed at the physical value of
its preimage. Both the physical row and the associated site are
recovered from the selected coordinate.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

set_predicate MarkLabels_d / morassTwoMarkLabels_m (P A G) in M :=
  ⟪∀ i x σ f b, MarkSite_d(P,A,i,x,σ,f,b) → ∀ z u, Cell_d(G,x,z,u) ↔
    ∃ d, rd_entry0_sat_l(d,z,b) ∧ rd_entry0_sat_l(d,u,f)⟫

theoremₛ MarkLine.labels (ctx : MarkLine Z D N U H J P A δ S R) :
    ∃ G, MarkLabels_d P A G := by
  let I := pairs Z
  obtain ⟨W,bound⟩ := path_bound Z D
  obtainₛ Y, pair := ⟪δ × W⟫ using I
  obtainₛ X, box := ⟪S × Y⟫ using I
  obtainₛ G, read := ⟪t ∈ X | ∃ i x σ f b d z u r,
    MarkSite_d(P,A,i,x,σ,f,b) ∧ rd_entry0_sat_l(d,z,b) ∧ rd_entry0_sat_l(d,u,f) ∧
    kpair_sat_l(r,z,u) ∧ kpair_sat_l(t,x,r)⟫
  refine ⟨G,?_⟩
  intro i x σ f b p z u
  constructor
  · rintro ⟨_,⟨_,k,h⟩,l⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,q,d,e,r,s⟩ := (read _).mp h
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M k s
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M l r
    obtain rfl := ctx.cone.1.source Z ctx.up.ord p.1 q.1
    obtain ⟨_,rfl,rfl,rfl⟩ := ctx.cone.eq p q
    exact ⟨_,d,e⟩
  rintro ⟨d,a,e⟩
  obtain ⟨_,⟨_,_,c,af⟩,ab⟩ := ctx.data p
  obtain ⟨r,k⟩ := I.total z u
  obtain ⟨t,l⟩ := I.total x r
  have uw := bound _ _ (show Pt_d D x u from ⟨_,_,c,(af.fn.bound_l e).2⟩)
  have ry := (pair _).mpr ⟨z,(ab.fn.bound_l a).2,u,uw,k⟩
  have tx := (box _).mpr ⟨x,ctx.mark p,r,ry,l⟩
  exact ⟨r,⟨t,l,(read _).mpr ⟨tx,i,x,σ,f,b,d,z,u,r,p,a,e,k,l⟩⟩,k⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
