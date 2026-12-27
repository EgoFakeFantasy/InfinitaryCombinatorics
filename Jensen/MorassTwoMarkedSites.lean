import MorassTwoChangeLaw

/-! # Sites in a directed system of marked comparisons

At a selected upper stage i, the record gives a physical coordinate x,
an ordinal σ, a marking f of the labels on x, and a comparison b from
σ into a common ordinal δ. Only the abstract comparisons are required
to cover δ.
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

set_predicate MarkSite_d / morassTwoMarkSite_m (P A i x σ f b) in M :=
  ⟪rd_entry0_sat_l(i,x,P) ∧ ∃ r, Cell_d(A,i,σ,r) ∧ kpair_sat_l(r,f,b)⟫

set_predicate MarkCone_d / morassTwoMarkCone_m (D N U H J P A δ) in M :=
  ⟪Climb_d(H,N,J,P) ∧ SingleValued_d(A) ∧
    (∀ i ∈ J, ∃ x σ f b, MarkSite_d(P,A,i,x,σ,f,b)) ∧
    (∀ i x σ f b, MarkSite_d(P,A,i,x,σ,f,b) →
      Formula.satisfies_isOrdinal_iff(σ) ∧ RowMark_d(D,x,σ,f) ∧ Arrow_d(σ,δ,b)) ∧
    (∀ i j x y σ β f g b c, MarkSite_d(P,A,i,x,σ,f,b) → MarkSite_d(P,A,j,y,β,g,c) →
      i ∈ j → ∃ t, Arrow_d(σ,β,t) ∧ Product_d(t,c,b) ∧ Change_d(D,U,i,x,f,j,y,g,t)) ∧
    ∀ z ∈ δ, ∃ i x σ f b d, MarkSite_d(P,A,i,x,σ,f,b) ∧ rd_entry0_sat_l(d,z,b)⟫

theoremₛ MarkSite_d.unique (p₀ : Arrow_d J N P) (a : SingleValued_d A)
    (a₀ : MarkSite_d P A i x σ f b) (b₀ : MarkSite_d P A i y β g c) :
    x = y ∧ σ = β ∧ f = g ∧ b = c := by
  obtain ⟨r,_,⟨_,u,v⟩,p⟩ := a₀
  obtain ⟨s,_,⟨_,l,m⟩,q⟩ := b₀
  obtain rfl := a _ _ _ u l
  obtain ⟨e,rfl⟩ := kpair_injective_l M v m
  exact ⟨p₀.eq r s,e,kpair_injective_l M p q⟩

namespace MarkCone_d
variable (cone : MarkCone_d D N U H J P A δ)
include cone

theoremₛ site (e : Rd_entry_d i x P) : ∃ σ f b, MarkSite_d P A i x σ f b := by
  obtain ⟨_,_,_,_,s₀⟩ := cone.2.2.1 _ (cone.1.1.fn.bound_l e).1
  obtain rfl := cone.1.1.eq e s₀.1
  exact ⟨_,_,_,s₀⟩

theoremₛ eq (a₀ : MarkSite_d P A i x σ f b) (b₀ : MarkSite_d P A i y β g c) :
    x = y ∧ σ = β ∧ f = g ∧ b = c :=
  MarkSite_d.unique cone.1.1 cone.2.1 a₀ b₀

theoremₛ shift : Shift_d U H N J P := by
  refine ⟨cone.1,?_⟩
  intro i j x y ix jy ij
  obtain ⟨_,_,_,p⟩ := cone.site ix
  obtain ⟨_,_,_,q⟩ := cone.site jy
  obtain ⟨_,_,_,_,m,_⟩ := cone.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ p q ij
  exact m.1

end MarkCone_d

end InfinitaryCombinatorics.Jensen.MorassTwo
