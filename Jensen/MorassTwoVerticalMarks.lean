import MorassTwoTwinWindow
import MorassTwoMarkedSites

/-! # Markings on vertical point actions

A marked comparison along an upper leg need not be a horizontal
morass map. Keep its square and the actual point action, with no
assumption on jumps inherited from lower coordinates.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

set_predicate VerticalArc_d / morassTwoVerticalArc_m (D U i x f j y g t) in M :=
  ⟪∃ m h, Leg_d(U,i,j,m) ∧ PointGraph_d(D,x,y,m,h) ∧ MarkPullback_d(t,f,g,h)⟫

set_predicate VerticalMarks_d / morassTwoVerticalMarks_m (D U J P A δ) in M :=
  ⟪Formula.satisfies_isOrdinal_iff(δ) ∧ SingleValued_d(A) ∧
    (∀ i ∈ J, ∃ x σ f b, MarkSite_d(P,A,i,x,σ,f,b)) ∧
    (∀ i x σ f b, MarkSite_d(P,A,i,x,σ,f,b) →
      Formula.satisfies_isOrdinal_iff(σ) ∧ RowMark_d(D,x,σ,f) ∧ Arrow_d(σ,δ,b)) ∧
    ∀ i j x y σ β f g b c, MarkSite_d(P,A,i,x,σ,f,b) → MarkSite_d(P,A,j,y,β,g,c) →
      i ∈ j → ∃ t, Arrow_d(σ,β,t) ∧ Product_d(t,c,b) ∧ VerticalArc_d(D,U,i,x,f,j,y,g,t)⟫

theoremₛ TwinChange_d.arcs (h₀ : TwinChange_d D U i j x y z w f g p q s t)
    (ctx : UpperDiagram Z D N U H) (jh : M.mem j H) :
    VerticalArc_d D U i x f j y g s ∧ VerticalArc_d D U i z p j w q t := by
  obtain ⟨k,_,_,_,e,d,_,v,_,_,one,_,next,joint,pg,_,_,_,a,b⟩ := h₀
  have kh := ctx.ord.transitive _ jh _ next.1.1
  have yn := one.action.dest ctx kh
  have leg := one.2.1
  obtain ⟨_,_,cx⟩ := ctx.low.cell (ctx.low.down yn leg.1)
  obtain ⟨_,_,cy⟩ := ctx.low.cell yn
  obtain ⟨l,r,_,_,_,_,_,_,_,m,h,_⟩ := joint
  exact ⟨⟨e,d,l,⟨m.level h.2.2.2.1,r,_,_,_,_,cx,cy,ctx.low.arrow yn cx cy leg⟩,a.1,a.2.1⟩,
    e,v,l,pg,b.1⟩

theoremₛ VerticalMarks_d.data (h₀ : VerticalMarks_d D U J P A δ)
    (a₀ : MarkSite_d P A i x σ f b) :
    M.IsOrdinal σ ∧ RowMark_d D x σ f ∧ Arrow_d σ δ b :=
  h₀.2.2.2.1 _ _ _ _ _ a₀

end InfinitaryCombinatorics.Jensen.MorassTwo
