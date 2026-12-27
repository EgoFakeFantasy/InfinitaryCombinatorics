import MorassTwoBranchGaps

/-! # Comparing horizontal maps along one upper leg

Both maps may have been recorded with different witnesses. Agreement
through the larger of the two coordinates permits the use of one rail
for the whole family.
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

set_predicate BranchAction_d / morassTwoBranchAction_m (D U j) in M :=
  ⟪∀ i x z y w m f g, Rail_d(U,i,x,z,j,y,w,m) → Rung_d(D,U,i,x,z,f,j,y,w,g) →
    (∀ e r t, Rung_d(D,U,i,x,z,e,j,y,w,r) →
      (FirstDifference_d(g,r,t) ↔ ∃ s, Point_d(m,x,s,t) ∧ FirstDifference_d(f,e,s))) ∧
    ∀ s t, Point_d(m,x,s,t) → ArrowGap_d(f,s) → ArrowGap_d(g,t)⟫

theoremₛ UpperDiagram.branch_action (ctx : UpperDiagram Z D N U H)
    (ln : M.IsLimitOrdinal N) (jh : M.mem j H) : BranchAction_d D U j := by
  intro i x z y w m f g rail p
  obtain ⟨a,A,ci,za⟩ := rail.2.2.1
  obtain ⟨b,B,cj⟩ := ctx.stages.1.cell jh
  have ih := ctx.ord.transitive _ jh _ rail.1.1
  have frame : GapFrame Z D N a b m := ⟨ctx.low,ln,ctx.bound _ ih _ _ ci,
    ctx.bound _ jh _ _ cj,(ctx.stages.row jh cj).map ci rail.1⟩
  have tracks := ctx.tracks ln jh _ rail.1.1 _ _ _ ci rail.1
  have sq : SquareLeg_d D a m x z y w f g :=
    ⟨.inr za,p.1,rail.2.2.2.1,rail.2.2.2.2,p.image ctx jh rail⟩
  refine ⟨?_,fun _ _ => frame.push_gap tracks za sq⟩
  intro e r t q
  have sq' : SquareLeg_d D a m x z y w e r :=
    ⟨.inr za,q.1,rail.2.2.2.1,rail.2.2.2.2,q.image ctx jh rail⟩
  refine (frame.first_preimage tracks za sq sq').trans ⟨?_,?_⟩
  · rintro ⟨_,_,u,d⟩
    exact ⟨_,u,d⟩
  rintro ⟨_,u,d⟩
  obtain ⟨_,_,v,_⟩ := d.1
  exact ⟨_,(ctx.low.bounds (frame.source sq.1) p.1 v).1,u,d⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
