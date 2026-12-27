import MorassTwoApproachingCuts

/-! # Transporting a split of a horizontal arrow

Use a single upper embedding for the two factors and their
product. Its action at the middle level sends each gap of the
second factor to a gap of the transported second factor.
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

set_predicate SplitImage_d / morassTwoSplitImage_m (D U j y r w f g k a b ξ e t m) in M :=
  ⟪Level_d(m,y,a) ∧ Level_d(m,r,b) ∧ Image_d(m,y,r,f,e) ∧ Rail_d(U,j,r,w,k,b,ξ,m) ∧
    Rung_d(D,U,j,r,w,g,k,b,ξ,t)⟫

theoremₛ TailFactor_d.transport (factor : TailFactor_d D y w d r f g)
    (ctx : UpperDiagram Z D N U H) (kh : M.mem k H) (rail : Rail_d U j y w k a ξ m)
    (carry : Rung_d D U j y w d k a ξ n) :
    ∃ b e t, TailFactor_d D a ξ n b e t ∧ SplitImage_d D U j y r w f g k a b ξ e t m := by
  obtain ⟨_,_,cj,wc⟩ := rail.2.2.1
  obtain ⟨_,_,ck⟩ := ctx.stages.1.cell kh
  have em := (ctx.stages.row kh ck).map cj rail.1
  have jh := ctx.ord.transitive _ kh _ rail.1.1
  have rc := (ctx.stages.ord jh cj).transitive _ wc _ factor.2.1.1
  obtain ⟨b,_,rb,_⟩ := em.fn.level (.inr rc)
  obtain ⟨e,one,u,_⟩ := em.fn.image (.inr rc) rail.2.2.2.1 rb factor.1
  obtain ⟨t,two,v,_⟩ := em.fn.image (.inr wc) rb rail.2.2.2.2 factor.2.1
  have endRail : Rail_d U j r w k b ξ m := ⟨rail.1,factor.2.1.1,rail.2.2.1,rb,rail.2.2.2.2⟩
  have mul := em.2.2.1 _ _ _ _ _ _ _ _ _ (.inr wc) factor.1 factor.2.1 carry.1
    factor.2.2 u v (carry.image ctx kh rail)
  exact ⟨b,e,t,⟨one,two,mul⟩,rail.2.2.2.1,rb,u,endRail,factor.2.1,two,m,endRail,v⟩

theoremₛ SplitImage_d.gap (im : SplitImage_d D U j y r w f g k a b ξ e t m)
    (ctx : UpperDiagram Z D N U H) (kh : M.mem k H) (br : BranchAction_d D U k)
    (leg : Leg_d D y r f) (carry : Leg_d D a b e)
    (yu : Point_d m y u v) (ux : Rd_entry_d u x f) (vz : Rd_entry_d v z e)
    (gap : ArrowGap_d g x) : ArrowGap_d t z := by
  obtain ⟨_,rb,first,rail,last⟩ := im
  obtain ⟨_,_,cj,wc⟩ := rail.2.2.1
  obtain ⟨_,_,ck⟩ := ctx.stages.1.cell kh
  have em := (ctx.stages.row kh ck).map cj rail.1
  have rc := (ctx.stages.ord (ctx.ord.transitive _ kh _ rail.1.1) cj).transitive _ wc _ rail.2.1
  have bn := ctx.low.down (ctx.low.down (ctx.bound _ kh _ _ ck)
    (em.lt wc rail.2.2.2.2)) last.2.1.1
  obtain ⟨_,_,xz,_⟩ := em.fn.point (.inr rc) rb
    (ctx.low.bounds (ctx.low.down (ctx.bound _ (ctx.ord.transitive _ kh _ rail.1.1) _ _ cj)
      rc) leg ux).2
  exact (br _ _ _ _ _ _ _ _ rail last).2 _ _ (ctx.low.value bn carry
    (em.2.2.2 _ _ _ _ _ _ _ _ (.inr rc) leg ux first yu xz) vz ▸ xz) gap

end InfinitaryCombinatorics.Jensen.MorassTwo
