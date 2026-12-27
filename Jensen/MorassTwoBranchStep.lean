import MorassTwoBranchSource

/-! # One upper step tracks first differences

Use the right action up to its declared domain and read fixed
inputs directly on a left leg. Equality of upper embeddings is only
needed on the old diagram.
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

theoremₛ TracksDifference_d.congr (h : TracksDifference_d D a m) (oa : M.IsOrdinal a)
    (em : Embedding_d D a b m) (en' : Embedding_d D a b n)
    (eq : Equal_d D a n m) : TracksDifference_d D a n := by
  intro j ja i u v f g e r t p q first
  have ia : Le_d i a := .inr (oa.transitive _ ja _ p.2.1.1)
  have iu := eq.1 _ _ ia p.2.2.1
  have jv := eq.1 _ _ p.1 p.2.2.2.1
  obtain ⟨_,lab,pt⟩ := h _ ja _ _ _ _ _ _ _ _
    ⟨p.1,p.2.1,iu,jv,eq.2.2 _ _ _ _ p.1 p.2.1 p.2.2.2.2⟩
    ⟨q.1,q.2.1,iu,jv,eq.2.2 _ _ _ _ q.1 q.2.1 q.2.2.2.2⟩ first
  exact ⟨_,lab,(eq.symm en' em oa).2.1 _ _ _ ia lab pt⟩

theoremₛ UpperDiagram.branch_successor (ctx : UpperDiagram Z D N U H)
    (ln : M.IsLimitOrdinal N) (kh : M.mem k H) (s : M.SuccessorOf k i)
    (ci : Cell_d U i a A) (p : Leg_d U i k m) : TracksDifference_d D a m := by
  obtain ⟨_,_,ck⟩ := ctx.stages.1.cell kh
  have an' := ctx.bound _ (ctx.ord.transitive _ kh _ p.1) _ _ ci
  have bn := ctx.bound _ kh _ _ ck
  have row := ctx.stages.row kh ck
  obtain ⟨_,_,_,l,right,cases⟩ := row.step s ci
  rcases cases _ p with eq|⟨_,left⟩
  · have frame : GapFrame Z D N a _ _ := ⟨ctx.low,ln,an',bn,row.map ci l⟩
    exact (frame.right_differences right).congr (ctx.low.ord.mem an') frame.em (row.map ci p) eq
  have frame : GapFrame Z D N a _ m := ⟨ctx.low,ln,an',bn,row.map ci p⟩
  intro j _ x _ _ _ _ _ _ _ q _ first
  obtain ⟨_,_,ty,_⟩ := first.1
  exact frame.fixed_hit q left.2.1 (frame.old q)
    (ctx.low.bounds (frame.target q.1 q.2.2.2.1) (frame.image q) ty).1

end InfinitaryCombinatorics.Jensen.MorassTwo
