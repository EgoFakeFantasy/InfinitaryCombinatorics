import MorassTwoRankTrace

/-! # Club inclusion of the traces of two ranks

The left trace at i is indexed by an initial part of a row of
size less than θ. Bound the right stages needed for its image at
a single j. At a closure point of these bounds every trace comparison
already holds at that same coordinate. Only the left rows need be narrow.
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

set_predicate TraceIn_d / morassTwoTraceIn_m (D T p i F S q j) in M :=
  ⟪∀ α, RankSeen_d(D,T,p,i,α) → RankSeen_d(F,S,q,j,α)⟫

structure RankComparison (Z : M.Models ZF) (ω θ D P T w p β F Q S v q γ : M.Domain) :
    Prop where
  base : Base Z ω θ
  src : Numbered Z D θ P T w
  dst : Numbered Z F θ Q S v
  narrow : NarrowLevels_d D θ θ
  left : Rd_entry_d p β T
  right : Rd_entry_d q γ S
  le : Le_d β γ

namespace RankComparison
variable (ctx : RankComparison Z ω θ D P T w p β F Q S v q γ)
include ctx

theoremₛ step (it : M.mem i θ) : ∃ j, M.mem j θ ∧ TraceIn_d D T p i F S q j := by
  let I := pairs Z
  have mp := ctx.src.member ctx.left
  have mq := ctx.dst.member ctx.right
  obtain ⟨w',B,c⟩ := ctx.src.cell it
  obtainₛ X, un := ⟪w' ∪ θ⟫
  obtainₛ R, _rel, read := ⟪x, j ∈ X |
    ∀ α, RankPoint_d(D,T,p,i,x,α) → RankSeen_d(F,S,q,j,α)⟫ using I
  obtain ⟨j,jt,all⟩ := ctx.base.stage_of_table un read
    (few_mem Z (ctx.narrow _ it _ _ c)) (by
      intro x _
      by_cases h : ∃ α, RankPoint_d D T p i x α
      · obtain ⟨α,a⟩ := h
        have l := (a.rank ctx.src ctx.left).trans ctx.le (ctx.dst.wo.mem (ctx.dst.level ctx.right))
        obtain ⟨j,jt,m⟩ := rank_seen ctx.dst ctx.right l
        exact ⟨j,jt,fun _ b => a.unique ctx.src mp b ▸ m⟩
      exact ⟨i,it,fun _ a => (h ⟨_,a⟩).elim⟩) (by
      intro _ _ _ _ _ kt jk b α a
      obtain ⟨_,r⟩ := b α a
      exact r.later ctx.dst mq jk kt)
  refine ⟨j,jt,?_⟩
  rintro α ⟨x,r,s,t⟩
  exact all x (ctx.src.point it c ((ctx.src.path (ctx.src.member t)).point s.entry))
    α ⟨r,s,t⟩

theoremₛ club : ∃ C, Oc_club_d θ C ∧ ∀ i, M.mem i C → TraceIn_d D T p i F S q i := by
  let I := pairs Z
  obtainₛ R, _rel, read := ⟪i, j ∈ θ | TraceIn_d(D,T,p,i,F,S,q,j)⟫ using I
  obtain ⟨C,c,close⟩ := ctx.base.closure_points read fun _ it => ctx.step it
  refine ⟨C,c,?_⟩
  intro i ic
  obtain ⟨it,lim,h⟩ := close i ic
  rintro α ⟨_,a⟩
  obtain ⟨k,ki,b⟩ := a.earlier ctx.src (ctx.src.member ctx.left) lim
  obtain ⟨j,ji,s⟩ := h k ki
  obtain ⟨_,r⟩ := s α b
  exact r.later ctx.dst (ctx.dst.member ctx.right) ji it

end RankComparison

end InfinitaryCombinatorics.Jensen.MorassTwo
