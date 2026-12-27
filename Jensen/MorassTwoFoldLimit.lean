import MorassTwoFoldRegistry

/-! # The first new coordinate of any induced lift

The same table is used in three places. Its column entries are the
values of the horizontal terminal maps, and its width is the ordinal
assigned to the matched paths.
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

set_predicate LinkedRow_d / morassTwoLinkedRow_m (κ D U p N J S R C F Q K) in M :=
  ⟪MarkedEnd_d(κ,D,N,S,R,C,F,K) ∧ ∃ w A T,
    Cell_d(F,N,w,A) ∧ Cell_d(Q,N,w,T) ∧ ColumnRank_d(D,U,p,T,w) ∧ ReadsColumns_d(p,J,K,T)⟫

theoremₛ LimitProjection.linked (ctx : LimitProjection Z D N U V H L θ)
    (anc : Ancestors_d V H N p) (rows : FoldRows_d D U H p N J S R)
    (bounds : RowBounds_d D S R) (bn : M.SuccessorOf C N)
    (ind : InducedLimit_d D U V H θ Q E A) (front : Stage Z F G)
    (tg : M.mem θ G) (copy : Copies_d θ E F) (width : NarrowLevels_d F G κ) :
    ∃ K, LinkedRow_d κ D U p N J S R C F Q K := by
  have lim : FoldLimit Z D N U V H L θ p J S R Q E :=
    ⟨⟨⟨ctx,ind.1⟩,ind.2.1⟩,anc,rows⟩
  obtain ⟨_,_,_,_,_,h⟩ := lim.number
  obtain ⟨K,marked,read⟩ := h.registry bounds bn front tg copy width
  exact ⟨K,marked,_,_,_,(copy _ h.nt _ _).mpr h.lastCell,h.rankCell,h.column_rank,read⟩

theoremₛ SmallLift_d.linked (h : SmallLift_d (pairs Z) κ D U V H θ G W Q E A F T)
    (ctx : LimitProjection Z D N U V H L θ)
    (anc : Ancestors_d V H N p) (rows : FoldRows_d D U H p N J S R)
    (bounds : RowBounds_d D S R) (bn : M.SuccessorOf C N) :
    ∃ K, LinkedRow_d κ D U p N J S R C F Q K := by
  have tower := h.2.2.2.2
  have st : Stage Z F G :=
    ⟨KP.successor_isOrdinal (ZF.modelsKP Z) ctx.target tower.2.1,tower.2.2.1⟩
  exact ctx.linked anc rows bounds bn h.1 st tower.2.1.predecessor_mem
    (h.2.1.copy Z ctx.target).same tower.2.2.2.1

end InfinitaryCombinatorics.Jensen.MorassTwo
