import MorassTwoFoldIndex

/-! # The endpoint arrows read the vertical column ranks

The agreement is on actual internal graphs. It holds for every
horizontal completion and every enumeration of the columns.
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

set_predicate ReadsColumns_d / morassTwoReadsColumns_m (p J K T) in M :=
  ⟪∀ i ∈ J, ∀ x f, rd_entry0_sat_l(i,x,p) → rd_entry0_sat_l(x,f,K) →
    ∀ u y, rd_entry0_sat_l(u,y,f) ↔ AtColumn_d(T,i,u,y)⟫

namespace Fold
variable (chain : Fold Z D N U V H p J S R)
include chain

theoremₛ point (paths : Carriers_d D N S R P) (num : Enumeration_d D P B w)
    (idx : FoldIndex_d D U p N J S R B T) (m : M.mem i J) (ix : Rd_entry_d i x p)
    (rec' : Records_d D N S R B x f) (l : Pt_d D x u) :
    ∃ y, Rd_entry_d u y f ∧ AtColumn_d T i u y := by
  obtain ⟨q,h,xu⟩ := chain.line.carried (chain.mark m ix) l
  obtain ⟨r,a,iu⟩ := chain.col.column ⟨x,ix,l⟩
  obtain ⟨y,_,qy⟩ := num.1.2.1 _ ((paths _).mpr ⟨x,h⟩)
  have d : LinkedColumn_d D U p N J S R r q := ⟨a,i,m,x,u,ix,iu,h,xu⟩
  exact ⟨y,rec' _ _ _ h xu qy,r,iu,(idx _ _).mpr ⟨q,d,qy⟩⟩

theoremₛ read (e : TransportEnd_d κ D N S R L F K) (rank : ColumnRank_d D U p T v) :
    (∃ A, Cell_d F N v A) ∧ ReadsColumns_d p J K T := by
  have ctx := e.completed chain.line
  obtain ⟨_,_,_,_,_,_,paths,num,add,reg,_⟩ := e
  have ow := (ctx.front.row ctx.tj add.last).1
  obtain ⟨rfl,idx⟩ := chain.index_eq paths ow num rank
  refine ⟨⟨_,add.last⟩,?_⟩
  intro i m x f ix d u y
  have rec' := ((reg x f).mp d).2.2
  constructor
  · intro h
    obtain ⟨_,_,a,t⟩ := (ctx.front.bounds ctx.tj (ctx.last d) h).1
    have b := (ctx.keep _ (chain.col.inside ix) _ _).mp a
    obtain ⟨_,l,w⟩ := chain.point paths num idx m ix rec' ⟨_,_,b,t⟩
    exact ctx.front.value ctx.tj (ctx.last d) l h ▸ w
  intro h
  obtain ⟨_,iz,l⟩ := rank.source h
  obtain rfl := chain.col.path.eq ix iz
  obtain ⟨_,a,b⟩ := chain.point paths num idx m ix rec' l
  exact rank.single Z b h ▸ a

end Fold

end InfinitaryCombinatorics.Jensen.MorassTwo
