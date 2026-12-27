import MorassTwoGapCofinality
import MorassTwoLevelProjection

/-! # The cofinality of the right level on a two-coordinate run

At a limit of sites, every projected arrow reaching the right
level has a gap at its preimage. This computes the cofinality of
the level without assuming a relation between the two clocks.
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

namespace AnchorEnd
variable (ctx : AnchorEnd Z κ θ B a r P Γ Λ F V k b g ξ q)
include ctx

theoremₛ right_gap (lim : M.IsLimitOrdinal Γ) (kh : M.mem k H)
    (view : Projects_d V W H) (st : Stage Z W H) : PermanentGap_d W k ξ := by
  intro o m u first xy
  obtain ⟨l,lg,_,_,i,x,_,z,_,site,oi⟩ := ctx.past.2 lim _ first.1
  obtain ⟨_,s⟩ := ctx.plan.leg ctx.last lg
  obtain ⟨_,_,_,_,n,h,ci,ck,v,lev,gap,_⟩ := (ctx.read site s).2.2
  have last : Leg_d W i k h :=
    (view.2.2 _ kh _ v.1 _ _ _ _ ci ck h).mpr ⟨n,v,lev⟩
  exact gap_from_later st kh oi first last xy gap.2.2.2.2.1
    ((gap.2.2.2.2.2 _).mpr (.inr rfl))

theoremₛ right_cofinality (lim : M.IsLimitOrdinal Γ) (cf : M.IsCofinality (pairs Z) δ k) :
    M.IsLimitOrdinal ξ ∧ M.IsCofinality (pairs Z) δ ξ := by
  obtain ⟨N,H,_,tower,_⟩ := ctx.top.1.1
  have up := tower.upper ctx.ot
  have pred := tower.2.2.2.2.2.1
  have kh := pred.predecessor_mem
  have small := ctx.top.1.1.small ctx.ot
  have root : Rooted_d V H := by
    intro j jh
    rcases pred_cases Z pred jh with rfl|jk
    · exact ctx.top.1.2.1 _ small
    exact ctx.top.1.2.1 _ (ctx.ot.transitive _ small _ jk)
  obtain ⟨W,view,diag⟩ := up.stages.project up.low up.ord up.bound root
  have st : Stage Z W H := ⟨up.ord,diag⟩
  obtain ⟨_,_,ck,p⟩ := ctx.top.2.2.1
  obtain ⟨_,c⟩ := view.2.1 _ kh _ _ ck
  have pt : Pt_d W k ξ := ⟨_,_,c,p⟩
  have gap := ctx.right_gap lim kh view st
  exact ⟨gap.limit st kh (ctx.clock_limit lim) pt,
    gap.cofinality st kh (ctx.clock_limit lim) pt cf⟩

end AnchorEnd

end InfinitaryCombinatorics.Jensen.MorassTwo
