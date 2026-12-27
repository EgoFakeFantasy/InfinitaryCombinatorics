import MorassTwoAlignedRun
import MorassTwoSmallLiftLaw

/-! # The first ill-founded column must lie in a genuine jump

Below the supremum of the earlier widths the ancestor path is
eventually constant, so its column has the old ordinal as a rank.
Least failure is internal, and a failure forces countable cofinality.
The failure certificate remembers a whole compatible initial construction.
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


set_predicate BadColumn_d / morassTwoBadColumn_m (D U V H y) in M :=
  ⟪∃ p, Ancestors_d(V,H,y,p) ∧ ¬ ColumnMin_d(D,U,p)⟫

set_predicate ColumnGap_d / morassTwoColumnGap_m (ω D N U V H θ) in M :=
  ⟪¬ BoundedOmega_d(ω,H) ∧ N ∈ θ ∧
    ∃ y ∈ θ, Le_d(N,y) ∧ BadColumn_d(D,U,V,H,y) ∧ AllMin_d(D,U,V,H,y)⟫

set_predicate ContinuousAtOmega_d / morassTwoContinuousAtOmega_m (ω κ V) in M :=
  ⟪∀ H ∈ κ, Formula.satisfies_isLimitOrdinal_iff(H) → ¬ BoundedOmega_d(ω,H) →
    ∀ θ A, Cell_d(V,H,θ,A) → CofinalRows_d(V,H,θ)⟫

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate BlockedRoute_d / morassTwoBlockedRoute_m (ω κ V P D N U H θ) in M using I :=
  ⟪OpenTower_d(κ,D,N,U,H) ∧ SmallStart_d(κ,D,N,U,V,H,κ,θ) ∧
    (∀ j ∈ H, Follows_d(P,D,U,j)) ∧ ColumnGap_d(ω,D,N,U,V,H,θ)⟫

set_predicate RouteLaw_d / morassTwoRouteLaw_m () in M using I :=
  ⟪∀ ω κ V P, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → Diagram_d(V,κ) → NarrowLevels_d(V,κ,κ) →
    ResetsThrough_d(V,κ) → SplitPlan_d(κ,V,P) →
    ((∃ E T, Routed_d(κ,V,P,E,T)) ∨ ∃ D N U H θ, BlockedRoute_d(ω,κ,V,P,D,N,U,H,θ)) ∧
    (ContinuousAtOmega_d(ω,κ,V) → ∃ E T, Routed_d(κ,V,P,E,T))⟫

end

def routeLaw : Sentence := ⟨morassTwoRouteLaw_m,morassTwoRouteLaw_m_freeClosed⟩

namespace LimitProjection
variable (ctx : LimitProjection Z D N U V H L θ)
include ctx

theoremₛ old_min (cof : CofinalRows_d U H N) (yn : M.mem y N)
    (m : Ancestors_d V H y p) : ColumnMin_d D U p := by
  obtain ⟨_,ih,_,_,ci,ya⟩ := cof.2 _ yn
  obtain ⟨_,_,d⟩ := ctx.low.cell yn
  obtain ⟨_,rank,_⟩ := (ctx.along m).constant_rank (ctx.constant m ih ci ya) d
  exact rank.min Z

theoremₛ failure (choice : M.Models ZFC) (hw : M.IsOmega ω) (cof : CofinalRows_d U H N)
    (bad : ¬ AllMin_d D U V H θ) : ColumnGap_d ω D N U V H θ := by
  obtainₛ W, read := ⟪y ∈ θ | BadColumn_d(D,U,V,H,y)⟫
  have ne : ∃ y, M.mem y W := by
    apply Classical.byContradiction
    intro empty
    apply bad
    intro y yt p m
    exact Classical.byContradiction fun n => empty ⟨y,(read _).mpr ⟨yt,p,m,n⟩⟩
  obtain ⟨y,mem,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ne
  obtain ⟨yt,b⟩ := (read _).mp mem
  obtain ⟨p,m,n⟩ := b
  have ny : Le_d N y := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ctx.low.ord (ctx.target.mem yt) with e|e|e
    · exact .inl e
    · exact .inr e
    exact (n (ctx.old_min cof e m)).elim
  refine ⟨fun h => n ((ctx.along m).minimum choice hw h),ny.inside ctx.target yt,
    y,yt,ny,⟨p,m,n⟩,?_⟩
  intro z zy q a
  exact Classical.byContradiction fun t => min z
    ((read _).mpr ⟨ctx.target.transitive _ yt _ zy,q,a,t⟩) zy

end LimitProjection

theoremₛ BlockedRoute_d.discontinuous (q : BlockedRoute_d (pairs Z) ω κ V P D N U H θ) :
    ¬ ContinuousAtOmega_d ω κ V := by
  intro continuous
  obtain ⟨⟨hk,lim,_,ln,_,_,_,_,cof,_⟩,start,_,failed,nt,_⟩ := q
  have ctx := (projectionAt_iff Z).mp start.1
  obtain ⟨_,c⟩ := ctx.last
  obtain ⟨i,ih,_,_,v,na⟩ := (continuous _ hk lim failed _ _ c).2 _ nt
  obtain ⟨_,u⟩ := ctx.cell ih v
  exact KP.mem_irrefl_d (ZF.modelsKP Z) N (ln.1.transitive _ (cof.1 _ ih _ _ u) _ na)

end InfinitaryCombinatorics.Jensen.MorassTwo
