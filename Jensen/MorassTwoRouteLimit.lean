import MorassTwoColumnGap

/-! # Recovering the exact prefix after a discontinuous limit

There are two parameters at a proper limit. The union of old lower
levels reaches N, whereas the prescribed projection calls for width θ.
The column lift fills the whole interval between them. Only the strict
prefix below N is required to be copied from the union.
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


namespace Aligned
variable (ctx : Aligned Z κ V P R H)
include ctx

theoremₛ problem (base : Base Z ω κ) (st : Stage Z V κ)
    (narrow : NarrowLevels_d V κ κ) (resets : ResetsThrough_d V κ)
    (hk : M.mem H κ) (lim : M.IsLimitOrdinal H) :
    ∃ D U N θ, KeepsPast_d R H D U ∧ OpenTower_d (pairs Z) κ D N U H ∧
      SmallStart_d (pairs Z) κ D N U V H κ θ := by
  obtain ⟨D,U,past⟩ := ctx.gather
  have u : TowerUnion Z κ R H D U := ⟨ctx.toTowerChain,past,lim⟩
  obtain ⟨N,q⟩ := u.proper_limit base hk
  obtain ⟨θ,A,v⟩ := st.cell hk
  refine ⟨D,U,N,θ,past,q,?_⟩
  obtain ⟨_,_,_,ln,diag,n,s,_,cof,l⟩ := q
  have view := ctx.projects past st (base.ord.transitive _ hk)
  exact ⟨⟨ln.1,diag,lim,s,cof.1,view,base.ord,st.diag,hk,A,v⟩,
    resets _ (.inr hk) lim,hk,narrow _ hk _ _ v,n,l⟩

theoremₛ resume (past : KeepsPast_d R H D U) (cof : CofinalRows_d U H N)
    (proj : LimitProjection Z D N U V H κ θ)
    (lifted : SmallLift_d (pairs Z) κ D U V H θ J G Q E A F T) :
    TowerAt_d (pairs Z) κ F T H ∧ KeepsPast_d R H F T ∧ SeenThrough_d T V H := by
  obtain ⟨h,ends,⟨⟨_,add⟩,s,bound,v,_⟩,_,tower⟩ := lifted
  have pl : PanelLimit Z D N U V H κ θ Q E := ⟨⟨proj,h.1⟩,h.2.1⟩
  have same := (ends.copy Z proj.target).same
  have cp : Copies_d N D F := by
    intro x xn w B
    obtain ⟨_,ih,_,_,ci,xa⟩ := cof.2 _ xn
    exact (same _ (proj.lt ih ci xa) _ _).trans (pl.copies cof _ xn w B)
  have low : Stage Z F J :=
    ⟨KP.successor_isOrdinal (ZF.modelsKP Z) proj.target tower.2.1,tower.2.2.1⟩
  have sp := s.spans low tower.2.2.2.2.1 bound
  exact ⟨⟨J,G,θ,tower,sp⟩,ctx.keep_limit past cof proj.low.ord cp add.1,
    G,tower.2.2.2.2.2.1,v⟩

end Aligned

end InfinitaryCombinatorics.Jensen.MorassTwo
