import MorassTwoDrops

/-! # The first strict drop occurs at a successor

Every intervening row still has the old column as its minimum. A point
from such a row cannot account for the new minimum. At a limit, the
directedness and coverage axioms give exactly this forbidden point.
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


structure FirstDrop (Z : M.Models ZF) (D N U V H p B i u k v w : M.Domain) : Prop
    extends FinalCut Z D N U V H p B where
  start : RowFloor_d B i u
  last : RowFloor_d B k v
  riseTo : Rise_d D U p i u k w
  strict : M.mem v w
  first : ∀ j, M.mem j k → ¬ Drops_d D U p B i u j

namespace FirstDrop
variable (ctx : FirstDrop Z D N U V H p B i u k v w)
include ctx

theoremₛ before (ij : Le_d i j) (jk : M.mem j k) :
    ∃ t, RowFloor_d B j t ∧ Rise_d D U p j t k w := by
  rcases ij with rfl|lt
  · exact ⟨u,ctx.start,ctx.riseTo⟩
  have kh := ctx.site_idx (ctx.site ctx.last.1)
  obtain ⟨t,r⟩ := ctx.rise (ctx.site ctx.start.1) lt (ctx.ord.transitive _ kh _ jk)
  have h := (ctx.moves r).mp ctx.start.1
  obtain ⟨s,f⟩ := ctx.floor h
  have a : RowFloor_d B j t := by
    rcases ctx.le f h with eq|st
    · exact eq ▸ f
    exact (ctx.first _ jk ⟨_,_,f,r,st⟩).elim
  obtain ⟨z,q⟩ := ctx.rise (ctx.site h) jk kh
  exact ⟨t,a,ctx.rise_eq (ctx.compose r q) ctx.riseTo ▸ q⟩

theoremₛ missing (ij : Le_d i j) (r : Rise_d D U p j s k v) : False := by
  obtain ⟨t,f,h⟩ := ctx.before ij r.lt
  have mem := (ctx.moves r).mpr ctx.last.1
  rcases ctx.le f mem with rfl|l
  · have eq := ctx.rise_eq r h
    exact KP.mem_irrefl_d (ZF.modelsKP Z) _ (eq ▸ ctx.strict)
  have lt := ctx.rise_lt h r l
  obtain ⟨_,rb,e⟩ := ctx.last.1
  exact KP.mem_irrefl_d (ZF.modelsKP Z) _ ((ctx.ord_value (ctx.col rb) e).transitive
    _ lt _ ctx.strict)

theoremₛ successor : ∃ j, M.SuccessorOf k j := by
  have kh := ctx.site_idx (ctx.site ctx.last.1)
  rcases limit_or_next Z (ctx.ord.mem kh) ctx.riseTo.lt with lim|h
  · obtain ⟨x,y,m,ix,ky,l,xy,_⟩ := ctx.riseTo
    obtain ⟨a,A,ci,xa⟩ := ctx.coordinate ix
    obtain ⟨c,C,ck,yc⟩ := ctx.coordinate ky
    have top : LimitRow Z D U H k c C := ⟨ctx.up,ctx.ord,kh,lim,ck⟩
    have vl := ctx.label ctx.last.1 ky
    obtain ⟨j,b,B',g,n,cj,r,s,h,hit,_⟩ := top.catch_two ci l (.inr yc) (.inr yc) vl vl
    obtain ⟨t,_,xt,ty⟩ := h.eq.level h.first h.last h.full (.inr xa) xy
    have jh := ctx.ord.transitive _ kh _ s.1
    obtain ⟨z,jz⟩ := ctx.path.get jh
    obtain ⟨_,_,cj'',zb⟩ := ctx.coordinate jz
    obtain ⟨rfl,_⟩ := ctx.up.1.eq jh cj cj''
    obtain ⟨_,q,zy⟩ := ctx.lift jz ky s.1
    obtain rfl := (ctx.up.agreement Z ctx.ord kh _ s.1 _ _ _ _ _ _ _ cj s q
      (h.first.lt xa xt) zb ty zy).1
    obtain ⟨e,d,eb,dl,ey,dv⟩ := hit
    obtain rfl := h.last.reflect_eq Z (ctx.up.ord jh cj) eb (.inr zb) ey ty
    exact (ctx.missing (.inr r.1) ⟨_,_,_,jz,ky,s,ty,dl,dv⟩).elim
  exact h

end FirstDrop

end InfinitaryCombinatorics.Jensen.MorassTwo
