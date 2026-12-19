import MorassWideTrace

/-! # The enlarged hull contains all carriers below the trace

The ordinal generators fill each earlier carrier. The same bound
that computes the supremum puts every tested reduction there.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

namespace Enlargement
variable (big : Enlargement Z ω T A κ β U L B W E s p i X r κ Y)
include big

theoremₛ contains_carrier (read : Slice_d β Y δ) (od : M.IsOrdinal δ)
    (md : M.mem η δ) (v : Layer_d (pairs Z) ω η V N) :
    M.mem V Y ∧ M.MemberSubset V Y := by
  have hw := big.arc.hw
  obtain ⟨_,l⟩ := (big.arc.read.mp big.loc.1).2.1
  have hb := read.left _ md
  have vu := layer_inside v big.arc big.loc.1 big.loc.2.1 hb
  have vy := index_carrier hw l v big.floor (read.right _ md) (big.loc.2.1 _ hb)
  obtain ⟨Q,cut⟩ := slice_ex Z Y V
  have cl := big.floor.slice hw v ((big.arc.good big.loc.1).tr _ vu) cut
  have hq : M.MemberSubset η Q := fun _ m => (cut _).mpr
    ⟨read.right _ (od.transitive _ md _ m),(v.stage hw).2.2.2.sub _ m⟩
  exact ⟨vy,sub_comp (generated_by_ordinals hw v cl hq) cut.left⟩

theoremₛ full_test (read : Slice_d β Y δ) (sm : SmallLimit_d (pairs Z) ω κ δ)
    (old : Earlier_d W r v) (fq : Finite_d (pairs Z) ω q)
    (qy : M.MemberSubset q Y) (kq : M.mem κ q) (h : Hull_d U B v κ q q H) :
    VisibleReduction_d Y H H := by
  have arc := big.arc
  have hw := arc.hw
  have cl := h.2.1.2.2.2
  have seg := big.loc.2.2.2.1.trans (big.seg.trans old.1)
  obtain ⟨V,N,D,R,F,t,j,l,_,_,red⟩ := arc.hierarchy.collapse big.loc.1 seg h.1 cl.1 cl.2
  have src := arc.good big.loc.1
  have dst := arc.good l
  obtain ⟨_,⟨_,u⟩,base,_⟩ := arc.read.mp big.loc.1
  obtain ⟨η,g⟩ := (arc.read.mp l).2.1
  have c : Chart Z ω U L H V N j :=
    ⟨hw,sub_comp (big.kl.1.transitive _ big.wk) h.2.1.1,
      h.1,src.tr,dst.tr,src.well,dst.well,red.sy.iso,red.order,red.pull⟩
  obtain ⟨b,bb,bx,cap⟩ := big.bound old fq qy h
  have bd := (read _).mpr ⟨bb,big.sub _ bx⟩
  have hd := sm.barrier u (base.closed hw u h.1 cl.1) c big.wk
    (h.2.1.2.1 _ kq) h.2.1.1 g bd (fun _ m => cap _ (read.left _ m))
  obtain ⟨vy,sub⟩ := big.contains_carrier read sm.2.1 hd g
  exact ⟨V,vy,j,dst.tr,c.iso,fun _ _ e => ⟨fun _ => sub _ (c.tar e),fun _ => c.src e⟩⟩

theoremₛ full (read : Slice_d β Y δ) (sm : SmallLimit_d (pairs Z) ω κ δ) :
    SpanComparison_d (pairs Z) ω κ β U B W r p κ Y := by
  obtain ⟨e,er,on'⟩ := big.small.2.2.2.1
  refine ⟨big.hull,big.ky,big.hull.fix_iff.mpr (fun _ m _ => m),
    ⟨e,er,on'.mono big.sub⟩,?_⟩
  rintro v q ⟨a,fq,_,qy,kq⟩ H J h g
  obtain rfl := h.unique Z g
  have old := a.earlier (big.src.ord.sub big.seg.1)
  obtain ⟨b,bb,bx,k⟩ := big.bound old fq qy h
  exact ⟨⟨b,bb,big.sub _ bx,k⟩,fun _ _ _ cap => cap,big.full_test read sm old fq qy kq h⟩

end Enlargement

end InfinitaryCombinatorics.Jensen.Morass
