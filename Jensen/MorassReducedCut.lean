import MorassVisitedLayer

/-! # Compressing an approximation into the earlier diagram

The parameter image and the collapsed carrier belong to the
original comparison. Consequently the entire image at the larger
seed is contained in every sufficiently late earlier visitor.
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

structure ReducedCut (Z : M.Models ZF)
    (ω A κ β X a U B W w H J η V N D R F t f P : M.Domain) : Prop where
  hb : M.mem η β
  layer : Layer_d (pairs Z) ω η V N
  level : Level_d A V N D R F
  vx : M.mem V X
  seg : Seg_d R F t
  map : SeedMap Z ω κ κ U B W w H V f H V D R t f
  image : Copies_d f J P
  gen : ∃ m, M.MemberSubset m V ∧ M.MemberSubset m X ∧ Hull_d V D t a m m P

theoremₛ ReducedCut.below (lens : ReducedCut Z ω A κ β X a U B W w H J η V N D R F t f P)
    (arc : Archive Z ω T A)
    (row : VisitedLayer Z ω A κ β X a Y α G C d r u v Q)
    (ha : M.mem η α) : M.MemberSubset P Q := by
  obtain ⟨_,mv,mx,h⟩ := lens.gen
  have c := (row.contains_seed arc ha lens.layer lens.level lens.vx mv mx).1
  exact h.2.2 Q ⟨c.1,c.2.1,c.2.2.1,c.2.2.2.1,c.2.2.2.2.mono lens.seg.1⟩

namespace ContinuousRun
variable (run : ContinuousRun Z ω T A κ β U L B W E s p i X a Y)
include run

theoremₛ reduce (es : M.mem e s) (fq : Finite_d (pairs Z) ω q) (qy : M.MemberSubset q Y) :
    ∃ w H J η V N D R F t f P, M.mem e w ∧ Seg_d W s w ∧ M.MemberSubset q J ∧
      M.MemberSubset P Y ∧ ReducedCut Z ω A κ β X a U B W w H J η V N D R F t f P := by
  have big := run.toEnlargement
  have arc := run.arc
  obtain ⟨w,n,H,J,g,ew,_,sample,h,u,qj,_⟩ := big.capture es fq qy
  have old := g.earlier big.src.ord
  have cl := h.2.1.2.2.2
  obtain ⟨V,N,D,R,F,t,f,b,_,seg,red⟩ := arc.hierarchy.collapse run.loc.1
    (run.loc.2.2.2.1.trans old.1) h.1 cl.1 cl.2
  have dst := arc.good b
  have iso := red.sy.iso
  obtain ⟨m,cp⟩ := copy_ex Z iso h.2.1.2.1
  have cc : Condensed Z ω U B W w κ n H κ V D R t m f :=
    ⟨big.src.cut old.1.1,dst.toBasis.cut seg.1,run.kl,sub_id _,h,
      fun _ a _ => a,red.sy,red.base,dst.tr,cp⟩
  have kn := sample.2.2.2.2
  have ku := run.std.1.2.2.1.1
  obtain ⟨I,d⟩ := cc.src.hull (sub_comp (run.kl.1.transitive _ run.ik) ku)
    sample.2.2.1 sample.2.2.1
  have vis := (big.cmp.2.2.2.2 w n sample H I h d).2.2
  obtain ⟨vx,fit⟩ := (visible_reduction_iff Z iso dst.tr).mp vis
  have mx : M.MemberSubset m X := by
    intro y ym
    obtain ⟨x,xn,e⟩ := cp.2 _ ym
    exact (fit _ _ e).mp (d.2.1.2.1 _ xn)
  obtain ⟨V',_,f',k,tv,_,ctrl⟩ := hull_control arc run.loc run.sm run.wk old sample.2.1 kn h
  obtain ⟨eq,_⟩ := mc_map_unique_l (ZF.models_kpi_l Z)
    k.toMc_map_d iso.toMc_map_d tv dst.tr
  subst V'
  obtain ⟨η,hb,N',_,_,_,v,b',_⟩ := ctrl.2.2.2
  obtain ⟨eq',_⟩ := arc.hierarchy.unique b' b
  subst N'
  have ctx := seed_map cc ku (h.2.1.2.1 _ kn)
  obtain ⟨P,jp,r⟩ := ctx.image (projects_all ..) run.ak cp u
  have lens : ReducedCut Z ω A κ β X a U B W w H J η V N D R F t f P :=
    ⟨hb,v,b,vx,seg,ctx,jp,m,cp.right iso,mx,r⟩
  obtain ⟨_,_,_,_,_,_,_,_,ha,row⟩ := run.above hb
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,ew,old.1,qj,sub_comp (lens.below arc row ha) row.sub,lens⟩

end ContinuousRun

end InfinitaryCombinatorics.Jensen.Morass
