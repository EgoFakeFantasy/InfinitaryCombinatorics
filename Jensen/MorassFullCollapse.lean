import MorassTableCut

/-! # Full condensation at a closure point of the successor cardinal

The source and target schedules match in full. This is essential
to exclude a first loss anywhere in the target carrier, including
at the very end of its schedule.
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

theoremₛ FullHull_d.free (h : FullHull_d (pairs Z) ω U B E θ p β X)
    (lim : M.IsLimitOrdinal β) (bt : M.MemberSubset β θ)
    (dst : RegularLevel Z ω V N D R F) (mir : Mirror X V j B D E F)
    (fix : FixedBy_d j β) : ¬ Break_d (pairs Z) ω V D F β := by
  apply (no_break Z).mpr
  intro m fm mv z zb
  obtain ⟨q,cp⟩ := copy_back Z mir.iso mv
  obtain ⟨b,bb,zb',f⟩ := h.2.2 q (cp.finite_back Z dst.hw mir.iso fm)
    (cp.left mir.iso) z zb
  have cl := h.1.2.1.2.2.2
  have eq := mir.fixed Z cl.1 cl.2 dst.base.shut dst.top.shut fix bt h.2.1
    (lim.1.transitive _ bb) cp
  exact ⟨b,bb,(lim.1.mem bb).transitive _ zb',eq.mp f⟩

theoremₛ FullHull_d.earlier (h : FullHull_d (pairs Z) ω U B E θ p β X)
    (arc : Archive Z ω T A) (l : Level_d A U L B W E)
    (lim : M.IsLimitOrdinal β) (bt : M.MemberSubset β θ)
    (wk : M.mem ω κ) (kb : M.mem κ β) (jx : M.mem J X)
    (tab : InjectionTable_d (pairs Z) κ θ J)
    (loc : Location_d (pairs Z) ω A β P Q S H K s) :
    ∃ V G, EarlierTable_d (pairs Z) A κ β P V G := by
  have k := h.1
  have cut := h.2.1
  have cl := k.2.1.2.2.2
  obtain ⟨V,N,D,R,F,t,j,g,_,seg,r⟩ :=
    arc.collapse l (Seg_d.refl _ _) k.1 cl.1 cl.2
  obtain ⟨m,cp⟩ := copy_ex Z r.sy.iso k.2.1.2.1
  have src := arc.good l
  have dst := arc.good g
  have cc : Condensed Z ω U B W E θ p X β V D R t m j :=
    ⟨src.toBasis,dst.toBasis.cut seg.1,lim,bt,k,cut,r.sy,r.base,dst.tr,cp⟩
  have wx := sub_comp (lim.1.transitive _ (lim.1.transitive _ kb _ wk)) k.2.1.1
  have c : Chart Z ω U L X V N j :=
    ⟨arc.hw,wx,k.1,src.tr,dst.tr,src.well,dst.well,r.sy.iso,r.order,r.pull⟩
  obtain ⟨w,e⟩ := (arc.read.mp l).2.2.2
  obtain ⟨v,f⟩ := (arc.read.mp g).2.2.2
  have route : Route Z ω U L X V N j E W F R := ⟨c,e,f,w,v⟩
  have a := ((e.closed arc.hw src.well k.1).mp cl.2).all Z arc.hw src.tr src.well k.1
  have mir : Mirror X V j B D E F := ⟨r.sy.iso,r.base,route.full cl.2⟩
  obtain ⟨G,map⟩ := c.map jx
  have free := h.free lim bt dst mir cc.id
  exact ⟨V,G,before_location arc g lim cc.dv free loc,cc.dv,c.tar map,
    tab.restrict_image c a cc.id lim.1 kb bt map,N,D,R,F,g⟩

end InfinitaryCombinatorics.Jensen.Morass
