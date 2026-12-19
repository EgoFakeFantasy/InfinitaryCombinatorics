import MorassFirstLeg

/-! # One lift at the last predecessor suffices

Cancel each earlier comparison against the last one. The first leg
sends all lower marked coordinates simultaneously. The two local gap
bounds compose because a lower mark bounding a missing intermediate
coordinate is itself carried by the second leg.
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

set_predicate NodeAgreement_d / nodeAgreement_m (G h) in M :=
  ⟪∀ i ∈ h, ∀ f g x z y, Recorded_d(G,i,h,f) → Recorded_d(G,i,h,g) →
    rd_entry0_sat_l(x,y,f) → rd_entry0_sat_l(z,y,g) →
    Same_d(x,z) ∧ ∀ t ∈ x, ∀ c, rd_entry0_sat_l(t,c,f) → rd_entry0_sat_l(t,c,g)⟫

set_predicate LastSource_d / lastSource_m (G h y j z g) in M :=
  ⟪j ∈ h ∧ Recorded_d(G,j,h,g) ∧ rd_entry0_sat_l(z,y,g) ∧
    ∀ i ∈ h, ∀ x, Incoming_d(G,i,x,h,y) → Same_d(i,j) ∨ i ∈ j⟫

theoremₛ SegmentTable_d.agreement (tab : SegmentTable_d (pairs Z) ω κ θ B G)
    (rows : NodeRows Z κ θ B) (hw : M.IsOmega ω) (h : M.Domain) :
    NodeAgreement_d G h := by
  intro i _ f g x z y m n xy zy
  obtain ⟨_,_,_,s,sf⟩ := tab.restrict rows m xy
  obtain ⟨_,_,_,t,tg⟩ := tab.restrict rows n zy
  obtain ⟨rfl,rfl⟩ := s.unique t hw
  refine ⟨rfl,?_⟩
  intro a ax c ac
  obtain ⟨b,_,ab⟩ := s.get ax
  obtain ⟨_,_,_,_,_,p⟩ := (tab _ _ _).mp m
  exact p.value (sf _ _ ab) ac ▸ tg _ _ ab

theoremₛ Stage.truncate (ctx : Stage Z D n) (hn : M.mem h n) :
    Stage Z D h := by
  refine ⟨ctx.ord.mem hn,⟨?_,?_⟩,?_⟩
  · exact fun _ ih => ctx.cell (ctx.down hn ih)
  · exact fun _ ih _ _ _ _ => ctx.diag.1.eq (ctx.down hn ih)
  exact fun _ ih _ _ => ctx.row (ctx.down hn ih)

theoremₛ CutLift_d.pre (last : CutLift_d D S F h j l g z y b d)
    (ctx : Stage Z D n) (hn : M.mem h n)
    (prep : Prepared_d G D h S) (gap : ComparisonGaps_d G D h S)
    (law : NodeLaws_d G h) (jh : M.mem j h)
    (m : Recorded_d G j h g) (zy : Rd_entry_d z y g)
    (lb : Located_d S j z l b) (ij : M.mem i j)
    (mf : Recorded_d G i h f) (xy : Rd_entry_d x y f)
    (ka : Located_d S i x k a) :
    CutLift_d D S F h i k f x y a d := by
  have past := ctx.truncate hn
  have ih := past.down jh ij
  obtain ⟨r,mr,xz,cancel⟩ := prep.2.1 _ ih _ jh ij _ _ _ _ _ mf m xy zy
  obtain ⟨w,leg⟩ := prep.first_leg past gap ih jh ij mr xz ka lb
  obtain ⟨t,mt,bd,read,test⟩ := last
  obtain ⟨p,mp,prod⟩ := ctx.compose hn leg.1 mt
  refine ⟨p,mp,prod _ _ _ leg.2.1 bd,?_,leg.gaps ctx hn law jh m zy mt read test mp prod⟩
  intro u ux v c uv uc
  obtain ⟨s,us,sv⟩ := cancel _ ux _ uv
  obtain ⟨o,so',co⟩ := leg.2.2.1 _ ux _ _ us uc
  have sz : M.mem s z :=
    (prep.1.order jh so' lb).1.mpr ((ctx.strict (ctx.down hn mt.1) leg.1 co leg.2.1).mp
      ((prep.1.order ih uc ka).1.mp ux))
  obtain ⟨q,vq,oq⟩ := read _ sz _ _ sv so'
  exact ⟨q,vq,prod _ _ _ co oq⟩

theoremₛ CutLift_d.ready (last : CutLift_d D S F h j l g z y b d)
    (ctx : Stage Z D n) (hn : M.mem h n)
    (prep : Prepared_d G D h S) (gap : ComparisonGaps_d G D h S)
    (law : NodeLaws_d G h) (agree : NodeAgreement_d G h)
    (src : LastSource_d G h y j z g) (lb : Located_d S j z l b) :
    ReadyCut_d G D S h F y d := by
  obtain ⟨jh,m,zy,max⟩ := src
  intro i ih f x k a mf xy ka
  rcases max _ ih _ ⟨f,mf,xy⟩ with rfl|ij
  · obtain ⟨rfl,eq⟩ := agree _ ih _ _ _ _ _ mf m xy zy
    obtain rfl := (prep.1.rows ih ih ka lb).2.mp rfl
    obtain rfl := (prep.1.order ih ka lb).2.mp rfl
    obtain ⟨p,mp,ad,read,test⟩ := last
    exact ⟨p,mp,ad,fun _ ux _ _ uv => read _ ux _ _ (eq _ ux _ uv),test⟩
  exact last.pre ctx hn prep gap law jh m zy lb ij mf xy ka

end InfinitaryCombinatorics.Jensen.Morass
