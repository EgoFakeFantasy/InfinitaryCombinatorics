import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Grades

/-! # Projecting a window along its inverse collapse

The lower grade commutes everywhere. For the next grade we only lift
winners in the moving upper hull, which lies inside the collapsed window.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}
variable {L' G' H' F' : M.Domain}

variable (hw : M.IsOmega w) (dst : AdjacentGrades k w P μ X A L n m G H F)
  (u : WindowHull (M := M) X G F s D p l U)
include hw dst u

theoremₛ AdjacentGrades.collapse (wm : M.mem w μ) (reg : M.IsRegularCardinal I μ)
    (fil : Oc_club_filter_d μ P) (ws : M.MemberSubset w s) (mu : M.mem μ U)
    (cd : Oc_club_d μ D) : ∃ N B b j, ClubCollapse k P μ X A U N B b j := by
  haveₛ⟨a,oa,lev⟩ := dst.order.level
  haveₛ⟨g,og,ord⟩ := dst.order.order
  haveₛ⟨c,R,sx⟩ := spred_exists_l I Z ⟨μ,dst.top⟩
    (show M.MemberSubset A X from fun _ h => (dst.cut.1 _ h).1)
  haveₛ⟨_,_,low⟩ := u
  exact club_collapse Z hw wm reg fil oa lev dst.cut og ord sx dst.low low.2.2.2.1
    (fun _ h => low.1 _ (ws _ h)) mu cd low.2.1

theoremₛ AdjacentGrades.windowMap_of_embedding
    (emb : Spred_s1_emb_d I N B X A j) (onto : M.IsSetBijectionFromTo I j N U)
    (fixed : ∀ r, M.TransitiveSet r → M.MemberSubset r U → ∀ x, M.mem x r → Rd_entry_d x x j)
    (ts : M.TransitiveSet s) (tl : M.TransitiveSet l)
    (src : AdjacentGrades k w P μ N B L' n m G' H' F') (qp : Rd_entry_d q p j) :
    WindowMap k N G' F' s q X G F p l j := by
  haveₛ⟨a,oa,lx⟩ := dst.order.level
  haveₛ⟨e,oe,ln⟩ := src.order.level
  haveₛ⟨g,og,ox⟩ := dst.order.order
  haveₛ⟨h,oh,on'⟩ := src.order.order
  have map := emb.bounded_l k (src.order.trans_l Z) (dst.order.trans_l Z)
  haveₛ⟨_,_,_,_,sn,sx,f⟩ := emb
  haveₛ⟨V,v,low⟩ := u
  haveₛ⟨comm,ev⟩ := f.grade_l Z hw oe ln oa lx oh on' og ox sn sx onto
    src.low dst.low low.2.2.2.1
  have d := f.s0_l I
  refine ⟨map,comm,?_,fixed s ts low.1,
    fixed l tl (fun _ h => low.2.2.1 _ (v.1 _ h)),qp⟩
  intro W t
  have sub := high_mono t v (fun _ h => h) v.2.1
  exact d.jump_on_l Z sn sx (src.order.trans_l Z) (dst.order.trans_l Z)
    (src.order.closed_l Z).1 src.low.functions_l.2 dst.low.functions_l.2 ev
    (fun _ _ _ _ x y => d.order_l Z oe ln oa lx oh on' og ox sn sx x y)
    (src.order.well_l Z) (dst.order.well_l Z) (src.jump Z hw) (dst.jump Z hw) t.2.2.2.1
    (fun y yw => (onto.2 y (low.2.2.1 _ (sub _ yw))).imp fun _ h => h.2)

variable (col : ClubCollapse k P μ X A U N B b j)
include col

theoremₛ ClubCollapse.windowMap (ts : M.TransitiveSet s) (tl : M.TransitiveSet l)
    (src : AdjacentGrades k w P μ N B L' n m G' H' F') (qp : Rd_entry_d q p j) :
    WindowMap k N G' F' s q X G F p l j := by
  exact dst.windowMap_of_embedding Z hw u col.emb col.onto col.fixed ts tl src qp

theoremₛ ClubCollapse.project (wm : M.mem w μ) (reg : M.IsRegularCardinal I μ)
    (os : M.IsOrdinal s) (ol : M.IsOrdinal l) (sm : M.MemberSubset s μ)
    (lm : M.MemberSubset l μ) (ox : M.IsOrdinal ξ) (xu : M.MemberSubset ξ U)
    (trace : ClubTrace (M := M) X G F s μ p ξ l Y) :
    ∃ L' G' H' F' q, AdjacentGrades k w P μ N B L' n m G' H' F' ∧ M.mem q N ∧
      ClubTrace (M := M) N G' F' s μ q ξ l Y := by
  haveₛ⟨_,hi,lo⟩ := u
  have pu := lo.2.2.1 _ hi.2.1
  haveₛ⟨q,qn,qp⟩ := col.onto.2 p pu
  haveₛ⟨_,high⟩ := dst.high
  haveₛ⟨L',G',H',F',src⟩ := adjacent_grades Z hw (col.onto.1.1.input_mem_of_pairMember col.top)
    ⟨b,col.ordinal,col.level⟩ col.trace dst.succ high.unfold_l.1
  have map := col.windowMap Z hw dst ⟨_,hi,lo⟩ os.transitive ol.transitive src qp
  haveₛ⟨E,ce,fixed⟩ := col.club
  exact ⟨L',G',H',F',q,src,qn,(map.clubTrace Z hw wm reg (src.data Z sm lm qn)
    (dst.data Z sm lm (lo.2.2.2.1.1 _ pu)) ol ce fixed
    (col.fixed ξ ox.transitive xu)).mpr trace⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
