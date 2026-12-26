import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Collapse
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSuccessorTest

/-! # Consecutive grades over a traced Jensen level

Both operation graphs already occur in the immediate successor. The
grade indices range over the model's omega, including nonstandard ones.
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

structure AdjacentGrades (k : M.Models KP) (w P μ X A L n m G H F : M.Domain) : Prop where
  level : Ra_level_d P X
  top : M.mem μ X
  cut : Ra_cut_d P X A
  order : Ra_ordered_d A X L
  low : Ra_grade_d k w A X L n G H
  succ : M.SuccessorOf m n
  high : ∃ V, Ra_grade_d k w A X L m F V

theoremₛ adjacent_grades (hw : M.IsOmega w) (mx : M.mem μ X) (lev : Ra_level_d P X)
    (cut : Ra_cut_d P X A) (mn : M.SuccessorOf m n) (mw : M.mem m w) :
    ∃ L G H F, AdjacentGrades k w P μ X A L n m G H F := by
  haveₛ⟨a,oa,lx⟩ := lev
  have la := ja_value_trace_l K₀ oa lx cut
  haveₛ⟨g,L,og,ord⟩ := ja_order_rep_l Z oa la
  haveₛ⟨c,R,sx⟩ := spred_exists_l I Z ⟨μ,mx⟩ (show M.MemberSubset A X from fun _ h => (cut.1 _ h).1)
  obtainₛ E,space := ⟪w ⟶ X⟫ using I
  haveₛ⟨F,V,high,_⟩ := ra_grade_exists_l Z hw oa la og ord sx space m mw
  haveₛ⟨G,H,low,_⟩ := high.prev_l hw mn
  exact ⟨L,G,H,F,⟨a,oa,lx⟩,mx,cut,⟨⟨a,oa,la⟩,g,og,ord⟩,low,mn,V,high⟩

variable (pair : AdjacentGrades k w P μ X A L n m G H F)
include pair

theoremₛ AdjacentGrades.jump (hw : M.IsOmega w) : Ra_jump_d k X L H F := by
  haveₛ⟨_,h⟩ := pair.high
  haveₛ⟨_,_,low,jump⟩ := h.prev_l hw pair.succ
  exact (low.unique_l Z hw (pair.order.trans_l Z) (pair.order.closed_l Z).1 pair.low).2 ▸ jump

theoremₛ AdjacentGrades.store (hw : M.IsOmega w) (step : Ja_step_d P X T) :
    M.mem G T ∧ M.mem H T ∧ M.mem F T := by
  haveₛ⟨a,oa,lev⟩ := pair.level
  haveₛ⟨g,O,og,ord⟩ := ja_order_rep_l Z oa lev
  have full : Ra_ordered_d P X O := ⟨pair.level,g,og,ord⟩
  have eq := (full.trace_l Z pair.cut).congr_l Z pair.order fun _ _ => Iff.rfl
  subst O
  haveₛ⟨_,ht,cut⟩ := ja_next_trace_l K₀ step
  have at' : M.mem A T := ra_cut_unique_l Z.1 cut pair.cut ▸ ht
  have low := pair.low.step_l Z hw oa lev step at' og ord
  haveₛ⟨_,high⟩ := pair.high
  exact ⟨low.1,low.2,(high.step_l Z hw oa lev step at' og ord).1⟩

theoremₛ AdjacentGrades.data (sm : M.MemberSubset s μ) (lm : M.MemberSubset l μ)
    (px : M.mem p X) : WindowData k X G F s μ p l := by
  have sub := (pair.order.trans_l Z) _ pair.top
  haveₛ⟨_,h⟩ := pair.high
  exact ⟨(pair.order.closed_l Z).1,pair.low.functions_l.1,h.functions_l.1,
    fun _ xs => sub _ (sm _ xs),sub,px,fun _ xl => sub _ (lm _ xl)⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
