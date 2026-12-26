import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Stable
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestHullImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClubMap
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaReflection
import YesMetaZFC.SetTheory.Collapse.Club
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderTrace

/-! # Collapse of a graded hull containing a club

The predicate on the collapsed level is the trace of the *same* ambient
club filter. A subclub of fixed points suffices. No absoluteness of
stationarity between arbitrary inner models is assumed.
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

structure ClubCollapse (k : M.Models KP) (P μ X A U N B b j : M.Domain) : Prop where
  ordinal : M.IsOrdinal b
  level : Ja_value_d P b N
  trace : Ra_cut_d P N B
  emb : Spred_s1_emb_d (kp_pair_l k) N B X A j
  onto : M.IsSetBijectionFromTo (kp_pair_l k) j N U
  top : Rd_entry_d μ μ j
  fixed : ∀ s, M.TransitiveSet s → M.MemberSubset s U → ∀ x, M.mem x s → Rd_entry_d x x j
  segment : ∀ β ξ, M.TransitiveSet ξ → M.mem β U →
    (∀ y, M.mem y ξ ↔ M.mem y β ∧ M.mem y U) → Rd_entry_d ξ β j
  club : ∃ E, Oc_club_d μ E ∧ ∀ x, M.mem x E → Rd_entry_d x x j

theoremₛ club_collapse (hw : M.IsOmega w) (wm : M.mem w μ) (reg : M.IsRegularCardinal I μ)
    (fil : Oc_club_filter_d μ P) (oa : M.IsOrdinal a) (lev : Ja_value_d A a X)
    (cut : Ra_cut_d P X A) (og : M.IsOrdinal g) (ord : Ra_order_value_d A g X L)
    (hs : Spred_d I c X A R) (grade : Ra_grade_d k w A X L n G H)
    (cl : Ra_tclosed_d X G U) (wu : M.MemberSubset w U) (mu : M.mem μ U)
    (cd : Oc_club_d μ D) (du : M.MemberSubset D U) :
    ∃ N B b j, ClubCollapse k P μ X A U N B b j := by
  have sw := cl.skolem_l Z hw oa lev og ord hs grade wu
  haveₛ⟨_,_,sub⟩ := smdl_substructure_l I Z hs.1 cl.1 ⟨μ,mu⟩
  have elem := sw.elementary_l Z hw oa lev og ord hs (fun _ _ => Iff.rfl) mu sub
  haveₛ⟨N,B,Q,j,b,ob,ln,_,iso,emb,bij,inv,pred⟩ :=
    ra_sigma1_hull_collapse_l Z hw oa lev hs sub elem
  have tn := ja_value_trans_l K₀ ln
  haveₛ⟨mm,E,ce,_,fixed⟩ := iso.club_l Z tn hw wm reg mu cd du
  have top := (inv _ _).mpr mm
  have fix x (xe : M.mem x E) := (inv x x).mpr (fixed x xe)
  have map := emb.bounded_l k tn (ja_value_trans_l K₀ lev)
  have trace : Ra_cut_d P N B := by
    constructor
    · intro x xb
      haveₛ⟨y,ya,yx⟩ := (pred _).mp xb
      have xy := (inv _ _).mpr yx
      exact ⟨bij.1.1.input_mem_of_pairMember xy,
        (map.club_l Z hw wm reg fil ce top fix xy).mpr (cut.1 _ ya).2⟩
    · intro x xn xp
      haveₛ⟨y,yu,xy⟩ := bij.1.1.2.2 x xn
      exact (pred _).mpr ⟨y,cut.2 _ (cl.1 _ yu)
        ((map.club_l Z hw wm reg fil ce top fix xy).mp xp),(inv _ _).mp xy⟩
  have full := ja_value_congr_l K₀ ob ln fun x xn =>
    ((ra_cut_iff_l.mp trace) x).trans (and_iff_right xn)
  exact ⟨N,B,b,j,ob,full,trace,emb,bij,top,
    fun _ ts su _ xs => (inv _ _).mpr (iso.fixed_l Z tn su ts _ xs),
    fun _ _ tx bu read => (inv _ _).mpr (iso.segment_l Z tn tx bu read),E,ce,fix⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
