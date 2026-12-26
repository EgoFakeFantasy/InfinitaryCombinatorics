import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Ordinary

/-! # No finite ordinary grade covers at a missed terminal point

The derivation is uniform over all predecessor levels and the model's
own integers. It keeps the measure predicate of the successor distinct
from its trace on the old level.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


section
variable (k : M.Models KP)
local_alias "I" => kp_pair_l k

set_predicate ResistanceLaw / resistanceLaw_m () in M using k,I,k.1 :=
  ⟪∀ w χ μ ν r P β s X A z d a Y c Q, Formula.satisfies_isOmega_iff(w) →
    w ∈ χ → Formula.satisfies_isCardinal_iff(χ) → hartogs_sat_l(μ,χ) → hartogs_sat_l(ν,w) →
    Formula.satisfies_isCofinality_iff(ν,β) → χ ∈ β → β ∈ μ → KP.succ0_sat_l(s,χ) →
    s ∈ r → r ∈ μ → Oc_club_filter_d(μ,P) → FirstReaching(w,μ,r,P,β,z,d,a,Y) →
    Ja_value_d(P,c,X) → μ ∈ X → Ra_cut_d(P,X,A) → Dj_iterable_d(μ,X,A) →
    RegularCut(X,β) → (∃ H J R, RegionCharts(χ,μ,H,J,R) ∧ ContainsRows(χ,μ,J,R,β,X)) →
    KP.succ0_sat_l(a,c) → ja_step_sat_l(P,X,Y) →
    (∃ A', TraceBoard(χ,μ,P,s,A',Q)) → NoTrace(χ,Q,β) → ¬ GradedCover(w,X,A,s,β)⟫

end

def resistance : Sentence := ⟨resistanceLaw_m,resistanceLaw_m_freeClosed⟩

theoremₛ resistance_iff (Z : M.Models ZF) :
    M.SatisfiesSentence resistance ↔ ResistanceLaw (ZF.modelsKP Z) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed resistance f).symm.trans
    (resistanceLaw_sat_l (ZF.modelsKP Z) (⟨Fin.elim0,f⟩ : Env M 0))

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

theoremₛ resistance_law : ResistanceLaw k := by
  intro w χ μ ν r P β s X A z d a Y c Q hw wc cc next one cf cb bm succ sr rm fil first
    lx mx cut it reg charts sc step table no
  have inf : M.IsInfiniteCardinal I w χ :=
    ⟨cc,ZF.exists_inclusionInjection Z I (cc.1.transitive _ wc)⟩
  have stage := comparison_stage C hw inf next fil
  have ob := reg.1.1
  have os := (stage.2.1.isCardinal.1.mem rm).mem sr
  have sb : M.MemberSubset s β := by
    intro x xs
    rcases (succ _).mp xs with xc | eq
    · exact ob.transitive _ cb _ xc
    exact (Z.1.eq_of_same_members _ _ eq).symm ▸ cb
  have site : WindowSite k w χ μ β s P X :=
    ⟨hw,wc,cb,bm,stage.2.1,fil,os,succ.predecessor_mem,
      fun _ h => stage.2.1.isCardinal.1.transitive _ bm _ (sb _ h),reg,charts⟩
  haveₛ⟨_,board⟩ := table
  exact first.no_grades C site succ sr rm inf next lx mx cut it sc step sb cf
    (omega_one_gt C hw one) board no

theoremₛ resistance_derives : Derives ZFC resistance := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  exact (resistance_iff (ZFC.models_zf_l C)).mpr (resistance_law C)

end InfinitaryCombinatorics.DoddJensen.Guessing
