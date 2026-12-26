import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Witness

/-! # ZFC derivation of the two-grade list construction

The first success at a nonempty higher input is a genuine hypothesis.
The filters, iterations, function graphs and ordinals are objects of
the model, and the short club and all its registered cuts are outputs.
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

set_predicate GradeStep / gradeStep_m (w A X L n m G H F) in M using k,k.1 :=
  ⟪(∃ g, Formula.satisfies_isOrdinal_iff(g) ∧ Ra_order_value_d(A,g,X,L)) ∧
    Ra_grade_d(w,A,X,L,n,G,H) ∧ KP.succ0_sat_l(m,n) ∧ ∃ V, Ra_grade_d(w,A,X,L,m,F,V)⟫

set_predicate GradeBreak / gradeBreak_m (w X A s μ β χ) in M using k,k.1 :=
  ⟪∃ L n m G H F, GradeStep(w,A,X,L,n,m,G,H,F) ∧ UniformFill(X,G,F,s,μ,β,χ) ∧
    ∀ i, (∀ z, z ∉ i) → ¬ UniformFill(X,G,F,s,μ,β,i)⟫

set_predicate GradeClubsLaw / gradeClubsLaw_m () in M using k,I,k.1 :=
  ⟪∀ w χ μ β s P X A, Formula.satisfies_isOmega_iff(w) → w ∈ χ → χ ∈ β → β ∈ μ →
    Formula.satisfies_isRegularCardinal_iff(μ) → Oc_club_filter_d(μ,P) →
    Formula.satisfies_isOrdinal_iff(s) → χ ∈ s → s ⊆ β → RegularCut(X,β) →
    (∃ H J R, RegionCharts(χ,μ,H,J,R) ∧ ContainsRows(χ,μ,J,R,β,X)) →
    (∃ a, Formula.satisfies_isOrdinal_iff(a) ∧ Ja_value_d(P,a,X)) →
    μ ∈ X → Ra_cut_d(P,X,A) →
    (∃ d Y U T V, β ⊆ d ∧ U ⊆ Y ∧ Dj_iterate_d(d,Y,U,μ,μ,T,V) ∧ ja_step_sat_l(P,X,T)) →
    GradeBreak(w,X,A,s,μ,β,χ) → ∀ B Q, TraceBoard(χ,μ,P,s,B,Q) →
    ∃ C, ShortClub(χ,β,C) ∧ ListTraces(Q,β,C)⟫

end

def gradeClubs : Sentence := ⟨gradeClubsLaw_m,gradeClubsLaw_m_freeClosed⟩

theoremₛ gradeClubs_iff (Z : M.Models ZF) :
    M.SatisfiesSentence gradeClubs ↔ GradeClubsLaw (ZF.modelsKP Z) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed gradeClubs f).symm.trans
    (gradeClubsLaw_sat_l (ZF.modelsKP Z) (⟨Fin.elim0,f⟩ : Env M 0))
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

theoremₛ grade_clubs : GradeClubsLaw k := by
  intro w χ μ β s P X A hw wc cb bm reg fil os cs sb cut charts lev mx tr run gap B Q board
  haveₛ⟨a,oa,lx⟩ := lev
  haveₛ⟨d,Y,U,T,V,bd,uy,it,step⟩ := run
  haveₛ⟨L,n,m,G,H,F,⟨ord,low,succ,high⟩,start,small⟩ := gap
  have site : WindowSite k w χ μ β s P X :=
    ⟨hw,wc,cb,bm,reg,fil,os,cs,fun _ h => reg.isCardinal.1.transitive _ bm _ (sb _ h),cut,charts⟩
  have pair : AdjacentGrades k w P μ X A L n m G H F :=
    ⟨⟨a,oa,lx⟩,mx,tr,⟨⟨a,oa,ja_value_trace_l K₀ oa lx tr⟩,ord⟩,low,succ,high⟩
  exact site.short C pair sb board uy it step bd start small

theoremₛ gradeClubs_derives : Derives ZFC gradeClubs := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  exact (gradeClubs_iff (ZFC.models_zf_l C)).mpr (grade_clubs C)

end InfinitaryCombinatorics.DoddJensen.Guessing
