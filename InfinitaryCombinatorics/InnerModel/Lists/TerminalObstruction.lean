import InfinitaryCombinatorics.InnerModel.Lists.TerminalStep
import InfinitaryCombinatorics.InnerModel.Lists.CatalogueDerivation

/-! # Failure of W concentrates on final successor steps

One fixed family of charts and one archive work simultaneously.
The failure statement is in the original language of set theory.
We make no assertion here that the final step is impossible.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


section
variable (p : M.Models KP)
local_alias "I" => kp_pair_l p

set_predicate TerminalAt / terminalAt_m (w χ μ r F J R A β) in M using p,I,p.1 :=
  ⟪χ ∈ β ∧ r ∈ β ∧ Formula.satisfies_isLimitOrdinal_iff(β) ∧
    Formula.satisfies_isOrdinalMultiplication_iff(β,w,β) ∧ MissesCuts(χ,A,β) ∧
    ∃ s d a Y c W V, FirstReaching(w,μ,r,F,β,s,d,a,Y) ∧ LowerRows(χ,μ,J,R,F,β,a) ∧
      LastRegular(χ,μ,J,R,F,β,a,Y,c,W) ∧ μ ∈ W ∧ Ra_cut_d(F,W,V) ∧
      Dj_iterable_d(μ,W,V) ∧ EarlySubsets(A,β,W) ∧ KP.succ0_sat_l(a,c) ∧ ja_step_sat_l(F,W,Y)⟫

set_predicate TerminalFailureLaw / terminalFailureLaw_m () in M using p,I,p.1 :=
  ⟪∀ w χ μ ν, Formula.satisfies_isOmega_iff(w) → w ∈ χ →
    Formula.satisfies_isCardinal_iff(χ) → (∃ i ∈ χ, Formula.satisfies_isCofinality_iff(i,χ)) →
    hartogs_sat_l(μ,χ) → hartogs_sat_l(ν,w) → ¬ ObjectW(w,ν,μ) →
    ∃ H J R ρ r F T Γ A Δ, LocalCharts(w,χ,μ,H,J,R) ∧ KP.succ0_sat_l(ρ,χ) ∧
      ρ ∈ r ∧ r ∈ μ ∧ Oc_club_filter_d(μ,F) ∧ ArchiveTable(w,χ,μ,r,F,J,R,T,Γ) ∧
      RootTable(w,χ,μ,r,A) ∧ Oc_club_d(μ,Δ) ∧ Δ ⊆ Γ ∧
      (∀ β ∈ Δ, CatalogueAt(w,χ,μ,r,F,J,R,A,β)) ∧
      ∀ D, Oc_club_d(μ,D) → ∃ β ∈ Δ, β ∈ D ∧ Formula.satisfies_isCofinality_iff(ν,β) ∧
        TerminalAt(w,χ,μ,r,F,J,R,A,β)⟫

end

def terminalFailure : Sentence := ⟨terminalFailureLaw_m,terminalFailureLaw_m_freeClosed⟩

theoremₛ terminalFailure_iff (Z : M.Models ZF) :
    M.SatisfiesSentence terminalFailure ↔ TerminalFailureLaw (ZF.modelsKP Z) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed terminalFailure f).symm.trans
    (terminalFailureLaw_sat_l (ZF.modelsKP Z) (⟨Fin.elim0,f⟩ : Env M 0))

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

theoremₛ terminal_failure (charts : SuccessorChartsLaw k) : TerminalFailureLaw k := by
  intro w χ μ ν hw wc cc sing next one fail
  have law := (weakDichotomy_iff Z).mp (FirstOrderSemantics.sound_l C weakDichotomy_derives)
  haveₛ⟨H,J,R,ρ,r,F,T,Γ,A,Δ,loc,succ,rr,rm,club,arch,tab,cd,dg,all,meet⟩ :=
    catalogue_counterdata C law charts hw wc cc sing next one fail
  refine ⟨H,J,R,ρ,r,F,T,Γ,A,Δ,loc,succ,rr,rm,club,arch,tab,cd,dg,all,?_⟩
  intro D cD
  have inf : M.IsInfiniteCardinal I w χ :=
    ⟨cc,ZF.exists_inclusionInjection Z I (cc.1.transitive _ wc)⟩
  have lc := ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw) inf
  have stage := comparison_stage C hw inf next club
  haveₛ⟨E,ce,ht⟩ := fixed_height_club C hw stage.1 stage.2.1 rm
  haveₛ⟨G,cg,both⟩ := oc_inter_club_l I Z hw stage.1 stage.2.1 cD ce
  haveₛ⟨β,bd,bg,cf,miss⟩ := meet G cg
  obtain ⟨bD,be⟩ := (both β).mp bg
  haveₛ⟨rb,mul⟩ := ht β be
  haveₛ⟨cb,lim,s,d,a,Y,c,W,V,first,lo,last,mw,cut,it,early⟩ := all β bd
  refine ⟨β,bd,bD,cf,cb,rb,lim,mul,miss,s,d,a,Y,c,W,V,first,lo,last,mw,cut,it,early,?_⟩
  exact last.terminal C hw inf next club succ rr rm loc.2.2.2.2.2 lim cb (cd.1.1 β bd)
    first lo lc rb mul early miss

theoremₛ terminalFailure_derives : Derives noMeasurableTheory terminalFailure := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨c,_⟩ := models_iff.mp h
  let z := ZFC.models_zf_l c
  exact (terminalFailure_iff z).mpr (terminal_failure c
    ((successorCharts_iff z).mp (FirstOrderSemantics.sound_l h successorCharts_derives)))

end InfinitaryCombinatorics.DoddJensen.Guessing
