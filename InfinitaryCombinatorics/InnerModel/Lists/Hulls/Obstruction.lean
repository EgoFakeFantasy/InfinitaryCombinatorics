import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Board

/-! # A stationary obstruction against one simultaneous table

Failure of W gives terminal counterexamples even after adjoining all
the unavoidable readings of the archived comparison levels. A single
table is fixed before quantifying over clubs or counterexamples.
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

set_predicate NoTrace / noTrace_m (χ Q β) in M using I :=
  ⟪∀ C, ShortClub(χ,β,C) → ¬ LateTraces(Q,β,C)⟫

set_predicate TraceFailureLaw / traceFailureLaw_m () in M using p,I,p.1 :=
  ⟪∀ w χ μ ν, Formula.satisfies_isOmega_iff(w) → w ∈ χ →
    Formula.satisfies_isCardinal_iff(χ) → (∃ i ∈ χ, Formula.satisfies_isCofinality_iff(i,χ)) →
    hartogs_sat_l(μ,χ) → hartogs_sat_l(ν,w) → ¬ ObjectW(w,ν,μ) →
    ∃ H J R ρ r F T Γ A Δ Q, LocalCharts(w,χ,μ,H,J,R) ∧ KP.succ0_sat_l(ρ,χ) ∧
      ρ ∈ r ∧ r ∈ μ ∧ Oc_club_filter_d(μ,F) ∧ ArchiveTable(w,χ,μ,r,F,J,R,T,Γ) ∧
      RootTable(w,χ,μ,r,A) ∧ TraceBoard(χ,μ,F,ρ,A,Q) ∧ Oc_club_d(μ,Δ) ∧ Δ ⊆ Γ ∧
      (∀ β ∈ Δ, CatalogueAt(w,χ,μ,r,F,J,R,A,β)) ∧
      ∀ D, Oc_club_d(μ,D) → ∃ β ∈ Δ, β ∈ D ∧ Formula.satisfies_isCofinality_iff(ν,β) ∧
        TerminalAt(w,χ,μ,r,F,J,R,A,β) ∧ NoTrace(χ,Q,β)⟫

end

def traceFailure : Sentence := ⟨traceFailureLaw_m,traceFailureLaw_m_freeClosed⟩

theoremₛ traceFailure_iff (Z : M.Models ZF) :
    M.SatisfiesSentence traceFailure ↔ TraceFailureLaw (ZF.modelsKP Z) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed traceFailure f).symm.trans
    (traceFailureLaw_sat_l (ZF.modelsKP Z) (⟨Fin.elim0,f⟩ : Env M 0))

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z


variable {w χ μ ν r F ρ β A Q D : M.Domain}

theoremₛ TraceBoard.misses (board : TraceBoard I χ μ F ρ A Q)
    (root : RootTable k w χ μ r A) (ob : M.IsOrdinal β)
    (no : NoTrace k χ Q β) : MissesCuts I χ A β := by
  intro W early club
  haveₛ⟨B,short,tr⟩ := early.traces C ob club
  haveₛ⟨_,fn⟩ := root.1
  apply no B short
  intro v vb acc
  haveₛ⟨d,db,vd,lim,get⟩ := tr v vb acc
  refine ⟨d,db,vd,lim,?_⟩
  intro P dp
  haveₛ⟨_,f⟩ := board.1
  haveₛ⟨L,_,dl⟩ := fn.2.2 d (f.input_mem_of_pairMember dp)
  haveₛ⟨x,xl,read⟩ := get L dl
  exact ⟨x,(board.2 d P dp).2.1 L dl x xl,read⟩

theoremₛ TraceBoard.obstruction (board : TraceBoard I χ μ F ρ A Q)
    (hw : M.IsOmega w) (wc : M.mem w χ) (cc : M.IsCardinal I χ)
    (next : M.IsHartogsNumber I μ χ) (one : M.IsHartogsNumber I ν w)
    (fail : ¬ ObjectW I w ν μ) (cd : Oc_club_d μ D) :
    ∃ β, M.mem β D ∧ M.IsCofinality I ν β ∧ NoTrace k χ Q β := by
  apply Classical.byContradiction
  intro no
  apply fail
  apply w_of_late C hw wc cc next one
  refine ⟨D,Q,cd,?_,?_⟩
  · intro d dm _
    haveₛ⟨_,fn⟩ := board.1
    haveₛ⟨P,_,dp⟩ := fn.2.2 d dm
    exact ⟨P,dp,(board.2 d P dp).1⟩
  intro β bd cf
  exact Classical.byContradiction fun bad =>
    no ⟨β,bd,cf,fun B h t => bad ⟨B,h,t⟩⟩

theoremₛ trace_failure (charts : SuccessorChartsLaw k) : TraceFailureLaw k := by
  intro w χ μ ν hw wc cc sing next one fail
  have law := (weakDichotomy_iff Z).mp (FirstOrderSemantics.sound_l C weakDichotomy_derives)
  haveₛ⟨H,J,R,ρ,r,F,T,Γ,A,Δ,loc,succ,rr,rm,club,arch,tab,cd,dg,all,_⟩ :=
    catalogue_counterdata C law charts hw wc cc sing next one fail
  have inf : M.IsInfiniteCardinal I w χ :=
    ⟨cc,ZF.exists_inclusionInjection Z I (cc.1.transitive _ wc)⟩
  haveₛ⟨Q,board⟩ := trace_board C hw inf next club succ loc.2.2.2.2.2 arch tab
  refine ⟨H,J,R,ρ,r,F,T,Γ,A,Δ,Q,loc,succ,rr,rm,club,arch,tab,board,cd,dg,all,?_⟩
  intro D cD
  have lc := ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw) inf
  have stage := comparison_stage C hw inf next club
  haveₛ⟨E,ce,ht⟩ := fixed_height_club C hw stage.1 stage.2.1 rm
  haveₛ⟨G,cg,both⟩ := oc_inter_club_l I Z hw stage.1 stage.2.1 cD ce
  haveₛ⟨L,cl,inter⟩ := oc_inter_club_l I Z hw stage.1 stage.2.1 cd cg
  haveₛ⟨β,bl,cf,no⟩ := board.obstruction C hw wc cc next one fail cl
  obtain ⟨bd,bg⟩ := (inter β).mp bl
  obtain ⟨bD,be⟩ := (both β).mp bg
  haveₛ⟨rb,mul⟩ := ht β be
  haveₛ⟨cb,lim,s,d,a,Y,c,W,V,first,lo,last,mw,cut,it,early⟩ := all β bd
  have miss := board.misses C tab lim.1 no
  refine ⟨β,bd,bD,cf,⟨cb,rb,lim,mul,miss,s,d,a,Y,c,W,V,first,lo,last,mw,cut,it,early,?_⟩,no⟩
  exact last.terminal C hw inf next club succ rr rm loc.2.2.2.2.2 lim cb (cd.1.1 β bd)
    first lo lc rb mul early miss

theoremₛ traceFailure_derives : Derives noMeasurableTheory traceFailure := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨c,_⟩ := models_iff.mp h
  let z := ZFC.models_zf_l c
  exact (traceFailure_iff z).mpr (trace_failure c
    ((successorCharts_iff z).mp (FirstOrderSemantics.sound_l h successorCharts_derives)))

end InfinitaryCombinatorics.DoddJensen.Guessing
