import InfinitaryCombinatorics.InnerModel.Lists.Catalogue
import InfinitaryCombinatorics.InnerModel.Guessing.WeakLists

/-! # The obstruction to a short club is stationary

Every available regular level at such a point fails simultaneously.
The statement quantifies over a single, already chosen catalogue.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


section
variable (I : kpair_convention_l.Interpretation M)

set_predicate ShortCuts / shortCuts_m (χ β W) in M using I :=
  ⟪∃ C, ShortClub(χ,β,C) ∧
    ∀ v ∈ β, Oc_acc_d(C,v) → ∃ x ∈ W, ∀ y, y ∈ x ↔ y ∈ C ∧ y ∈ v⟫

set_predicate MissesCuts / missesCuts_m (χ A β) in M using I :=
  ⟪∀ W, EarlySubsets(A,β,W) → ¬ ShortCuts(χ,β,W)⟫

end

section
variable (p : M.Models KP)
local_alias "I" => kp_pair_l p

set_predicate BadCatalogue / badCatalogue_m (w χ μ ν H J R) in M using p,I,p.1 :=
  ⟪LocalCharts(w,χ,μ,H,J,R) ∧ ∃ r F T Γ A Δ, r ∈ μ ∧ Oc_club_filter_d(μ,F) ∧
    ArchiveTable(w,χ,μ,r,F,J,R,T,Γ) ∧ RootTable(w,χ,μ,r,A) ∧
    Oc_club_d(μ,Δ) ∧ Δ ⊆ Γ ∧ (∀ β ∈ Δ, CatalogueAt(w,χ,μ,r,F,J,R,A,β)) ∧
    ∀ D, Oc_club_d(μ,D) → ∃ β ∈ Δ, β ∈ D ∧ Formula.satisfies_isCofinality_iff(ν,β) ∧
      MissesCuts(χ,A,β)⟫

set_predicate CatalogueFailureLaw / catalogueFailureLaw_m () in M using p,I,p.1 :=
  ⟪∀ w χ μ ν, Formula.satisfies_isOmega_iff(w) → w ∈ χ →
    Formula.satisfies_isCardinal_iff(χ) → (∃ i ∈ χ, Formula.satisfies_isCofinality_iff(i,χ)) →
    hartogs_sat_l(μ,χ) → hartogs_sat_l(ν,w) → ¬ ObjectW(w,ν,μ) →
      ∃ H J R, BadCatalogue(w,χ,μ,ν,H,J,R)⟫

end

def catalogueFailure : Sentence := ⟨catalogueFailureLaw_m,catalogueFailureLaw_m_freeClosed⟩

theoremₛ catalogueFailure_iff (Z : M.Models ZF) :
    M.SatisfiesSentence catalogueFailure ↔ CatalogueFailureLaw (ZF.modelsKP Z) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed catalogueFailure f).symm.trans
    (catalogueFailureLaw_sat_l (ZF.modelsKP Z) (⟨Fin.elim0,f⟩ : Env M 0))

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {w χ μ ν r A β W : M.Domain}

theoremₛ EarlySubsets.traces (early : EarlySubsets I A β W) (ob : M.IsOrdinal β)
    (club : ShortCuts I χ β W) : ∃ B, ShortClub I χ β B ∧ LateTraces I A β B := by
  obtain_dep ⟨B,short,cuts⟩ := club
  refine ⟨B,short,?_⟩
  intro v vb acc
  obtain_dep ⟨x,xw,read⟩ := cuts v vb acc
  obtain_dep ⟨d,db,vd,lim,all⟩ := early v vb x xw (fun y yx => ((read y).mp yx).2)
  exact ⟨d,db,(ob.mem db).transitive v vd,lim,fun P dp => ⟨x,all P dp,read⟩⟩

theoremₛ RootTable.late (tab : RootTable k w χ μ r A) (mo : M.IsOrdinal μ)
    {Δ : M.Domain} (cd : Oc_club_d μ Δ)
    (ok : ∀ β, M.mem β Δ → M.IsCofinality I ν β →
      ∃ W, EarlySubsets I A β W ∧ ShortCuts I χ β W) : LateLaw I χ μ ν := by
  obtain_dep ⟨P,fn⟩ := tab.1
  refine ⟨Δ,A,cd,?_,?_⟩
  · intro d dm _
    obtain_dep ⟨B,_,db⟩ := fn.2.2 d dm
    exact ⟨B,db,(tab.2 d B db).2.1⟩
  intro β bd cf
  obtain_dep ⟨W,st,club⟩ := ok β bd cf
  exact st.traces C (mo.mem (cd.1.1 β bd)) club

theoremₛ catalogue_counterdata (law : WeakDichotomyLaw k) (charts : SuccessorChartsLaw k)
    (hw : M.IsOmega w) (wc : M.mem w χ) (cc : M.IsCardinal I χ)
    (sing : ∃ i, M.mem i χ ∧ M.IsCofinality I i χ)
    (next : M.IsHartogsNumber I μ χ) (one : M.IsHartogsNumber I ν w) (fail : ¬ ObjectW I w ν μ) :
    ∃ H J R ρ r F T Γ A Δ, LocalCharts k w χ μ H J R ∧ M.SuccessorOf ρ χ ∧
      M.mem ρ r ∧ M.mem r μ ∧ Oc_club_filter_d μ F ∧ ArchiveTable k w χ μ r F J R T Γ ∧
      RootTable k w χ μ r A ∧ Oc_club_d μ Δ ∧ M.MemberSubset Δ Γ ∧
      (∀ β, M.mem β Δ → CatalogueAt k w χ μ r F J R A β) ∧
      ∀ D, Oc_club_d μ D → ∃ β, M.mem β Δ ∧ M.mem β D ∧ M.IsCofinality I ν β ∧ MissesCuts I χ A β := by
  obtain_dep ⟨i,ic,cf⟩ := sing
  obtain_dep ⟨H,J,R,loc⟩ := charts w χ i μ hw cc cf ic next
  have bound := (law w χ μ ν hw wc cc next one).resolve_left fail
  obtain_dep ⟨X,U,_,_,it,sub⟩ := (escapes_all C next loc bound).1
  obtain_dep ⟨ρ,r,F,T,Γ,A,Δ,succ,rr,rm,club,arch,tab,cd,dg,all⟩ :=
    catalogue_seeded C hw wc cc next loc.2.2.2.2.2 ⟨X,U,it,sub⟩
  refine ⟨H,J,R,ρ,r,F,T,Γ,A,Δ,loc,succ,rr,rm,club,arch,tab,cd,dg,all,?_⟩
  intro D cD
  apply Classical.byContradiction
  intro no
  have inf : M.IsInfiniteCardinal I w χ := ⟨cc,ZF.exists_inclusionInjection Z I (cc.1.transitive _ wc)⟩
  have stage := comparison_stage C hw inf next club
  obtain_dep ⟨E,ce,both⟩ := oc_inter_club_l I Z hw stage.1 stage.2.1 cd cD
  apply fail
  apply w_of_late C hw wc cc next one
  apply tab.late C next.1 ce
  intro β be co
  obtain ⟨bd,bD⟩ := (both β).mp be
  exact Classical.byContradiction fun miss =>
    no ⟨β,bd,bD,co,fun W early cut => miss ⟨W,early,cut⟩⟩

theoremₛ catalogue_failure (law : WeakDichotomyLaw k) (charts : SuccessorChartsLaw k) :
    CatalogueFailureLaw k := by
  intro w χ μ ν hw wc cc sing next one fail
  haveₛ⟨H,J,R,_,r,F,T,Γ,A,Δ,loc,_,_,rest⟩ :=
    catalogue_counterdata C law charts hw wc cc sing next one fail
  exact ⟨H,J,R,loc,r,F,T,Γ,A,Δ,rest⟩

theoremₛ catalogueFailure_of_weak_derives :
    Derives noMeasurableTheory (implication weakDichotomy catalogueFailure) := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨c,_⟩ := models_iff.mp h
  let z := ZFC.models_zf_l c
  rw [implication_iff,weakDichotomy_iff z,catalogueFailure_iff z]
  exact fun law => catalogue_failure c law
    ((successorCharts_iff z).mp (FirstOrderSemantics.sound_l h successorCharts_derives))

end InfinitaryCombinatorics.DoddJensen.Guessing
