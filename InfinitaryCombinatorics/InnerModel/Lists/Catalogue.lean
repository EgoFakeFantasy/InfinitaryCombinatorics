import InfinitaryCombinatorics.InnerModel.Lists.EarlySubsets
import InfinitaryCombinatorics.InnerModel.Lists.ActiveFailure

/-! # The early-subset catalogue in the object theory

One sequence works on a club. At each point a single iterable level
contains the original charts below it and bounds all partial graphs.
This theorem supplies the catalogue, without asserting that a short
club through the point has already been selected.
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

set_predicate CatalogueAt / catalogueAt_m (w χ μ r F J R A β) in M using p,p.1,I :=
  ⟪χ ∈ β ∧ Formula.satisfies_isLimitOrdinal_iff(β) ∧
    ∃ s d a Y c W V, FirstReaching(w,μ,r,F,β,s,d,a,Y) ∧ LowerRows(χ,μ,J,R,F,β,a) ∧
      LastRegular(χ,μ,J,R,F,β,a,Y,c,W) ∧ μ ∈ W ∧ Ra_cut_d(F,W,V) ∧
      Dj_iterable_d(μ,W,V) ∧ EarlySubsets(A,β,W)⟫

set_predicate Catalogue / catalogue_m (w χ μ H J R) in M using p,p.1,I :=
  ⟪RegionCharts(χ,μ,H,J,R) ∧ ∃ r F T Γ A Δ, r ∈ μ ∧ Oc_club_filter_d(μ,F) ∧
    ArchiveTable(w,χ,μ,r,F,J,R,T,Γ) ∧ RootTable(w,χ,μ,r,A) ∧
    Oc_club_d(μ,Δ) ∧ Δ ⊆ Γ ∧ ∀ β ∈ Δ, CatalogueAt(w,χ,μ,r,F,J,R,A,β)⟫

set_predicate CatalogueLaw / catalogueLaw_m () in M using p,p.1,I :=
  ⟪∀ w χ μ H J R, Formula.satisfies_isOmega_iff(w) → w ∈ χ →
    Formula.satisfies_isCardinal_iff(χ) → hartogs_sat_l(μ,χ) →
    RegionCharts(χ,μ,H,J,R) → (∃ X U, Dj_iterable_d(μ,X,U) ∧ H ⊆ X) → Catalogue(w,χ,μ,H,J,R)⟫

end

def earlyCatalogue : Sentence := ⟨catalogueLaw_m,catalogueLaw_m_freeClosed⟩

theoremₛ earlyCatalogue_iff (Z : M.Models ZF) :
    M.SatisfiesSentence earlyCatalogue ↔ CatalogueLaw (ZF.modelsKP Z) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed earlyCatalogue f).symm.trans
    (catalogueLaw_sat_l (ZF.modelsKP Z) (⟨Fin.elim0,f⟩ : Env M 0))

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

theoremₛ catalogue_seeded {w χ μ H J R : M.Domain}
    (hw : M.IsOmega w) (wc : M.mem w χ) (cc : M.IsCardinal I χ)
    (next : M.IsHartogsNumber I μ χ) (rows : RegionCharts k χ μ H J R)
    (data : ∃ X U, Dj_iterable_d k μ X U ∧ M.MemberSubset H X) :
    ∃ ρ r F T Γ A Δ, M.SuccessorOf ρ χ ∧ M.mem ρ r ∧ M.mem r μ ∧ Oc_club_filter_d μ F ∧
      ArchiveTable k w χ μ r F J R T Γ ∧ RootTable k w χ μ r A ∧ Oc_club_d μ Δ ∧
      M.MemberSubset Δ Γ ∧ ∀ β, M.mem β Δ → CatalogueAt k w χ μ r F J R A β := by
  obtain_dep ⟨X,U,it,sub⟩ := data
  have inf : M.IsInfiniteCardinal I w χ :=
    ⟨cc,ZF.exists_inclusionInjection Z I (cc.1.transitive _ wc)⟩
  have cm := (next.2 χ cc.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  obtain_dep ⟨F,club⟩ := oc_club_filter_exists_l Z μ
  have stage := comparison_stage C hw inf next club
  have lm := stage.2.1.isLimitOrdinal
  obtain_dep ⟨ρ,op,succ⟩ := KP.ordinal_successor_l k cc.1
  obtain_dep ⟨v,vm,cv⟩ := lm.2.2 χ cm
  have pm : M.mem ρ μ := by
    have pv : M.MemberSubset ρ v := fun i hi =>
      ((succ i).mp hi).elim ((lm.1.mem vm).transitive χ cv i) (fun eq => Z.1.eq_of_same_members i χ eq ▸ cv)
    exact KP.ordinal_mem_transitive_of_subset_l k op (lm.1.mem vm) pv lm.1.transitive vm
  obtain_dep ⟨r,rm,rr⟩ := lm.2.2 ρ pm
  obtain_dep ⟨T,Γ,h⟩ := archive_diagonal C hw inf next club succ rr rm it sub rows
  obtain_dep ⟨A,tab⟩ := h.root_table C hw inf next club rm rows
  obtain_dep ⟨Δ,cd,read⟩ := accumulation_club C hw stage.1 stage.2.1 h.2.2.1
  have dg : M.MemberSubset Δ Γ := fun β bd =>
    h.2.2.1.1.2 β (cd.1.1 β bd) (read β bd)
  refine ⟨ρ,r,F,T,Γ,A,Δ,succ,rr,rm,club,h,tab,cd,dg,?_⟩
  intro β bd
  have bm := cd.1.1 β bd
  have acc := read β bd
  have lim := acc.limit_l (lm.1.mem bm)
  have cb := (h.2.2.2 β (dg _ bd)).1
  obtain_dep ⟨s,d,a,Y,first⟩ := h.first Z (dg _ bd)
  have lo := h.lower C hw stage (dg _ bd) first
  have cmp := first.2.2.1
  obtain_dep ⟨c,W,last⟩ := lo.predecessor Z lim cb (cmp.1.level_l Z).1 cmp.2.1
  obtain_dep ⟨b,bb,hb⟩ := lim.2.2 χ cb
  have mw := (last.2.2.2.2.1 b bb hb).1
  obtain_dep ⟨V,cut,iter⟩ := cmp.initial C hw stage last.2.1 last.2.2.1 last.1 mw
  refine ⟨cb,lim,s,d,a,Y,c,W,V,first,lo,last,mw,cut,iter,?_⟩
  rcases last.2.2.2.2.2 with ⟨_,same,al⟩ | ⟨ca,_⟩
  · have eq := Z.1.eq_of_same_members W Y same
    exact eq.symm ▸ lo.limit C hw inf next club succ rr rm rows tab cb bm lim first al
  exact lo.segment C hw inf next club succ rr rm rows tab cb bm lim first ca last.2.2.1

theoremₛ catalogue_law : CatalogueLaw k := by
  intro w χ μ H J R hw wc cc next rows data
  haveₛ⟨_,r,F,T,Γ,A,Δ,_,_,h⟩ := catalogue_seeded C hw wc cc next rows data
  exact ⟨rows,r,F,T,Γ,A,Δ,h⟩

theoremₛ earlyCatalogue_derives : Derives ZFC earlyCatalogue := by
  apply Jensen.of_models (.zf .extensionality)
  intro N h
  exact (earlyCatalogue_iff (ZFC.models_zf_l h)).mpr (catalogue_law h)

end InfinitaryCombinatorics.DoddJensen.Guessing
