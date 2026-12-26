import InfinitaryCombinatorics.InnerModel.Lists.MouseBound

/-! # One small transitive catalogue at each critical point

Choose the catalogues before choosing any of the bounded subsets.
The strict comparison against the numbering of the critical point
bounds every short mouse at that point by a single height.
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

set_predicate RootRow / rootRow_m (w χ r d B) in M using p,I,p.1 :=
  ⟪Formula.satisfies_isTransitive_iff(B) ∧ Formula.satisfies_cardinalLessOrEqual_iff(B,χ) ∧
    (χ ∈ d → ∀ s X U, Dj_short_d(w,r,s) → Rd_triple_d(s,d,X,U) → s ∈ B)⟫

set_predicate RootTable / rootTable_m (w χ μ r A) in M using p,I,p.1 :=
  ⟪(∃ P, Formula.satisfies_isFunctionFromTo_iff(A,μ,P)) ∧
    ∀ d B, rd_entry0_sat_l(d,B,A) → RootRow(w,χ,r,d,B)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {w χ μ r F s d T Γ J R H A X U : M.Domain}

theoremₛ ArchiveTable.root_table (table : ArchiveTable k w χ μ r F J R T Γ)
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w χ)
    (next : M.IsHartogsNumber I μ χ) (club : Oc_club_filter_d μ F)
    (rm : M.mem r μ) (rows : RegionCharts k χ μ H J R) :
    ∃ A, RootTable k w χ μ r A := by
  let φ : BinarySchema 3 := ⟨closedₛ rootRow_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ξ := (⟨fun _ => w,fun _ => w⟩ : Env M 1).push χ |>.push r
  have read d B : φ.denote ξ d B ↔ RootRow k w χ r d B := readₛ rootRow_sat_l k ..
  obtain_dep ⟨P,A,fn,pick⟩ := ZFC.collect_choice_l I C φ ξ μ (by
    intro d dm
    by_cases cd : M.mem χ d
    · obtain_dep ⟨D,_,row⟩ := table.at_index C dm
      obtain_dep ⟨t,e,b,V,B,_,_,hi,⟨f,fv,df⟩,_,arch,_⟩ := row.2 cd
      refine ⟨B,(read d B).mpr ⟨arch.1,arch.2.1,?_⟩⟩
      intro _ s X U short tag
      obtain_dep ⟨a,Y,h⟩ := compare_short C hw inf next club rm short tag
      have ob := (hi.1.level_l Z).1
      have ab := h.strict C hw (comparison_stage C hw inf next club) cd (fun _ h => h)
        ob hi.2.1 fv (.inl (rows.2.2.1 d f df))
      exact arch.2.2 s short a h.1 (ob.transitive a ab)
    · exact ⟨χ,(read d χ).mpr ⟨inf.1.1.transitive,
        ZF.exists_inclusionInjection Z I (fun _ h => h),fun h => (cd h).elim⟩⟩)
  exact ⟨A,⟨P,fn⟩,fun d B db => (read d B).mp (pick d B db)⟩

theoremₛ RootTable.includes (table : RootTable k w χ μ r A) (cd : M.mem χ d)
    (short : Dj_short_d k w r s) (tag : Rd_triple_d s d X U) {x : M.Domain}
    (xx : M.mem x X) {B : M.Domain} (db : Rd_entry_d d B A) : M.mem x B := by
  have row := table.2 d B db
  have sb := row.2.2 cd s X U short tag
  exact row.1 X (rd_triple_mem_l tag row.1 sb).2.1 x xx

theoremₛ Compared.limit (h : Compared k w μ F s d X U) : M.IsLimitOrdinal d := by
  obtain_dep ⟨_,_,_,tag,_,_⟩ := h.2.2
  obtain_dep ⟨_,_,_,⟨_,_,_,code,m,_⟩,_⟩ := h.1
  obtain ⟨rfl,_,_⟩ := rd_triple_injective_l tag code
  exact (m.2.1.stage_l Z).limit_l

end InfinitaryCombinatorics.DoddJensen.Guessing
