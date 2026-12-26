import InfinitaryCombinatorics.InnerModel.Lists.HeightArchive

/-! # One internally chosen sequence of clubs and its diagonal intersection

Each chosen club below the current cut supplies a terminal level on
which the cut is regular. Its whole archive is bounded below the cut.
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

set_predicate ArchiveTable / archiveTable_m (w χ μ r F J R T Γ) in M using p,I,p.1 :=
  ⟪(∃ P, Formula.satisfies_isFunctionFromTo_iff(T,μ,P)) ∧
    (∀ b D, rd_entry0_sat_l(b,D,T) → ArchiveRow(w,χ,μ,r,F,J,R,b,D)) ∧
    Oc_club_d(μ,Γ) ∧ ∀ β ∈ Γ, χ ∈ β ∧
      ∀ b ∈ β, ∀ D, rd_entry0_sat_l(b,D,T) → β ∈ D⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {w χ μ r ρ F J R T Γ H X U s d a Y β b D : M.Domain}

theoremₛ archive_diagonal (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w χ)
    (next : M.IsHartogsNumber I μ χ) (club : Oc_club_filter_d μ F)
    (succ : M.SuccessorOf ρ χ) (rr : M.mem ρ r) (rm : M.mem r μ)
    (it : Dj_iterable_d k μ X U) (sub : M.MemberSubset H X)
    (rows : RegionCharts k χ μ H J R) :
    ∃ T Γ, ArchiveTable k w χ μ r F J R T Γ := by
  let φ : BinarySchema 7 := ⟨closedₛ archiveRow_m (.bound 8) (.bound 7)
    (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ξ := (⟨fun _ => w,fun _ => w⟩ : Env M 1).push χ |>.push μ |>.push r
    |>.push F |>.push J |>.push R
  have read b D : φ.denote ξ b D ↔ ArchiveRow k w χ μ r F J R b D := readₛ archiveRow_sat_l k ..
  obtain_dep ⟨P,T,fn,pick⟩ := ZFC.collect_choice_l I C φ ξ μ (by
    intro b bm
    obtain_dep ⟨D,row⟩ := archive_row C hw inf next club succ rr rm it sub rows bm
    exact ⟨D,(read b D).mpr row⟩)
  have record b D (h : Rd_entry_d b D T) := (read b D).mp (pick b D h)
  have reg := ZFC.hartogs_regular_l I C hw inf next
  have wm := (next.2 w (hw.isOrdinal k)).mpr inf.2
  have cm := (next.2 χ inf.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  obtain_dep ⟨A,ca,diag⟩ := oc_diagonal_club_l I Z hw wm reg (fn0_of_function_l k fn)
    (fun b D h => (record b D h).1)
  obtain_dep ⟨L,cl,tail⟩ := oc_tail_club_l k reg.isLimitOrdinal cm
  obtain_dep ⟨Γ,cg,both⟩ := oc_inter_club_l I Z hw wm reg ca cl
  refine ⟨T,Γ,⟨P,fn⟩,record,cg,?_⟩
  intro β bg
  obtain ⟨ba,bl⟩ := (both β).mp bg
  exact ⟨((tail β).mp bl).2,fun b bb D bd => ((diag β).mp ba).2 b D bb bd⟩

theoremₛ ArchiveTable.at_index (h : ArchiveTable k w χ μ r F J R T Γ)
    (bm : M.mem b μ) : ∃ D, Rd_entry_d b D T ∧ ArchiveRow k w χ μ r F J R b D := by
  obtain_dep ⟨P,fn⟩ := h.1
  obtain_dep ⟨D,_,bd⟩ := fn.2.2 b bm
  exact ⟨D,bd,h.2.1 b D bd⟩

/-- A candidate whose root reaches β must be strictly above each
archived level indexed below β. -/
theoremₛ higher_than_archive (hw : M.IsOmega w) (stage : Dj_compare_stage_d k w μ F)
    (short : Dj_short_d k w r s) (h : Compared k w μ F s d a Y)
    (bd : M.MemberSubset β d) {t u B Z' : M.Domain} (ht : Dj_mheight_d k w μ F t u)
    (archive : HeightArchive k w χ μ r F u B) (cut : ArchiveCut (M := M) μ Z' B β) :
    M.mem u a := by
  obtain_dep ⟨_,_,_,tag,ux,run⟩ := h.2.2
  have dm := (terminal_law C w μ d _ _ Y _ hw stage.1 stage.2.1 ux run).1
  have oa := (h.1.level_l Z).1
  have ou := (ht.level_l Z).1
  have no (sub : M.MemberSubset a u) : False := by
    have sb := archive.2.2 s short a h.1 sub
    have db := (rd_triple_mem_l tag archive.1 sb).1
    exact KP.mem_irrefl_d k d (bd d (cut.2 d db dm))
  rcases KP.ordinal_trichotomy_l k ou oa with eq | lt | gt
  · exact (no (by rw [eq]; exact fun _ h => h)).elim
  · exact lt
  · exact (no (ou.transitive _ gt)).elim

end InfinitaryCombinatorics.DoddJensen.Guessing
