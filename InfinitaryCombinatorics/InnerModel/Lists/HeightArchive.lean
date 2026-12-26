import InfinitaryCombinatorics.InnerModel.Lists.JointNumbering
import InfinitaryCombinatorics.InnerModel.RegionCharts

/-! # A small transitive archive and a club for each numbering pair

The archive contains all short codes through the comparison height,
including the entire last fibre. One tail bound works for every
ordinal below μ in its transitive closure.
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

set_predicate HeightArchive / heightArchive_m (w χ μ r F a B) in M using p,I :=
  ⟪Formula.satisfies_isTransitive_iff(B) ∧ Formula.satisfies_cardinalLessOrEqual_iff(B,χ) ∧
    ∀ s, Dj_short_d(w,r,s) → ∀ t, Dj_mheight_d(w,μ,F,s,t) → t ⊆ a → s ∈ B⟫

set_predicate ArchiveCut / archiveCut_m (μ Y B β) in M using p.1 :=
  ⟪RegularCut(Y,β) ∧ ∀ d ∈ B, d ∈ μ → d ∈ β⟫

set_predicate ArchiveRow / archiveRow_m (w χ μ r F J R b D) in M using p,I,p.1 :=
  ⟪Oc_club_d(μ,D) ∧ (χ ∈ b → ∃ s d a Y B, Dj_short_d(w,r,s) ∧ b ∈ d ∧
    Compared(w,μ,F,s,d,a,Y) ∧
    (∃ f ∈ Y, Formula.satisfies_orderedPairMem_iff(b,f,J)) ∧
    (∃ g ∈ Y, Formula.satisfies_orderedPairMem_iff(b,g,R)) ∧
    HeightArchive(w,χ,μ,r,F,a,B) ∧ ∀ β ∈ D, ArchiveCut(μ,Y,B,β))⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {w χ μ r ρ F X U b s d a Y B H J R : M.Domain}
variable (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w χ)
  (next : M.IsHartogsNumber I μ χ)
include hw inf next

theoremₛ archive_club (sz : M.CardinalLessOrEqual I B χ)
    (cuts : ∃ E, Oc_club_d μ E ∧ ∀ β, M.mem β E → RegularCut (M := M) Y β) :
    ∃ D, Oc_club_d μ D ∧ ∀ β, M.mem β D → ArchiveCut (M := M) μ Y B β := by
  obtain_dep ⟨E,ce,all⟩ := cuts
  have reg := ZFC.hartogs_regular_l I C hw inf next
  have wm := (next.2 w (hw.isOrdinal k)).mpr inf.2
  have cm := (next.2 χ inf.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  obtainₛ A,read := ⟪x ∈ B | x ∈ μ⟫
  obtainₛ _,inc := ⟪A ↪ B⟫ using I via (fun x h => ((read x).mp h).1)
  obtain_dep ⟨_,small⟩ := sz
  obtain_dep ⟨i,im,upper⟩ := (ZF.small_subset_bounded_l I Z reg (fun x h => ((read x).mp h).2)
    cm (ZF.exists_compositionInjection Z I inc small)).exists_bound
  obtain_dep ⟨L,cl,tail⟩ := oc_tail_club_l k reg.isLimitOrdinal im
  obtain_dep ⟨D,cd,both⟩ := oc_inter_club_l I Z hw wm reg ce cl
  refine ⟨D,cd,?_⟩
  intro β bd
  obtain ⟨be,bl⟩ := (both β).mp bd
  obtain ⟨bm,ib⟩ := (tail β).mp bl
  refine ⟨all β be,?_⟩
  intro x xb xm
  exact (upper x ((read x).mpr ⟨xb,xm⟩)).elim (fun eq => eq.symm ▸ ib)
    ((next.1.mem bm).transitive i ib x)

theoremₛ Compared.archive (h : Compared k w μ F s d a Y)
    (rm : M.mem r μ) (short : Dj_short_d k w r s) (club : Oc_club_filter_d μ F) :
    ∃ B D, HeightArchive k w χ μ r F a B ∧ Oc_club_d μ D ∧
      ∀ β, M.mem β D → ArchiveCut (M := M) μ Y B β := by
  obtain_dep ⟨B,tr,sz,_,_,_,all⟩ := comparison_envelope C hw inf next rm short
  obtain_dep ⟨D,cd,cuts⟩ := archive_club C hw inf next sz (h.cuts C hw (comparison_stage C hw inf next club))
  exact ⟨B,D,⟨tr,sz,fun u hu t ht sub => all u hu (height_le Z ht h.1 sub)⟩,cd,cuts⟩

theoremₛ archive_row (club : Oc_club_filter_d μ F)
    (succ : M.SuccessorOf ρ χ) (rr : M.mem ρ r) (rm : M.mem r μ)
    (it : Dj_iterable_d k μ X U) (sub : M.MemberSubset H X)
    (rows : RegionCharts k χ μ H J R) (bm : M.mem b μ) :
    ∃ D, ArchiveRow k w χ μ r F J R b D := by
  by_cases cb : M.mem χ b
  · obtain_dep ⟨f,fh,bf,nf⟩ := chart_injection k rows bm
    obtain_dep ⟨g,gh,bg,ng⟩ := chart_surjection k rows bm ⟨χ,cb⟩
    obtain_dep ⟨s,d,a,Y,short,bd,cmp,fy,gy⟩ := simultaneous_numberings C hw inf next club
      succ rr rm it cb bm (sub f fh) (.inl nf) (sub g gh) (.inr ng)
    obtain_dep ⟨B,D,archive,cd,closed⟩ := cmp.archive C hw inf next rm short club
    exact ⟨D,cd,fun _ => ⟨s,d,a,Y,B,short,bd,cmp,⟨f,fy,bf⟩,⟨g,gy,bg⟩,archive,closed⟩⟩
  exact ⟨μ,oc_self_club_l (ZFC.hartogs_regular_l I C hw inf next).isLimitOrdinal,
    fun h => (cb h).elim⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
