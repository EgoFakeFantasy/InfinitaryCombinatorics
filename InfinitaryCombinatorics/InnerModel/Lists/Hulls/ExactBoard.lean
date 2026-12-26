import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ExactAt
import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Obstruction

/-! # One small table works at all points of uncountable cofinality on a club

There is no cofinality parameter in the construction of the table. The
restriction to a club is removed separately by normal reindexing.
同一张表同时适用于闭无界集上所有不可数共尾点。正规重编号另行处理。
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

set_predicate ExactOn / exactOn_m (w χ μ Γ Q) in M using I :=
  ⟪Oc_club_d(μ,Γ) ∧ (∃ S, Formula.satisfies_isFunctionFromTo_iff(Q,μ,S)) ∧
    (∀ ξ P, Formula.satisfies_orderedPairMem_iff(ξ,P,Q) →
      Formula.satisfies_cardinalLessOrEqual_iff(P,χ)) ∧
    ∀ β ∈ Γ, ∀ ν, Formula.satisfies_isCofinality_iff(ν,β) → w ∈ ν →
      ∃ D, ShortClub(χ,β,D) ∧ ListTraces(Q,β,D)⟫

end

variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {ν : M.Domain}

theoremₛ exact_board (hw : M.IsOmega w) (wc : M.mem w χ) (cc : M.IsCardinal I χ)
    (next : M.IsHartogsNumber I μ χ) (rows : RegionCharts k χ μ H J R)
    (data : ∃ X U, Dj_iterable_d k μ X U ∧ M.MemberSubset H X) :
    ∃ Γ Q, ExactOn I w χ μ Γ Q := by
  haveₛ⟨s,r,F,T,Γ,A,Δ,succ,sr,rm,fil,arch,tab,cd,_,all⟩ :=
    catalogue_seeded C hw wc cc next rows data
  have inf : M.IsInfiniteCardinal I w χ :=
    ⟨cc,ZF.exists_inclusionInjection Z I (cc.1.transitive _ wc)⟩
  haveₛ⟨Q,board⟩ := trace_board C hw inf next fil succ rows arch tab
  have stage := comparison_stage C hw inf next fil
  haveₛ⟨E,ce,ht⟩ := fixed_height_club C hw stage.1 stage.2.1 rm
  haveₛ⟨G,cg,both⟩ := oc_inter_club_l I Z hw stage.1 stage.2.1 cd ce
  refine ⟨G,Q,cg,board.1,fun ξ P e => (board.2 ξ P e).1,?_⟩
  intro β bg ν cf wn
  obtain ⟨bd,be⟩ := (both β).mp bg
  exact (all β bd).exact C hw wc inf next fil succ sr rm (ht β be).1 rows
    (cg.1.1 β bg) cf wn board

end InfinitaryCombinatorics.DoddJensen.Guessing
