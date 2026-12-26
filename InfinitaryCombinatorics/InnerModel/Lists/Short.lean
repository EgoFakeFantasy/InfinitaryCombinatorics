import InfinitaryCombinatorics.InnerModel.Lists.Statement
import YesMetaZFC.SetTheory.Ideal.ClubSquareInduction
import YesMetaZFC.SetTheory.Ideal.ClubClosure
import YesMetaZFC.SetTheory.Ideal.ClubNormal

/-! # Short clubs in a single model

We use the rank of the actual subset of the ordinal. Its values on a
proper trace are unchanged. Smallness additionally gives a strict bound
on its order type.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}}


variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ μ β γ A B : M.Domain}

theoremₛ ShortClub.trace (ord : M.IsOrdinal β) (club : ShortClub I χ γ A)
    (bc : Oc_club_d β B) (cut : ∀ x, M.mem x B ↔ M.mem x A ∧ M.mem x β) :
    ShortClub I χ β B := by
  obtain_dep ⟨_,τ,r,hr,tχ⟩ := club
  obtain_dep ⟨σ,s,hs⟩ := or_subset_rank_l I Z ord bc.1.1
  refine ⟨bc,σ,s,hs,fun j js => ?_⟩
  obtain_dep ⟨x,xb,xj⟩ := hs.2.1.2 j js
  obtain_dep ⟨i,it,xi⟩ := hr.2.1.1.1.2.2 x ((cut x).mp xb).1
  exact tχ j ((or_subset_rank_restrict_l I Z ord cut hr hs xi xj) ▸ it)

theoremₛ shortClub_of_small (card : M.IsCardinal I χ) (ao : M.IsOrdinal γ)
    (club : Oc_club_d γ A) {a} (lt : M.mem a χ) (small : M.CardinalLessOrEqual I A a) :
    ShortClub I χ γ A := by
  obtain_dep ⟨τ,r,hr⟩ := or_subset_rank_l I Z ao club.1.1
  refine ⟨club,τ,r,hr,?_⟩
  rcases KP.ordinal_trichotomy_l k hr.1 card.1 with e | less | greater
  · exact e ▸ fun _ h => h
  · exact card.1.transitive τ less
  obtain_dep ⟨f,fi⟩ := ZFC.surjection_bound_l I C hr.2.1.1.1 hr.2.1.2
  obtain_dep ⟨g,gi⟩ := small
  obtainₛ _, inc := ⟪χ ↪ τ⟫ using I via (hr.1.transitive χ greater)
  obtain_dep ⟨p,pi⟩ := ZF.exists_compositionInjection Z I inc fi
  exact (ZF.cardinal_not_le_member_l I Z card lt
    (ZF.exists_compositionInjection Z I pi gi)).elim

/-- The direct candidate is a subset of the closure of a single
filtration cut. The same cut bounds the cardinality of the candidate. -/
theoremₛ direct_short {z S D T i}
    (hw : M.IsOmega w) (wk : M.mem w χ) (ck : M.IsCardinal I χ) (ao : M.IsOrdinal γ)
    (series : Oc_shelah_series_d I χ z γ S) (di : M.PairMember I i D S)
    (read : Oc_shelah_direct_d γ T D A) (club : Oc_club_d γ A) : ShortClub I χ γ A := by
  obtain_dep ⟨sub,a,ak,sm⟩ := series.1.2.2.1 i D di
  obtain_dep ⟨E,ee,_,b,bk,eb⟩ := oc_small_closure_l I Z hw ck wk ao sub ak sm
  have ae : M.MemberSubset A E := by
    intro x h
    obtain_dep ⟨xa,alt⟩ := (read x).mp h
    exact (ee x).mpr ⟨xa,alt.imp And.left id⟩
  obtainₛ _, inc := ⟪A ↪ E⟫ using I via ae
  obtain_dep ⟨_,j⟩ := eb
  exact shortClub_of_small C ck ao club bk (ZF.exists_compositionInjection Z I inc j)

end InfinitaryCombinatorics.DoddJensen.Guessing
