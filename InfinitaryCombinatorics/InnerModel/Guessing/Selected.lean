import InfinitaryCombinatorics.InnerModel.Guessing.Sequences

/-! # Selected ranks and their traces

Select precisely those club points whose ranks occur on the fixed
cofinal sequence for its type. A proper trace retains all earlier
selected points and at most countably many points at cofinality ω₁.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Ideal
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate RankIndex / rankIndex_m (s r b i) in M using I :=
  ⟪∃ j, Formula.satisfies_orderedPairMem_iff(i,j,s) ∧
    Formula.satisfies_orderedPairMem_iff(b,j,r)⟫

set_predicate Chosen / chosen_m (ν s r b) in M using I :=
  ⟪∃ i ∈ ν, RankIndex(s,r,b,i)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w ν γ τ σ s B r A p β : M.Domain}

theoremₛ selected_cofinal (club : Oc_club_d γ B) (go : M.IsOrdinal γ)
    (rank : Or_subset_rank_d I B τ r) (seq : M.IsCofinalOrdinalSequence I s ν τ)
    {z : M.Domain} (zg : M.mem z γ) :
    ∃ b, M.mem b B ∧ M.mem z b ∧ Chosen I ν s r b := by
  obtain_dep ⟨a,ab,za⟩ := club.2 z zg
  obtain_dep ⟨l,lt',al⟩ := rank.2.1.1.1.2.2 a ab
  obtain_dep ⟨i,iv,j,jt,ij,lj⟩ := index_above C seq lt'
  obtain_dep ⟨b,bb,bj⟩ := rank.2.1.2 j jt
  have ab' := (Jensen.Square.rank_lt_iff Z rank bj al).mpr lj
  exact ⟨b,bb,(go.mem (club.1.1 b bb)).transitive a ab' z za,i,iv,j,ij,bj⟩

theoremₛ selected_trace (bo : M.IsOrdinal β)
    (rank : Or_subset_rank_d I B τ r) (small : Or_subset_rank_d I A σ p)
    (cut : ∀ x, M.mem x A ↔ M.mem x B ∧ M.mem x β)
    {b : M.Domain} (ba : M.mem b A) (h : Chosen I ν s r b) : Chosen I ν s p b := by
  obtain_dep ⟨i,iv,j,ij,bj⟩ := h
  obtain_dep ⟨l,_,bl⟩ := small.2.1.1.1.2.2 b ba
  have same := or_subset_rank_restrict_l I Z bo cut rank small bj bl
  exact ⟨i,iv,j,ij,same.symm ▸ bl⟩

theoremₛ selected_countable (one : M.IsHartogsNumber I ν w)
    (rank : Or_subset_rank_d I B σ r) (short : M.mem σ τ)
    (seq : M.IsCofinalOrdinalSequence I s ν τ)
    {U : M.Domain} (all : ∀ b, M.mem b U → Chosen I ν s r b) :
    M.CardinalLessOrEqual I U w := by
  obtain_dep ⟨l,lv,a,at',la,sa⟩ := index_above C seq short
  let φ : BinarySchema 2 := ⟨closedₛ rankIndex_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let env : Env M 2 := ⟨Fin.cases s (fun _ => r),fun _ => s⟩
  have read b i : φ.denote env b i ↔ RankIndex I s r b i := readₛ rankIndex_sat_l I ..
  refine transLE C (code_bound C φ env read ?_ ?_ ?_) ((one.2 l (one.1.mem lv)).mp lv)
  · intro b h
    obtain_dep ⟨i,_,idx⟩ := all b h
    exact ⟨i,idx⟩
  · rintro b i ⟨j,ij,bj⟩
    have iv := seq.isSetFunctionFromTo.input_mem_of_pairMember ij
    have js := rank.2.1.1.1.output_mem_of_pairMember bj
    have ao := seq.isLimitOrdinal.1.mem at'
    have ja := ao.transitive σ sa j js
    rcases KP.ordinal_trichotomy_l k (one.1.mem iv) (one.1.mem lv) with e | h | h
    · subst i
      have same := seq.isSetFunctionFromTo.1.2 l j a ij la
      exact (KP.mem_irrefl_d k a (same ▸ ja)).elim
    · exact h
    have aj := seq.isIncreasing.2 l lv i iv h a j la ij
    exact (KP.mem_irrefl_d k a (ao.transitive j ja a aj)).elim
  rintro b c i ⟨j,ij,bj⟩ ⟨q,iq,cq⟩
  have same := seq.isSetFunctionFromTo.1.2 i j q ij iq
  exact rank.2.1.1.2 b c q (same ▸ bj) cq

end InfinitaryCombinatorics.DoddJensen.Guessing
