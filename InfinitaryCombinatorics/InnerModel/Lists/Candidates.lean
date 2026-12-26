import InfinitaryCombinatorics.InnerModel.Lists.Short

/-! # Collecting traces from a bounded family of candidate sequences

Choose an index witnessing each member of a list, internally. The
chosen index function is injective by the two function laws, even when
many candidates give the same club.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}}


section
variable (I : kpair_convention_l.Interpretation M)

set_predicate IndexHit / indexHit_m (D β B i) in M using I :=
  ⟪∃ H, Formula.satisfies_orderedPairMem_iff(i,H,D) ∧
    Formula.satisfies_orderedPairMem_iff(β,B,H)⟫

set_predicate CandidatesAt / candidatesAt_m (D χ β B) in M using I :=
  ⟪ShortClub(χ,β,B) ∧ ∃ i, IndexHit(D,β,B,i)⟫

set_predicate CandidatesList / candidatesList_m (D χ β P) in M using I :=
  ⟪∀ B, B ∈ P ↔ CandidatesAt(D,χ,β,B)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {χ μ ν D R β P : M.Domain}

theoremₛ candidates_row (df : M.IsSetFunctionFromTo I D χ R)
    (funct : ∀ i H, M.PairMember I i H D → M.IsSetFunction I H)
    (row : CandidatesList I D χ β P) : ListRow I χ β P := by
  let φ : BinarySchema 2 := ⟨closedₛ indexHit_m (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ := (⟨fun _ => D,fun _ => D⟩ : Env M 1).push β
  have read B i : φ.denote ρ B i ↔ IndexHit I D β B i := readₛ indexHit_sat_l I ..
  obtain_dep ⟨_,f,fn,pick⟩ := ZFC.collect_choice_l I C φ ρ P (by
    intro B bp
    obtain_dep ⟨i,hi⟩ := ((row B).mp bp).2
    exact ⟨i,(read B i).mpr hi⟩)
  have key B i (bi : M.PairMember I B i f) := (read B i).mp (pick B i bi)
  refine ⟨⟨f,⟨fn.1,fn.2.1,?_⟩,?_⟩,fun B bp => ((row B).mp bp).1⟩
  · intro B bp
    obtain_dep ⟨i,_,bi⟩ := fn.2.2 B bp
    obtain_dep ⟨_,ih,_⟩ := key B i bi
    exact ⟨i,df.input_mem_of_pairMember ih,bi⟩
  · intro A B i ai bi
    obtain_dep ⟨H,ih,ba⟩ := key A i ai
    obtain_dep ⟨G,ig,bb⟩ := key B i bi
    obtain rfl := df.1.2 i H G ih ig
    exact (funct i H ih).2 β A B ba bb

theoremₛ candidates_table (D χ μ : M.Domain) :
    ∃ S F, M.IsSetFunctionFromTo I F μ S ∧
      ∀ β P, M.PairMember I β P F → CandidatesList I D χ β P := by
  let φ : BinarySchema 2 := ⟨closedₛ candidatesList_m (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ := (⟨fun _ => D,fun _ => D⟩ : Env M 1).push χ
  have read β P : φ.denote ρ β P ↔ CandidatesList I D χ β P := readₛ candidatesList_sat_l I Z.1 ..
  obtain_dep ⟨S,F,fn,pick⟩ := ZFC.collect_choice_l I C φ ρ μ (by
    intro x _
    obtainₛ Q, pow := ⟪𝒫(x)⟫ via Z
    obtainₛ P, cut := ⟪B ∈ Q | CandidatesAt(D,χ,x,B)⟫ using I
    exact ⟨P,(read x P).mpr fun B => (cut B).trans
      ⟨And.right,fun h => ⟨(pow B).mpr h.1.1.1.1,h⟩⟩⟩)
  exact ⟨S,F,fn,fun β P bp => (read β P).mp (pick β P bp)⟩

/-- Take the lists of all short club entries at each coordinate. Good
candidates keep all their traces in these lists, regardless of how the
other entries were chosen. -/
theoremₛ lists_from_candidates (ord : M.IsOrdinal μ)
    (df : M.IsSetFunctionFromTo I D χ R)
    (funct : ∀ i H, M.PairMember I i H D → M.IsSetFunction I H)
    (ready : ∀ γ, M.mem γ μ → M.IsCofinality I ν γ →
      ∃ A, ShortClub I χ γ A ∧ ∀ β, M.mem β γ → Oc_acc_d A β →
        ∃ B, Oc_club_d β B ∧ (∀ x, M.mem x B ↔ M.mem x A ∧ M.mem x β) ∧
          ∃ i, IndexHit I D β B i) :
    ListLaw I χ μ ν := by
  obtain_dep ⟨_,F,ff,read⟩ := candidates_table C D χ μ
  refine ⟨F,?_,?_⟩
  · intro β bm _
    obtain_dep ⟨P,_,bp⟩ := ff.2.2 β bm
    exact ⟨P,bp,candidates_row C df funct (read β P bp)⟩
  intro γ gm cf
  obtain_dep ⟨A,short,traces⟩ := ready γ gm cf
  refine ⟨A,short.1,short.2,fun β bg acc P bp => ?_⟩
  obtain_dep ⟨B,club,cut,hit⟩ := traces β bg acc
  exact ⟨B,(read β P bp B).mpr
    ⟨short.trace C ((ord.mem gm).mem bg) club cut,hit⟩,cut⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
