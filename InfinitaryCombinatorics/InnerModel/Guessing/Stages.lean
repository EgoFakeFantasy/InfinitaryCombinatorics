import InfinitaryCombinatorics.InnerModel.Guessing.Sections

/-! # A uniformly small family at each stage

At a limit stage use one list from the given graph. The section tables
are indexed by a list member, an ordinal through χ and a common test.
We keep only countable ones. The interval tables are included at every
stage independently of the lists.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Supplement / supplement_m (w ν χ G L H β P T) in M using I :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(T,w) ∧
    ∃ B ∈ P, ∃ τ, Endpoint(τ,χ) ∧ ∃ t ∈ H, Section(ν,G,L,β,T,B,τ,t)⟫

set_predicate Label / label_m (ν G L β P J H T p) in M using I :=
  ⟪∃ B ∈ P, ∃ τ ∈ J, ∃ t ∈ H, Rd_triple_d(p,B,τ,t) ∧ Section(ν,G,L,β,T,B,τ,t)⟫

set_predicate Stage / stage_m (w ν χ G L H A β D) in M using I :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(D,χ) ∧ Covers(w,ν,β,D) ∧
    (Formula.satisfies_isLimitOrdinal_iff(β) →
      ∃ P, Formula.satisfies_orderedPairMem_iff(β,P,A) ∧
        ∀ T, Supplement(w,ν,χ,G,L,H,β,P,T) → T ∈ D)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ μ ν G L H A β P : M.Domain}

theoremₛ make_supplement (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w χ)
    (size : M.CardinalLessOrEqual I H χ) (list : M.CardinalLessOrEqual I P χ)
    (ν G L β : M.Domain) :
    ∃ S, M.CardinalLessOrEqual I S χ ∧ Raw I w β S ∧
      ∀ T, Supplement I w ν χ G L H β P T → M.mem T S := by
  obtainₛ Q, pow := ⟪𝒫(β)⟫ via Z
  obtainₛ S, cut := ⟪T ∈ Q | Supplement(w,ν,χ,G,L,H,β,P,T)⟫ via Z using I
  refine ⟨S,?_,?_,?_⟩
  · obtain_dep ⟨J,seg⟩ := closed_segment C χ
    have jc := ZF.infinite_insert_l I Z hw inf (subset_le C (fun _ h => h)) seg
    let φ : BinarySchema 7 := ⟨closedₛ label_m
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2)
      (.bound 1) .newest⟩
    let env := (⟨fun _ => ν,fun _ => ν⟩ : Env M 1).push G |>.push L |>.push β
      |>.push P |>.push J |>.push H
    have read T p : φ.denote env T p ↔ Label I ν G L β P J H T p :=
      readₛ label_sat_l I Z.1 ..
    refine triple_bound C hw inf list jc size φ env
      (P := fun T B τ t => Section I ν G L β T B τ t) read ?_ ?_
    · intro T m
      obtain_dep ⟨_,_,B,bp,τ,tc,t,th,section'⟩ := (cut T).mp m
      exact ⟨B,bp,τ,(seg τ).mpr tc,t,th,section'⟩
    intro T U B τ t left right
    exact Z.1.eq_of_same_members T U (fun x => (left x).trans (right x).symm)
  · intro T m
    obtain ⟨tq,h⟩ := (cut T).mp m
    exact ⟨(pow T).mp tq,h.1⟩
  intro T h
  refine (cut T).mpr ⟨(pow T).mpr ?_,h⟩
  obtain_dep ⟨_,_,_,_,_,_,_,section'⟩ := h
  exact fun z m => ((section' z).mp m).1

theoremₛ stages_of_widths (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w χ)
    (next : M.IsHartogsNumber I μ χ) (meet : HasMeeting I w ν χ)
    (size : M.CardinalLessOrEqual I H χ)
    (lists : ∀ β, M.mem β μ → M.IsLimitOrdinal β →
      ∃ P, M.PairMember I β P A ∧ M.CardinalLessOrEqual I P χ) (G L : M.Domain) :
    ∃ R F, M.IsSetFunctionFromTo I F μ R ∧
      ∀ β D, M.PairMember I β D F → Stage I w ν χ G L H A β D := by
  let φ : BinarySchema 7 := ⟨closedₛ stage_m
    (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2)
    (.bound 1) .newest⟩
  let env := (⟨fun _ => w,fun _ => w⟩ : Env M 1).push ν |>.push χ |>.push G
    |>.push L |>.push H |>.push A
  have read β D : φ.denote env β D ↔ Stage I w ν χ G L H A β D :=
    readₛ stage_sat_l I Z.1 ..
  apply choose_graph C φ env read
  intro β bm
  obtain_dep ⟨Q,small,cov⟩ := pull_hits C inf.1.1 ((next.2 β (next.1.mem bm)).mp bm) meet
  by_cases lim : M.IsLimitOrdinal β
  · obtain_dep ⟨P,bp,row⟩ := lists β bm lim
    obtain_dep ⟨S,sc,raw,all⟩ := make_supplement C hw inf size row ν G L β
    obtainₛ D, un := ⟪Q ∪ S⟫ via Z
    refine ⟨D,ZF.infinite_union_two_l I Z hw inf small sc un,⟨?_,?_⟩,
      fun _ => ⟨P,bp,fun T h => (un T).mpr (Or.inr (all T h))⟩⟩
    · intro T h
      rcases (un T).mp h with tq | ts
      · exact cov.1 T tq
      exact raw T ts
    intro X xb large
    obtain_dep ⟨T,tq,hit⟩ := cov.2 X xb large
    exact ⟨T,(un T).mpr (.inl tq),hit⟩
  exact ⟨Q,small,cov,fun h => (lim h).elim⟩

theoremₛ stages (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w χ)
    (next : M.IsHartogsNumber I μ χ) (meet : HasMeeting I w ν χ)
    (size : M.CardinalLessOrEqual I H χ)
    (lists : ∀ β, M.mem β μ → M.IsLimitOrdinal β →
      ∃ P, M.PairMember I β P A ∧ ListRow I χ β P) (G L : M.Domain) :
    ∃ R F, M.IsSetFunctionFromTo I F μ R ∧
      ∀ β D, M.PairMember I β D F → Stage I w ν χ G L H A β D := by
  refine stages_of_widths C hw inf next meet size ?_ G L
  intro β bm bl
  obtain_dep ⟨P,edge,small,_⟩ := lists β bm bl
  exact ⟨P,edge,small⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
