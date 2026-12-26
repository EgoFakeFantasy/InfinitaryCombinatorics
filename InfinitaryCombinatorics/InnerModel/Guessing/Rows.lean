import InfinitaryCombinatorics.InnerModel.Guessing.Cuts
import InfinitaryCombinatorics.InnerModel.Guessing.Coding

/-! # Internal cumulative rows and their cardinal bounds

At row j we collect the raw tables issued through j, then keep all
usable open cuts. A cut is coded by its raw table and two endpoints.
The width estimate is relative to |j| at each step.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Ideal

set_predicate CutCode / cutCode_m (A j J U p) in M :=
  ⟪∃ T ∈ A, ∃ a ∈ j, ∃ b ∈ J, Rd_triple_d(p,T,a,b) ∧ RawCut(T,a,b,U)⟫

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Available / available_m (F j T) in M using I :=
  ⟪∃ x, Endpoint(x,j) ∧ ∃ D, Formula.satisfies_orderedPairMem_iff(x,D,F) ∧ T ∈ D⟫

set_predicate InRow / inRow_m (w F j U) in M using I :=
  ⟪Table(w,j,U) ∧ ∃ T, Available(F,j,T) ∧ LocalCut(j,T,U)⟫

set_predicate Cumulative / cumulative_m (w F j Q) in M using I :=
  ⟪∀ U, U ∈ Q ↔ InRow(w,F,j,U)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w μ E F R P i j Q S : M.Domain}

theoremₛ endpoint_lt (jo : M.IsOrdinal j) {x : M.Domain} (xi : Endpoint x i)
    (ij : M.mem i j) : M.mem x j := by
  rcases xi with h | e
  · exact jo.transitive i ij x h
  exact e.symm ▸ ij

theoremₛ cumulative_exists (w F j : M.Domain) :
    ∃ Q, Cumulative I w F j Q := by
  obtainₛ B, power := ⟪𝒫(j)⟫ via Z
  obtainₛ Q, cut := ⟪U ∈ B | InRow(w,F,j,U)⟫ via Z using I
  exact ⟨Q,fun U => (cut U).trans ⟨And.right,fun h => ⟨(power U).mpr h.1.1,h⟩⟩⟩

theoremₛ cumulative_mono (jo : M.IsOrdinal j) (ij : M.mem i j)
    (left : Cumulative I w F i S) (right : Cumulative I w F j Q) : M.MemberSubset S Q := by
  intro U us
  obtain_dep ⟨t,T,⟨x,xi,D,xd,td⟩,a,ai,b,bi,cut⟩ := (left U).mp us
  exact (right U).mpr ⟨⟨fun y h => jo.transitive i ij y (t.1 y h),t.2⟩,
    T,⟨x,Or.inl (endpoint_lt jo xi ij),D,xd,td⟩,
    a,jo.transitive i ij a ai,b,Or.inl (endpoint_lt jo bi ij),cut⟩

theoremₛ available_bound (hw : M.IsOmega w) (mo : M.IsOrdinal μ) (jm : M.mem j μ)
    (fn : M.IsSetFunctionFromTo I F μ R)
    (width : ∀ x D, M.PairMember I x D F → Endpoint x j → M.CardinalLessOrEqual I D j)
    {ρ J : M.Domain} (inf : M.IsInfiniteCardinal I w ρ) (jr : M.CardinalLessOrEqual I j ρ)
    (seg : ∀ x, M.mem x J ↔ Endpoint x j) (sr : M.CardinalLessOrEqual I J ρ) :
    ∃ A, M.CardinalLessOrEqual I A ρ ∧ ∀ T, M.mem T A ↔ Available I F j T := by
  have sub : M.MemberSubset J μ := fun x h => endpoint_lt mo ((seg x).mp h) jm
  obtainₛ f, part := ⟪F ↾ J⟫ using I via Z
  have ff := part.isSetFunctionFromTo fn sub
  obtainₛ B, ran := ⟪ranₛ(f)⟫ via Z, ff
  obtainₛ A, un := ⟪⋃B⟫ via Z
  have br := ZF.range_size_l I Z inf.1.1 sr ff ran
  refine ⟨A,ZFC.infinite_union_l I C hw inf br un ?_,?_⟩
  · intro D m
    obtain_dep ⟨x,xd⟩ := (ran D).mp m
    obtain ⟨xJ,p⟩ := (part.2 _ _).mp xd
    exact transLE C (width x D p ((seg x).mp xJ)) jr
  intro T
  refine (un T).trans ⟨?_,?_⟩
  · rintro ⟨D,m,td⟩
    obtain_dep ⟨x,xd⟩ := (ran D).mp m
    obtain ⟨xJ,p⟩ := (part.2 _ _).mp xd
    exact ⟨x,(seg x).mp xJ,D,p,td⟩
  rintro ⟨x,xj,D,p,td⟩
  exact ⟨D,(ran D).mpr ⟨x,(part.2 _ _).mpr ⟨(seg x).mpr xj,p⟩⟩,td⟩

theoremₛ cumulative_bound (hw : M.IsOmega w) (mo : M.IsOrdinal μ) (jm : M.mem j μ)
    (fn : M.IsSetFunctionFromTo I F μ R)
    (width : ∀ x D, M.PairMember I x D F → Endpoint x j → M.CardinalLessOrEqual I D j)
    (mul : Multiple I w j) (cum : Cumulative I w F j Q) : Below I Q μ := by
  obtain_dep ⟨ρ,_,inf,eq,_⟩ := mul
  have jr := equi_le C eq
  obtain_dep ⟨J,seg⟩ := closed_segment C j
  have sr := ZF.infinite_insert_l I Z hw inf jr seg
  obtain_dep ⟨A,small,ran⟩ := available_bound C hw mo jm fn width inf jr seg sr
  let φ : BinarySchema 3 :=
    ⟨closedₛ cutCode_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let env : Env M 3 := ⟨Fin.cases A (Fin.cases j (fun _ => J)), fun _ => A⟩
  have read U p : φ.denote env U p ↔ CutCode A j J U p := readₛ cutCode_sat_l Z.1 ..
  refine ⟨j,jm,transLE C (triple_bound C hw inf small jr sr φ env
    (P := fun U T a b => RawCut T a b U) read ?_ ?_) (equi_le C (eq.symm Z I))⟩
  · intro U m
    obtain_dep ⟨_,T,ht,a,aj,b,bj,h⟩ := (cum U).mp m
    exact ⟨T,(ran T).mpr ht,a,aj,b,(seg b).mpr bj,h⟩
  intro U V T a b left right
  exact Z.1.eq_of_same_members U V (fun x => (left x).trans (right x).symm)

theoremₛ cumulative_graph (hw : M.IsOmega w) (mo : M.IsOrdinal μ) (club : Oc_club_d μ E)
    (mul : ∀ j, M.mem j E → Multiple I w j) (fn : M.IsSetFunctionFromTo I F μ R)
    (width : ∀ j, M.mem j E → ∀ x D, M.PairMember I x D F →
      Endpoint x j → M.CardinalLessOrEqual I D j) :
    ∃ P, Rows I w μ E P ∧ ∀ j, M.mem j E →
      ∃ Q, M.PairMember I j Q P ∧ Cumulative I w F j Q := by
  let φ : BinarySchema 2 := ⟨closedₛ cumulative_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let env : Env M 2 := ⟨Fin.cases w (fun _ => F),fun _ => w⟩
  have read j Q : φ.denote env j Q ↔ Cumulative I w F j Q := readₛ cumulative_sat_l I Z.1 ..
  obtain_dep ⟨B,P,pn,select⟩ := choose_graph C φ env read
    (X := E) (fun j _ => cumulative_exists C w F j)
  refine ⟨P,⟨⟨B,pn⟩,?_,?_⟩,?_⟩
  · intro j Q entry
    have je := pn.input_mem_of_pairMember entry
    have cum := select j Q entry
    exact ⟨cumulative_bound C hw mo (club.1.1 j je) fn (width j je) (mul j je) cum,
      fun U h => ((cum U).mp h).1⟩
  · intro i j S Q s q ij
    have je := pn.input_mem_of_pairMember q
    exact cumulative_mono C (mo.mem (club.1.1 j je)) ij (select i S s) (select j Q q)
  intro j je
  obtain_dep ⟨Q,_,q⟩ := pn.2.2 j je
  exact ⟨Q,q,select j Q q⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
