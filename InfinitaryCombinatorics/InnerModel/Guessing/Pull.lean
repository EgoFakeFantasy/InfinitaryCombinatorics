import InfinitaryCombinatorics.InnerModel.Guessing.Coding

/-! # Pulling a meeting family back along an internal injection

The transferred tables may be finite. A hit is witnessed by the
preimage of infinitely many distinct values in the restricted range.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Raw / raw_m (w x D) in M using I :=
  ⟪∀ T ∈ D, T ⊆ x ∧ Formula.satisfies_cardinalLessOrEqual_iff(T,w)⟫

set_predicate Covers / covers_m (w θ x D) in M using I :=
  ⟪Raw(w,x,D) ∧ ∀ A, A ⊆ x → Formula.satisfies_cardinalLessOrEqual_iff(θ,A) →
    ∃ T ∈ D, Hit(w,T,A)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w θ ρ x X Y R T f : M.Domain}

theoremₛ to_range (fn : M.IsSetFunctionFromTo I f X Y) (ran : M.IsRangeOf I R f) :
    M.IsSetFunctionFromTo I f X R := by
  refine ⟨fn.1,fn.2.1,?_⟩
  intro a h
  obtain_dep ⟨i,_,ai⟩ := fn.2.2 a h
  exact ⟨i,(ran i).mpr ⟨a,ai⟩,ai⟩

theoremₛ range_equivalent (inj : M.IsSetInjectionFromTo I f X Y)
    (ran : M.IsRangeOf I R f) : M.Equinumerous I X R := by
  refine ⟨f,⟨to_range C inj.1 ran,inj.2⟩,?_⟩
  intro i h
  obtain_dep ⟨a,ai⟩ := (ran i).mp h
  exact ⟨a,inj.1.input_mem_of_pairMember ai,ai⟩

theoremₛ range_le (fn : M.IsSetFunctionFromTo I f X Y) (ran : M.IsRangeOf I R f) :
    M.CardinalLessOrEqual I R X := by
  obtain_dep ⟨κ,ck,e⟩ := ZFC.cardinal_rep_l I C X
  have le := ZF.range_size_l I Z ck.1 (equi_le C (e.symm Z I)) fn ran
  exact transLE C le (equi_le C e)

theoremₛ exact_piece (le : M.CardinalLessOrEqual I θ X) :
    ∃ B, M.MemberSubset B X ∧ M.Equinumerous I B θ := by
  obtain_dep ⟨g,inj⟩ := le
  obtainₛ B, ran := ⟪ranₛ(g)⟫ via Z, inj.1
  refine ⟨B,?_,(range_equivalent C inj ran).symm Z I⟩
  intro i h
  obtain_dep ⟨a,ai⟩ := (ran i).mp h
  exact inj.1.output_mem_of_pairMember ai

theoremₛ range_hit (fn : M.IsSetFunctionFromTo I f X Y) (ran : M.IsRangeOf I R f)
    (hit : Hit I w T R) :
    ∃ B, M.MemberSubset B X ∧ M.CardinalLessOrEqual I w B ∧
      ∀ a, M.mem a B → ∃ i, M.mem i T ∧ M.PairMember I a i f := by
  obtain_dep ⟨U,cap,eq⟩ := hit
  obtainₛ B, cut := ⟪a ∈ X | ∃ i ∈ T, Formula.satisfies_orderedPairMem_iff(a,i,f)⟫ via Z using I
  have bx : M.MemberSubset B X := fun a h => ((cut a).mp h).1
  obtainₛ q, part := ⟪f ↾ B⟫ using I via Z
  have qn := part.isSetFunctionFromTo fn bx
  obtainₛ S, image := ⟪ranₛ(q)⟫ via Z, qn
  have us : M.MemberSubset U S := by
    intro i h
    obtain ⟨it,ir⟩ := (cap i).mp h
    obtain_dep ⟨a,ai⟩ := (ran i).mp ir
    have ab := (cut a).mpr ⟨fn.input_mem_of_pairMember ai,i,it,ai⟩
    exact (image i).mpr ⟨a,(part.2 a i).mpr ⟨ab,ai⟩⟩
  exact ⟨B,bx,transLE C (equi_le C (eq.symm Z I))
    (transLE C (subset_le C us) (range_le C qn image)),fun a h => ((cut a).mp h).2⟩

theoremₛ pull_hits (ro : M.IsOrdinal ρ) (le : M.CardinalLessOrEqual I x ρ)
    (h : HasMeeting I w θ ρ) :
    ∃ D, M.CardinalLessOrEqual I D ρ ∧ Covers I w θ x D := by
  obtain_dep ⟨g,inj⟩ := le
  obtain_dep ⟨P,size,small,meet⟩ := h
  let φ : BinarySchema 3 :=
    ⟨closedₛ slice_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let env : Env M 3 := ⟨Fin.cases x (Fin.cases g (fun _ => w)), fun _ => x⟩
  have read a T : φ.denote env a T ↔ Slice I x g w a T := readₛ slice_sat_l I Z.1 ..
  obtain_dep ⟨D,count,sound,all⟩ := choose_range C φ env read ro size (by
    intro a ap
    obtain_dep ⟨T,tx,ta,sub⟩ := dj_piece_l Z inj a
    exact ⟨T,tx,transLE C ta (equi_le C (small a ap).2),sub⟩)
  refine ⟨D,count,?_,?_⟩
  · intro T m
    obtain_dep ⟨_,_,t⟩ := sound T m
    exact ⟨t.1,t.2.1⟩
  intro A ax large
  obtain_dep ⟨B,ba,eq⟩ := exact_piece C large
  have bx : M.MemberSubset B x := fun a h => ax a (ba a h)
  obtainₛ p, part := ⟪g ↾ B⟫ using I via Z
  have pi : M.IsSetInjectionFromTo I p B ρ :=
    ⟨part.isSetFunctionFromTo inj.1 bx,fun a b i ai bi =>
      inj.2 a b i ((part.2 _ _).mp ai).2 ((part.2 _ _).mp bi).2⟩
  obtainₛ R, ran := ⟪ranₛ(p)⟫ via Z, pi.1
  have sub : M.MemberSubset R ρ := fun i m =>
    ((ran i).mp m).elim fun _ e => pi.1.output_mem_of_pairMember e
  have eq' := (range_equivalent C pi ran).symm Z I |>.trans Z I eq
  obtain_dep ⟨a,ap,hit⟩ := meet R sub eq'
  obtain_dep ⟨T,td,pick⟩ := all a ap
  obtain_dep ⟨U,ub,big,active⟩ := range_hit C pi.1 ran hit
  refine ⟨T,td,hit_of_piece C pick.2.1 (fun y m => ba y (ub y m)) ?_ big⟩
  intro y m
  obtain_dep ⟨i,ia,yi⟩ := active y m
  exact pick.2.2 y i ((part.2 _ _).mp yi).2 ia

end InfinitaryCombinatorics.DoddJensen.Guessing
