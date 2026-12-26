import InfinitaryCombinatorics.InnerModel.Guessing.Assembly
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity

/-! # Hitting a function that need not be injective

If its range is uncountable, the meeting family hits the range.
Otherwise one fibre must be infinite. Adding all singleton tests costs
only χ, and the genuinely countable witnesses remain internal sets.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate Single / single_m (i S) in M :=
  ⟪∀ x, x ∈ S ↔ Formula.satisfies_extensionalEq_iff_eq(x,i)⟫

def FunctionTests (I : kpair_convention_l.Interpretation M) (w ν χ P : M.Domain) : Prop :=
  M.CardinalLessOrEqual I P χ ∧ (∀ t, M.mem t P → M.CardinalLessOrEqual I t w) ∧
    ∀ X f, M.CardinalLessOrEqual I ν X → M.IsSetFunctionFromTo I f X χ →
      ∃ t, M.mem t P ∧ ∃ B, M.MemberSubset B X ∧ M.Equinumerous I B w ∧
        ∀ x, M.mem x B → ∃ i, M.mem i t ∧ M.PairMember I x i f

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w ν χ X f R : M.Domain}

theoremₛ omega_le (hw : M.IsOmega w) :
    M.IsInfiniteCardinal I w w :=
  ⟨ZF.omega_cardinal_l I Z hw,subset_le C (fun _ h => h)⟩

theoremₛ omega_one_gt (hw : M.IsOmega w) (one : M.IsHartogsNumber I ν w) : M.mem w ν :=
  (one.2 w (hw.isOrdinal k)).mpr (subset_le C (fun _ h => h))

theoremₛ at_most_countable (one : M.IsHartogsNumber I ν w)
    (small : ¬ M.CardinalLessOrEqual I ν X) : M.CardinalLessOrEqual I X w := by
  obtain_dep ⟨κ,ck,e⟩ := ZFC.cardinal_rep_l I C X
  have kn : M.mem κ ν := by
    rcases KP.ordinal_trichotomy_l k ck.1 one.1 with eq | h | h
    · exact (small (eq ▸ equi_le C e)).elim
    · exact h
    exact (small (transLE C (subset_le C (ck.1.transitive ν h)) (equi_le C e))).elim
  exact transLE C (equi_le C (e.symm Z I)) ((one.2 κ ck.1).mp kn)

theoremₛ cardinal_compare {κ : M.Domain} (ko : M.IsOrdinal κ)
    (small : ¬ M.CardinalLessOrEqual I κ X) : M.CardinalLessOrEqual I X κ := by
  obtain_dep ⟨ρ,cr,e⟩ := ZFC.cardinal_rep_l I C X
  refine transLE C (equi_le C (e.symm Z I)) (subset_le C ?_)
  rcases KP.ordinal_trichotomy_l k cr.1 ko with eq | h | h
  · exact eq ▸ fun _ m => m
  · exact ko.transitive ρ h
  exact (small (transLE C (subset_le C (cr.1.transitive κ h)) (equi_le C e))).elim

theoremₛ infinite_fibre (hw : M.IsOmega w) (fn : M.IsSetFunctionFromTo I f X χ)
    (ran : M.IsRangeOf I R f) (small : M.CardinalLessOrEqual I R w)
    (large : ¬ M.CardinalLessOrEqual I X w) :
    ∃ i, M.mem i χ ∧ ∃ B, M.MemberSubset B X ∧ M.Equinumerous I B w ∧
      ∀ x, M.mem x B → M.PairMember I x i f := by
  let φ : BinarySchema 1 := ⟨closedₛ rd_fiber_m (.bound 2) (.bound 1) .newest⟩
  let env : Env M 1 := ⟨fun _ => f,fun _ => f⟩
  have read i D : φ.denote env i D ↔ Rd_fiber_d f i D := readₛ rd_fiber_sat_l Z.1 ..
  obtain_dep ⟨P,count,src,all⟩ := choose_range C φ env read (hw.isOrdinal k) small (by
    intro i _
    obtainₛ D, cut := ⟪x ∈ X | Formula.satisfies_orderedPairMem_iff(x,i,f)⟫ via Z using I
    exact ⟨D,fun x => (cut x).trans ⟨And.right,fun m => ⟨fn.input_mem_of_pairMember m,m⟩⟩⟩)
  obtainₛ U, un := ⟪⋃P⟫ via Z
  have xu : M.MemberSubset X U := by
    intro x h
    obtain_dep ⟨i,_,xi⟩ := fn.2.2 x h
    obtain_dep ⟨D,m,e⟩ := all i ((ran i).mpr ⟨x,xi⟩)
    exact (un x).mpr ⟨D,m,(e x).mpr xi⟩
  apply Classical.byContradiction
  intro no
  refine large (transLE C (subset_le C xu) (ZFC.infinite_union_l I C hw (omega_le C hw)
    count un ?_))
  intro D m
  obtain_dep ⟨i,ir,e⟩ := src D m
  obtain_dep ⟨x,xi⟩ := (ran i).mp ir
  apply cardinal_compare C (hw.isOrdinal k)
  intro big
  obtain_dep ⟨B,bd,eq⟩ := exact_piece C big
  have active y (h : M.mem y B) : M.PairMember I y i f := (e y).mp (bd y h)
  exact no ⟨i,fn.output_mem_of_pairMember xi,B,
    fun y h => fn.input_mem_of_pairMember (active y h),eq,active⟩

theoremₛ function_tests (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w χ)
    (one : M.IsHartogsNumber I ν w) (meet : HasMeeting I w ν χ) :
    ∃ P, FunctionTests I w ν χ P := by
  obtain_dep ⟨H,size,small,hit⟩ := meet
  let φ : BinarySchema 0 := ⟨closedₛ single_m (.bound 1) .newest⟩
  let env : Env M 0 := ⟨Fin.elim0,fun _ => χ⟩
  have read i t : φ.denote env i t ↔ Single i t := readₛ single_sat_l Z.1 ..
  have refl : M.CardinalLessOrEqual I χ χ := subset_le C (fun _ h => h)
  obtain_dep ⟨S,count,src,all⟩ := choose_range C φ env read inf.1.1 refl (by
    intro i _
    obtainₛ t, single := ⟪{i}⟫ via Z
    exact ⟨t,single⟩)
  obtainₛ P, un := ⟪H ∪ S⟫ via Z
  refine ⟨P,ZF.infinite_union_two_l I Z hw inf size count un,?_,?_⟩
  · intro t m
    rcases (un t).mp m with h | h
    · exact equi_le C (small t h).2
    obtain_dep ⟨_,_,single⟩ := src t h
    obtain_dep ⟨e,_,ew⟩ := hw.1.1
    exact singletonBound C single ew
  intro X f large fn
  obtainₛ R, ran := ⟪ranₛ(f)⟫ via Z, fn
  by_cases h : M.CardinalLessOrEqual I ν R
  · obtain_dep ⟨Y,yr,eq⟩ := exact_piece C h
    have yc : M.MemberSubset Y χ := fun i m =>
      ((ran i).mp (yr i m)).elim fun _ e => fn.output_mem_of_pairMember e
    obtain_dep ⟨t,th,met⟩ := hit Y yc eq
    have hs := hit_mono C (equi_le C (small t th).2) yr met
    obtain_dep ⟨A,ax,big,active⟩ := range_hit C fn ran hs
    obtain_dep ⟨B,ba,eq'⟩ := exact_piece C big
    exact ⟨t,(un t).mpr (.inl th),B,fun x m => ax x (ba x m),eq',
      fun x m => active x (ba x m)⟩
  have many : ¬ M.CardinalLessOrEqual I X w := fun xw =>
    one.not_cardinalLessOrEqual k (transLE C large xw)
  obtain_dep ⟨i,ic,B,bx,eq,active⟩ := infinite_fibre C hw fn ran (at_most_countable C one h) many
  obtain_dep ⟨t,ts,single⟩ := all i ic
  exact ⟨t,(un t).mpr (.inr ts),B,bx,eq,fun x m => ⟨i,(single i).mpr rfl,active x m⟩⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
