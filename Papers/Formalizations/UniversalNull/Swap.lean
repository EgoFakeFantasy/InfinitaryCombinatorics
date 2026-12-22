import Formalizations.UniversalNull.Main
import CantorFixed

/-! Move an arbitrary internally finite initial segment of the keys
to a disjoint tail by an involution with bounded support. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

open YesMetaZFC.SetTheory.Combinatorics

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Swap_d / swap_m (w f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,w,w) ∧
    (∀ i j, entry_sat_l(i,j,f) → entry_sat_l(j,i,f)) ∧
    ∃ m ∈ w, ∀ i ∈ w, i ∉ m → entry_sat_l(i,i,f)⟫

variable (M : Structure.{u}) in
set_predicate Flip_d / flip_m (n g i j) in M :=
  ⟪entry_sat_l(i,j,g) ∨ entry_sat_l(j,i,g) ∨
    (i ∉ n ∧ (∀ k, ¬ entry_sat_l(k,i,g)) ∧ Formula.satisfies_extensionalEq_iff_eq(i,j))⟫

theoremₛ fresh_swap (hw : M.IsOmega w) (hn : M.mem n w) :
    ∃ f, Swap_d pairs w f ∧ ∀ i, M.mem i n → ∀ j, ent i j f → ¬ M.mem j n := by
  have ow := hw.isOrdinal kp
  have nw := ow.transitive.memberSubset hn
  obtainₛ A,cut := ⟪k ∈ w | k ∉ n⟫
  have aw : M.MemberSubset A w := fun k h => ((cut k).mp h).1
  obtain_dep ⟨e,he⟩ := sp_infinite_omega_l pairs zf hw aw (by
    intro small
    obtain_dep ⟨i,hi,bound⟩ := ZF.finite_nat_bound_l pairs zf hw small aw
    obtain_dep ⟨m,hm,nm,im⟩ := join_nat Z hw hn hi
    have ma := (cut m).mpr ⟨hm,fun mn => KP.mem_irrefl_d kp m (nm m mn)⟩
    exact KP.mem_irrefl_d kp m (im m (bound m ma)))
  obtain_dep ⟨g,hg⟩ := trans Z (inc Z nw) (show M.CardinalLessOrEqual pairs w A from ⟨e,he.1⟩)
  obtainₛ L,ran := ⟪ranₛ(g)⟫
  have la : M.MemberSubset L A := fun j hj =>
    ((ran j).mp hj).elim fun _ p => hg.1.output_mem_of_pairMember p
  have small : Finite_d pairs w L := ⟨n,hn,small_range Z (ow.mem hn) (refl Z n) hg.1.1 hg.1.2.1 ran⟩
  obtain_dep ⟨d,hd,ld⟩ := ZF.finite_nat_bound_l pairs zf hw small (fun j h => aw j (la j h))
  obtain_dep ⟨m,hm,nm,dm⟩ := join_nat Z hw hn hd
  have outside i j (ij : ent i j g) := ((cut j).mp (hg.1.output_mem_of_pairMember ij)).2
  have left i (hi : M.mem i n) j (h : Flip_d M n g i j) : ent i j g := by
    rcases h with ij | ji | h
    · exact ij
    · exact (outside j i ji hi).elim
    exact (h.1 hi).elim
  obtainₛ f,fn,read := ⟪i ∈ w ↦ j ∈ w | flip_sat_l(n,g,i,j)⟫ using pairs
  case total =>
    intro i hi
    by_cases h : M.mem i n
    · obtain_dep ⟨j,_,ij⟩ := hg.1.2.2 i h
      exact ⟨j,.inl ij⟩
    by_cases y : M.mem i L
    · obtain_dep ⟨j,ji⟩ := (ran i).mp y
      exact ⟨j,.inr (.inl ji)⟩
    exact ⟨i,.inr (.inr ⟨h,fun j ji => y ((ran i).mpr ⟨j,ji⟩),rfl⟩)⟩
  case unique =>
    intro i _ j k a b
    rcases a with ij | ji | ⟨out,no,rfl⟩
    · exact hg.1.1.2 i j k ij (left i (hg.1.input_mem_of_pairMember ij) k b)
    · rcases b with ik | ki | h
      · exact (outside j i ji (hg.1.input_mem_of_pairMember ik)).elim
      · exact hg.2 j k i ji ki
      exact (h.2.1 j ji).elim
    rcases b with ik | ki | h
    · exact (out (hg.1.input_mem_of_pairMember ik)).elim
    · exact (no k ki).elim
    exact h.2.2
  case bound =>
    intro i j hi a
    rcases a with ij | ji | h
    · exact aw j (hg.1.output_mem_of_pairMember ij)
    · exact nw j (hg.1.input_mem_of_pairMember ji)
    exact h.2.2 ▸ hi
  refine ⟨f,⟨fn,?_,m,hm,?_⟩,fun i hi j ij =>
    outside i j (left i hi j ((read i j).mp ij).2)⟩
  · intro i j ij
    refine (read j i).mpr ⟨fn.output_mem_of_pairMember ij,?_⟩
    rcases ((read i j).mp ij).2 with a | a | ⟨h,k,rfl⟩
    · exact .inr (.inl a)
    · exact .inl a
    exact .inr (.inr ⟨h,k,rfl⟩)
  intro i hi out
  exact (read i i).mpr ⟨hi,.inr (.inr ⟨fun h => out (nm i h),
    fun j ji => out (dm i (ld i ((ran i).mpr ⟨j,ji⟩))),rfl⟩)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
