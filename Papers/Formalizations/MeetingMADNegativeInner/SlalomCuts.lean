import Formalizations.MeetingMADNegativeInner.SlalomSlices
import YesMetaZFC.SetTheory.Filter.FiniteBase
import YesMetaZFC.SetTheory.Card.FiniteImage

/-! For each physical cutoff take one actual finite intersection of all
the earlier slice reservoirs. Pair-selective diagonalization of this
internal sequence is the common carrier of the local slalom. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (M : Structure.{u}) in
set_predicate ThroughCut_d / throughCut_m (L A j) in M :=
  ⟪(∀ a ∈ A, a ∈ L ∨ Formula.satisfies_extensionalEq_iff_eq(a,L)) ∧
    (j ∈ L ∨ Formula.satisfies_extensionalEq_iff_eq(j,L))⟫

variable (M : Structure.{u}) in
set_predicate CutGood_d / cutGood_m (F L I) in M :=
  ⟪∀ A j H v, ThroughCut_d(L,A,j) → SelectedSlice_d(F,A,j,H,v) → I ⊆ H⟫

variable (M : Structure.{u}) in
set_predicate CutSelect_d / cutSelect_m (F d H) in M :=
  ⟪∃ A j v, kpair_sat_l(d,A,j) ∧ SelectedSlice_d(F,A,j,H,v)⟫

variable {w U D E F : M.Domain}

/-- An internal finite meet exists for every actual cutoff. -/
theoremₛ selective_cut (hw : M.IsOmega w)
    (uf : FilterZF.Maximal_d (ℳ := M) w U)
    (ff : M.IsSetFunctionFromTo pairs F D E)
    (total : ∀ A j, M.MemberSubset A w → M.mem j w →
      ∃ H v, M.mem H U ∧ M.mem v w ∧ SelectedSlice_d M F A j H v)
    {L} (hL : M.mem L w) :
    ∃ I, M.mem I U ∧ CutGood_d M F L I := by
  obtain_dep ⟨s,sl,hs⟩ := hw.1.2 L hL
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf s
  obtain_dep ⟨Q,prod⟩ := ZF.exists_cartesianProduct zf pairs P s
  have sf : Finite_d pairs w s := ⟨s,hs,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩
  have pf := ZF.finite_power_l zf pairs hw sf pow
  have qf := ZF.finite_product_l pairs zf hw pf sf prod
  let ρ := (Definable.nilEnv F).push F
  let φ : BinarySchema 1 := {code := closedₛ cutSelect_m (.bound 2) (.bound 1) .newest}
  have read d H : φ.denote ρ d H ↔ CutSelect_d M F d H :=
    readₛ cutSelect_sat_l M Z.1 ((ρ.push d).push H) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨J,jf,choose⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := Q) (Y := U) (by
    intro d hd
    obtain_dep ⟨A,hA,j,hj,pair⟩ := (prod d).mp hd
    have sw := (hw.isOrdinal kp).transitive s hs
    obtain_dep ⟨H,v,hH,_,good⟩ := total A j (fun y hy => sw y ((pow A).mp hA y hy)) (sw j hj)
    exact ⟨H,hH,(read d H).mpr ⟨A,j,v,pair,good⟩⟩)
  obtain_dep ⟨Lfam,ran⟩ := ZF.exists_range_of_setFunction zf pairs jf.1 jf.2.1
  have jr : M.IsSetFunctionFromTo pairs J Q Lfam := by
    refine ⟨jf.1,jf.2.1,?_⟩
    intro d hd
    obtain_dep ⟨H,_,dh⟩ := jf.2.2 d hd
    exact ⟨H,(ran H).mpr ⟨d,dh⟩,dh⟩
  have onto : M.IsSetSurjectiveOnto pairs J Q Lfam := by
    intro H hH
    obtain_dep ⟨d,dh⟩ := (ran H).mp hH
    exact ⟨d,jf.input_mem_of_pairMember dh,dh⟩
  have famf := ZF.finite_image_l pairs zf hw qf jr onto
  have sub : M.MemberSubset Lfam U := fun H hH =>
    ((ran H).mp hH).elim fun d dh => jf.output_mem_of_pairMember dh
  obtain_dep ⟨I,meet⟩ := FilterZF.fi_meet_l zf w Lfam
  have hI := FilterZF.fi_filter_finite_meet_l pairs zf hw uf.1 famf sub meet
  refine ⟨I,hI,?_⟩
  intro A j H v through hit y hy
  have as' : M.MemberSubset A s := by
    intro a ha
    rcases through.1 a ha with al | e
    · exact (sl a).mpr (Or.inl al)
    · exact e.symm ▸ sl.predecessor_mem
  have js : M.mem j s := by
    rcases through.2 with jl | e
    · exact (sl j).mpr (Or.inl jl)
    · exact e.symm ▸ sl.predecessor_mem
  obtain_dep ⟨d,daj⟩ := (pairs).total A j
  obtain_dep ⟨H',_,dH⟩ := jf.2.2 d ((prod d).mpr ⟨A,(pow A).mpr as',j,js,daj⟩)
  obtain_dep ⟨A',j',v',daj',hit'⟩ := (read d H').mp (choose d H' dH)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M daj daj'
  have same := (selected_slice_unique Z ff hit hit').1
  exact same.symm ▸ ((meet y).mp hy).2 H' ((ran H').mpr ⟨d,dH⟩)

/-- The finite-cut family is itself an actual internal sequence in U. -/
theoremₛ selective_cut_table (hw : M.IsOmega w)
    (uf : FilterZF.Maximal_d (ℳ := M) w U)
    (ff : M.IsSetFunctionFromTo pairs F D E)
    (total : ∀ A j, M.MemberSubset A w → M.mem j w →
      ∃ H v, M.mem H U ∧ M.mem v w ∧ SelectedSlice_d M F A j H v) :
    ∃ J, M.IsSetFunctionFromTo pairs J w U ∧
      ∀ L I, Entry_d M L I J → CutGood_d M F L I := by
  let ρ := (Definable.nilEnv F).push F
  let φ : BinarySchema 1 := {code := closedₛ cutGood_m (.bound 2) (.bound 1) .newest}
  have read L I : φ.denote ρ L I ↔ CutGood_d M F L I :=
    readₛ cutGood_sat_l M Z.1 ((ρ.push L).push I) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨J,jf,choose⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := U) (by
    intro L hL
    obtain_dep ⟨I,hI,cut⟩ := selective_cut Z hw uf ff total hL
    exact ⟨I,hI,(read L I).mpr cut⟩)
  exact ⟨J,jf,fun L I li => (read L I).mp (choose L I li)⟩

#print axioms selective_cut
#print axioms selective_cut_table
end Formalizations.MeetingMADNegativeInner
