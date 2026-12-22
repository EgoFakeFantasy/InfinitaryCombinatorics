import Formalizations.UniversalNull.Main
import InfinitaryCombinatorics.Forcing.Boolean.NullLocal

/-! Bounded tags, open tests and the two Baire-space obstructions.
All witnesses are sets of the same object model. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.Forcing.Boolean
open InfinitaryCombinatorics.CountableSupport.Values
variable {M : Structure.{1}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "card" => M.CardinalLessOrEqual pairs
variable {w P a k c r U : M.Domain}

section
variable (J : kpair_convention_l.Interpretation M)

/-- A single ordinal tag for each point. For a fixed cut the null hull
is uniform over all the points below it, with no bound on their number. -/
set_predicate Cut_d / cut_m (w P a c) in M using J :=
  ⟪∃ r, Formula.satisfies_isFunctionFromTo_iff(r,P,c) ∧
    ∀ F, Formula.satisfies_cardinalLessOrEqual_iff(F,a) →
    (∀ X ∈ F, CantorMass.null_sat_l(w,P,X)) → ∀ t ∈ c,
    ∃ N, CantorMass.null_sat_l(w,P,N) ∧
      ∀ X ∈ F, ∀ x ∈ X, ∀ i, entry_sat_l(x,i,r) → t ∉ i → x ∈ N⟫

set_predicate Guard_d / guard_m (w P k) in M using J :=
  ⟪∃ A, A ⊆ P ∧ Formula.satisfies_cardinalLessOrEqual_iff(A,k) ∧
    ∃ j ∈ w, ∀ O, CantorMass.open_sat_l(w,P,O) → CantorMass.light_sat_l(w,P,j,O) →
      ∃ x ∈ A, x ∉ O⟫

/-- Select the same small sample and transport before seeing the open test. -/
set_predicate Sample_d / sample_m (w P k) in M using J :=
  ⟪∀ X, X ⊆ P → ¬ Formula.satisfies_cardinalLessOrEqual_iff(X,k) →
    ∃ Y D f, Y ⊆ X ∧ Formula.satisfies_cardinalLessOrEqual_iff(Y,k) ∧
      chart_sat_l(w,P,D,f) ∧ ∃ j ∈ w, ∀ O, CantorMass.open_sat_l(w,P,O) →
        CantorMass.light_sat_l(w,P,j,O) → ∃ y ∈ D, y ∉ O ∧ ∃ x ∈ Y, entry_sat_l(y,x,f)⟫

set_predicate Escape_d / escape_m (w a) in M using J :=
  ⟪∃ h, growing_sat_l(w,h) ∧ ∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,a) ∧
    (∀ y ∈ A, Formula.satisfies_isFunctionFromTo_iff(y,w,w)) ∧
    ∀ x, slalom_sat_l(w,h,x) → ∃ y ∈ A, ¬ caught_sat_l(w,y,x)⟫
end

theoremₛ tag_bound (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w k)
    (sc : M.IsCardinalSuccessor pairs c k) (fn : M.IsSetFunctionFromTo pairs r P c)
    (sub : M.MemberSubset U P) (size : card U k) :
    ∃ t, M.mem t c ∧ ∀ x, M.mem x U → ∀ i, Entry_d M x i r → ¬ M.mem t i := by
  obtainₛ g,fg,read := ⟪x ∈ U ↦ i ∈ c | entry_sat_l(x,i,r)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨i,_,e⟩ := fn.2.2 x (sub x hx)
    exact ⟨i,e⟩
  case unique => exact fun x _ i j => fn.1.2 x i j
  case bound => exact fun _ _ _ e => fn.output_mem_of_pairMember e
  obtainₛ B,ran := ⟪ranₛ(g)⟫
  obtainₛ V,un := ⟪⋃B⟫
  have small : card V k := by
    apply ZFC.infinite_union_l pairs Z hw inf (CantorMass.trans Z (family_size Z fg ran) size) un
    intro i hi
    obtain_dep ⟨x,e⟩ := (ran i).mp hi
    exact ZF.cardinal_succ_bound_l pairs zf sc (fg.output_mem_of_pairMember e)
  apply Classical.byContradiction
  intro no
  apply ZF.cardinal_not_le_member_l pairs zf sc.1 sc.2.1
  refine CantorMass.trans Z (CantorMass.inc Z ?_) small
  intro t ht
  apply Classical.byContradiction
  intro miss
  exact no ⟨t,ht,fun x hx i e h => miss ((un t).mpr
    ⟨i,(ran i).mpr ⟨x,(read x i).mpr ⟨hx,e⟩⟩,h⟩)⟩

theoremₛ trace_of_cuts (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w k)
    (sc : M.IsCardinalSuccessor pairs c k) (cuts : Cut_d pairs w P a c) :
    Trace_d pairs w P a k := by
  obtain_dep ⟨r,fn,hull⟩ := cuts
  intro F size small U cov bound
  have sub : M.MemberSubset U P := by
    intro x hx
    obtain_dep ⟨X,hX,e⟩ := cov x hx
    exact (small X hX).1 x e
  obtain_dep ⟨t,ht,above⟩ := tag_bound Z hw inf sc fn sub bound
  obtain_dep ⟨N,hn,inc⟩ := hull F size small t ht
  apply CantorMass.null_sub Z hn
  intro x hx
  obtain_dep ⟨X,hX,e⟩ := cov x hx
  obtain_dep ⟨i,_,xi⟩ := fn.2.2 x (sub x hx)
  exact inc X hX x e i xi (above x hx i xi)

theoremₛ detect_of_samples (h : Sample_d pairs w P k) : Detect_d pairs w P k := by
  intro X sub big
  obtain_dep ⟨Y,D,f,s,b,ch,j,hj,hit⟩ := h X sub big
  obtain_dep ⟨T,pre⟩ := pre_exists Z D f Y
  refine ⟨Y,D,f,T,s,b,ch,pre,?_⟩
  intro null
  obtain_dep ⟨O,op,light,cov⟩ := null.2 j hj
  obtain_dep ⟨y,hy,out,witness⟩ := hit O op light
  exact out (cov y ((pre y).mpr ⟨hy,witness⟩))

theoremₛ ordinary_guard (h : Guard_d pairs w P k) :
    ∃ X, card X k ∧ CantorMass.Positive_d pairs w P X := by
  obtain_dep ⟨A,sub,b,j,hj,hit⟩ := h
  refine ⟨A,b,(CantorMass.positive_iff Z).mpr ⟨sub,?_⟩⟩
  intro null
  obtain_dep ⟨O,op,light,cov⟩ := null.2 j hj
  obtain_dep ⟨x,hx,out⟩ := hit O op light
  exact out (cov x hx)

theoremₛ ordinary_break (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (ord : M.IsOrdinal a) (esc : Escape_d pairs w a) :
    ∃ F, card F a ∧ CantorMass.Unbounded_d pairs w P F := by
  obtain_dep ⟨h,grow,A,b,sub,miss⟩ := esc
  exact (Iteration.null_reductions Z hw power grow).2.dual.upper Z ord ⟨A,b,sub,miss⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull
