import Formalizations.MeetingMADNegativeInner.NativeDyadic
import YesMetaZFC.SetTheory.CumulativeOmega
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! The actual fixed dyadic source is the grid with row n of size 2^n.
All finite ordinals, power sets, row cardinalities and budgets below
are INTERNAL to the model, including in nonstandard models. -/
namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (I : kpair_convention_l.Interpretation M) in
set_predicate DyadicRowArity_d / dyadicRowArity_m (n k) in M using I :=
  ⟪∃ P, Formula.satisfies_isPowerSet_iff(P,n) ∧
    Formula.satisfies_isCardinalOf_iff(k,P)⟫

variable (M : Structure.{u}) in
set_predicate DyadicGridPoint_d / dyadicGridPoint_m (w K p) in M :=
  ⟪∃ n ∈ w, ∃ k a, entry_sat_l(n,k,K) ∧ a ∈ k ∧ kpair_sat_l(p,n,a)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate DyadicGrid_d / dyadicGrid_m (w K W) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(K,w,w) ∧
    (∀ n k, entry_sat_l(n,k,K) → dyadicRowArity_sat_l(n,k)) ∧
    ∀ p, p ∈ W ↔ dyadicGridPoint_sat_l(w,K,p)⟫

variable (M : Structure.{u}) in
set_predicate DyadicSection_d / dyadicSection_m (X k n R) in M :=
  ⟪∀ a, a ∈ R ↔ a ∈ k ∧ ∃ p ∈ X, kpair_sat_l(p,n,a)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate DyadicCountBound_d / dyadicCountBound_m (w K X f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,w,w) ∧
    ∀ n k r, entry_sat_l(n,k,K) → entry_sat_l(n,r,f) →
      ∃ R, dyadicSection_sat_l(X,k,n,R) ∧ Formula.satisfies_cardinalLessOrEqual_iff(R,r)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate DyadicSmall_d / dyadicSmall_m (w K W X) in M using I :=
  ⟪X ⊆ W ∧ ∃ f, dyadicBudget_sat_l(w,f) ∧ dyadicCountBound_sat_l(w,K,X,f)⟫

variable {w K W : M.Domain}

/-- Power sets of internal finite ordinals have a unique finite ordinal
cardinal representative, which is nonzero. -/
theorem dyadic_arity_exists (hw : M.IsOmega w) {n} (hn : M.mem n w) :
    ∃ k, M.mem k w ∧ DyadicRowArity_d pairs n k ∧ ∃ a, M.mem a k := by
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf n
  obtain_dep ⟨k,card⟩ := ZFC.cardinal_rep_l pairs Z P
  have fin := ZF.finite_power_l zf pairs hw
    (show Finite_d pairs w n from ⟨n,hn,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩) pow
  obtain_dep ⟨m,hm,F,hF⟩ := fin
  obtain_dep ⟨G,hG⟩ := card.2
  have bound := ZF.exists_compositionInjection zf pairs hG.1 hF
  have ow := hw.isOrdinal kp
  have kw : M.mem k w := by
    rcases KP.ordinal_trichotomy_l kp card.1.1 ow with e | h | h
    · exact (ZF.omega_not_le_finite_l pairs zf hw m hm (e ▸ bound)).elim
    · exact h
    · have b := ZF.exists_inclusionInjection zf pairs (card.1.1.transitive w h)
      obtain ⟨B,hB⟩ := b
      obtain ⟨J,hJ⟩ := bound
      exact (ZF.omega_not_le_finite_l pairs zf hw m hm
        (ZF.exists_compositionInjection zf pairs hB hJ)).elim
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  have op : M.mem o P := (pow o).mpr (fun a ha => (empty a ha).elim)
  obtain_dep ⟨a,ak,_⟩ := hG.2 o op
  exact ⟨k,kw,⟨P,pow,card⟩,a,ak⟩

theorem dyadic_arity_unique {n k l} (a : DyadicRowArity_d pairs n k)
    (b : DyadicRowArity_d pairs n l) : k = l := by
  obtain ⟨P,hP,c⟩ := a
  obtain ⟨Q,hQ,d⟩ := b
  have eq : P = Q := Z.1.eq_of_same_members P Q (fun x => (hP x).trans (hQ x).symm)
  exact c.eq zf pairs (eq.symm ▸ d)

/-- The entire canonical grid is an actual set, with its arity map
uniformized inside the model. -/
theorem dyadic_grid_exists (hw : M.IsOmega w) : ∃ K W, DyadicGrid_d pairs w K W ∧
    ∀ n k, Entry_d M n k K → ∃ a, M.mem a k := by
  let φ : BinarySchema 0 := {code := closedₛ dyadicRowArity_m (.bound 1) .newest}
  let ρ := Definable.nilEnv w
  have read n k : φ.denote ρ n k ↔ DyadicRowArity_d pairs n k :=
    readₛ dyadicRowArity_sat_l pairs Z.1 ((ρ.push n).push k) (.bound 1) .newest
  obtain_dep ⟨K,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X:=w) (Y:=w) (by
    intro n hn
    obtain ⟨k,hk,h,_⟩ := dyadic_arity_exists Z hw hn
    exact ⟨k,hk,(read n k).mpr h⟩)
  have ar n k (e : Entry_d M n k K) := (read n k).mp (pick n k e)
  obtain_dep ⟨P,prod⟩ := ZF.exists_cartesianProduct zf pairs w w
  obtainₛ W,law := ⟪p ∈ P | dyadicGridPoint_sat_l(w,K,p)⟫
  refine ⟨K,W,⟨fn,ar,fun p => ⟨fun h => ((law p).mp h).2,?_⟩⟩,?_⟩
  · intro h
    obtain ⟨n,hn,k,a,e,ha,hp⟩ := h
    have kw := fn.output_mem_of_pairMember e
    have aw := (hw.isOrdinal kp).transitive k kw a ha
    exact (law p).mpr ⟨(prod p).mpr ⟨n,hn,a,aw,hp⟩,n,hn,k,a,e,ha,hp⟩
  · intro n k e
    obtain ⟨l,_,hl,pos⟩ := dyadic_arity_exists Z hw (fn.input_mem_of_pairMember e)
    exact (dyadic_arity_unique Z (ar n k e) hl).symm ▸ pos

include Z in
theorem dyadic_section_exists (X n k : M.Domain) :
    ∃ R, DyadicSection_d M X k n R := by
  obtainₛ R,law := ⟪a ∈ k | ∃ p ∈ X, kpair_sat_l(p,n,a)⟫
  exact ⟨R,law⟩

theorem dyadic_small_downward (X Y : M.Domain) (h : DyadicSmall_d pairs w K W X)
    (sub : M.MemberSubset Y X) : DyadicSmall_d pairs w K W Y := by
  obtain ⟨xW,f,budget,fn,bound⟩ := h
  refine ⟨fun a ha => xW a (sub a ha),f,budget,fn,?_⟩
  intro n k r nk nr
  obtain ⟨R,hR,F,hF⟩ := bound n k r nk nr
  obtain ⟨S,hS⟩ := dyadic_section_exists Z Y n k
  have inc : M.MemberSubset S R := fun a ha => by
    obtain ⟨ak,p,py,pair⟩ := (hS a).mp ha
    exact (hR a).mpr ⟨ak,p,sub p py,pair⟩
  obtain ⟨G,hG⟩ := ZF.exists_inclusionInjection zf pairs inc
  exact ⟨S,hS,ZF.exists_compositionInjection zf pairs hG hF⟩

end Formalizations.MeetingMADNegativeInner
