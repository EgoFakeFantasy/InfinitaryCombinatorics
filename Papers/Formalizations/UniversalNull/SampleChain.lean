import Formalizations.UniversalNull.Birth
import CantorPacking
import YesMetaZFC.SetTheory.Filter.FiniteBase

/-! Positive lower bounds on finite averages of two-valued states.
An index j names a voter. Distinct indices may give the same state.
The samples are nonempty finite sets of indices. A proper filter is
sufficient for the chain condition, without taking real-valued limits. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A B R S D V z b F G T x y a d t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {w U W X Y I J L H K Q P E C i j k l n f g h u v m p q r s : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

section
variable (M : Structure.{u})
set_predicate Vote_d / vote_m (F x j) in M :=
  ⟪∃ U, entry_sat_l(j,U,F) ∧ x ∈ U⟫
end

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Panel_d / panel_m (A R z J F) in M using K₀ :=
  ⟪∃ Q, Formula.satisfies_isPowerSet_iff(Q,A) ∧ Formula.satisfies_isFunctionFromTo_iff(F,J,Q) ∧
    ∀ j U, entry_sat_l(j,U,F) → state_sat_l(A,R,z,U)⟫

set_predicate Trials_d / trials_m (w J I L) in M using K₀ :=
  ⟪(∀ U ∈ I, U ⊆ J ∧ finite_sat_l(w,U) ∧ ∃ j, j ∈ U) ∧
    FilterZF.filter_sat_d(I,L) ∧ FilterZF.proper_sat_d(L)⟫

set_predicate Enough_d / enough_m (F n x U) in M using K₀ :=
  ⟪∀ Y, (∀ j, j ∈ Y ↔ j ∈ U ∧ vote_sat_l(F,x,j)) → CantorMass.lower_sat_l(n,Y,U)⟫

set_predicate Frequent_d / frequent_m (L F n x) in M using K₀ :=
  ⟪∃ W ∈ L, ∀ U ∈ W, Enough_d(F,n,x,U)⟫

set_predicate Positive_d / positive_m (w A z L F) in M using K₀ :=
  ⟪∀ x ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(x,z) → ∃ n ∈ w, Frequent_d(L,F,n,x)⟫

set_predicate Disjoint_d / disjoint_m (A R z X) in M using K₀ :=
  ⟪X ⊆ A ∧ z ∉ X ∧ ∀ x ∈ X, ∀ y ∈ X, ∀ m, BooleanZF.meet_sat_d(A,R,x,y,m) →
    ¬ Formula.satisfies_extensionalEq_iff_eq(m,z) → Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

set_predicate Chain_d / chain_m () bound in M using K₀ :=
  ⟪∀ w A R z J I L F, Formula.satisfies_isOmega_iff(w) → algebra_sat_l(A,R,z) →
    Panel_d(A,R,z,J,F) → Trials_d(w,J,I,L) → Positive_d(w,A,z,L,F) →
    ∀ X, Disjoint_d(A,R,z,X) → Formula.satisfies_cardinalLessOrEqual_iff(X,w)⟫
end

theoremₛ jointly (hw : M.IsOmega w) (trials : Trials_d pairs w J I L)
    (fin : Finite_d pairs w X) (all : ∀ x, M.mem x X → Frequent_d pairs L F n x) :
    ∃ U, M.mem U I ∧ ∀ x, M.mem x X → Enough_d pairs F n x U := by
  obtainₛ f,fn,read := ⟪x ∈ X ↦ W ∈ L | ∀ U, U ∈ W ↔ U ∈ I ∧ enough_sat_l(F,n,x,U)⟫ using pairs
  case total =>
    intro x _
    obtainₛ W,cut := ⟪U ∈ I | enough_sat_l(F,n,x,U)⟫ using pairs
    exact ⟨W,cut⟩
  case unique => exact fun _ _ Y W y v => Z.1.eq_of_same_members _ _ fun u => (y u).trans (v u).symm
  case bound =>
    intro x W hx cut
    obtain_dep ⟨Y,yl,ok⟩ := all x hx
    exact trials.2.1.2.2.1 Y W yl
      (fun U h => (cut U).mpr ⟨trials.2.1.1 Y yl U h,ok U h⟩)
      (fun U h => ((cut U).mp h).1)
  obtainₛ H,ran := ⟪ranₛ(f)⟫
  have fh : M.IsSetFunctionFromTo pairs f X H := by
    refine ⟨fn.1,fn.2.1,?_⟩
    intro x hx
    obtain_dep ⟨W,_,xw⟩ := fn.2.2 x hx
    exact ⟨W,(ran W).mpr ⟨x,xw⟩,xw⟩
  have small := ZF.finite_image_l pairs zf hw fin fh (by
    intro W h
    obtain_dep ⟨x,xw⟩ := (ran W).mp h
    exact ⟨x,fn.input_mem_of_pairMember xw,xw⟩)
  have sub W (h : M.mem W H) := ((ran W).mp h).elim fun _ e => fn.output_mem_of_pairMember e
  obtain_dep ⟨K,meet⟩ := FilterZF.fi_meet_l zf I H
  have kl := FilterZF.fi_filter_finite_meet_l pairs zf hw trials.2.1 small sub meet
  obtain_dep ⟨U,uk⟩ := trials.2.2 K kl
  refine ⟨U,((meet U).mp uk).1,?_⟩
  intro x hx
  obtain_dep ⟨W,wh,xw⟩ := fh.2.2 x hx
  exact ((((read x W).mp xw).2 U).mp (((meet U).mp uk).2 W wh)).2

/-- Uniform frequency bounds count disjoint events even when votes
are directed sets of conditions rather than Boolean ultrafilters. -/
theoremₛ count_votes (hw : M.IsOmega w) (trials : Trials_d pairs w J I L)
    (freq : ∀ x, M.mem x X → ∃ n, M.mem n w ∧ Frequent_d pairs L F n x)
    (sep : ∀ x, M.mem x X → ∀ y, M.mem y X → ∀ t, M.mem t J →
      Vote_d M F x t → Vote_d M F y t → x = y) : card X w := by
  let η := ((Definable.nilEnv w).push L).push F
  let φ : BinarySchema 2 := {
    code := closedₛ frequent_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read n x : φ.denote η n x ↔ Frequent_d pairs L F n x :=
    readₛ frequent_sat_l pairs Z.1 ((η.push n).push x) (.bound 3) (.bound 2) (.bound 1) .newest
  refine ZFC.countable_cover_l pairs Z hw φ η (CantorMass.refl Z w) ?_ ?_
  · intro n hn D cut
    have nw := ((hw.isOrdinal kp).transitive.memberSubset hn)
    refine CantorMass.trans Z (CantorMass.finite_test Z hw ⟨n,hn,CantorMass.refl Z n⟩ ?_)
      (CantorMass.inc Z nw)
    intro B bd fin
    have bx x hx := ((cut x).mp (bd x hx)).1
    obtain_dep ⟨U,ui,ok⟩ := jointly Z hw trials fin (fun x hx =>
      (read n x).mp ((cut x).mp (bd x hx)).2)
    obtain_dep ⟨uj,fu,j,hj⟩ := trials.1 U ui
    obtainₛ W,un := ⟪B ∪ U⟫
    obtainₛ H,graph,edge := ⟪x,t ∈ W | vote_sat_l(F,x,t)⟫ using pairs
    apply CantorMass.lower_sum Z hw fin fu hj (H := H)
    · intro x y t hx hy ht xt yt
      exact sep x (bx x hx) y (bx y hy) t (uj t ht) (((edge x t).mp xt).2.2) (((edge y t).mp yt).2.2)
    intro x hx Y part
    apply ok x hx Y
    intro t
    exact (part t).trans ⟨fun h => ⟨h.1,((edge x t).mp h.2).2.2⟩,fun h =>
      ⟨h.1,(edge x t).mpr ⟨(un x).mpr (.inl hx),(un t).mpr (.inr h.1),h.2⟩⟩⟩
  intro x hx
  obtain_dep ⟨n,hn,fr⟩ := freq x hx
  exact ⟨n,hn,(read n x).mpr fr⟩

theoremₛ chain_in_model : Chain_d pairs := by
  intro w A R z J I L F hw alg panel trials pos X anti
  obtain_dep ⟨Q,_,ff,states⟩ := panel
  apply count_votes Z hw trials (F := F)
  · exact fun x hx => pos x (anti.1 x hx) (fun e => anti.2.1 (e ▸ hx))
  rintro x hx y hy t _ ⟨V,tv,xv⟩ ⟨K,tk,yk⟩
  have eq := ff.1.2 t K V tk tv
  subst K
  have xa := anti.1 x hx
  have ya := anti.1 y hy
  obtain_dep ⟨m,meet⟩ := alg.2.2.2.2.2.1 x xa y ya
  have state := states t V tv
  have mv := (state.2.2.1 x xa y ya m meet).mpr ⟨xv,yk⟩
  exact anti.2.2 x hx y hy m meet (fun e => state.1.2.1 (e ▸ mv))

def chain : Sentence := ⟨chain_m,chain_m_freeClosed⟩

theoremₛ derives_chain : Derives ZFC chain := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (chain_sat_l I₀ z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (chain_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
