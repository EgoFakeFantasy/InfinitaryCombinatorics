import InfinitaryCombinatorics.Forcing.Boolean.CofinalityLaws
import InfinitaryCombinatorics.Forcing.Boolean.ConcretePerfect
import ChainResult

/-! The same three countable-support extensions also realize 𝔭 = 𝔥 = ℵ₁.
The Miller calculation uses 𝔰. The perfect tree calculations use 𝔟. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values


open Characteristics

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate MillerDense_d / millerDense_m () bound in M using I :=
  ⟪∃ w k c P, longDom_sat_l(w,k,c,P) ∧ nextCard_sat_l(k,c) ∧ fourMinima_sat_l(w,k) ∧
    omegaSplitAt_sat_l(w,k) ∧ ultraAt_sat_l(w,k) ∧ pAt_sat_l(w,k) ∧ hAt_sat_l(w,k)⟫

set_predicate PerfectDense_d / perfectDense_m () bound in M using I :=
  ⟪∃ w k c P, Formula.satisfies_isOmega_iff(w) ∧ firstUncountable_sat_l(w,k) ∧
    nextCard_sat_l(k,c) ∧ Formula.satisfies_isPowerSet_iff(P,w) ∧
    Formula.satisfies_isCardinalOf_iff(c,P) ∧ boundAt_sat_l(w,k) ∧
    domAt_sat_l(w,k) ∧ splitAt_sat_l(w,k) ∧ pAt_sat_l(w,k) ∧ hAt_sat_l(w,k)⟫

end

def millerDense : Sentence := ⟨millerDense_m,millerDense_m_freeClosed⟩
def perfectDense : Sentence := ⟨perfectDense_m,perfectDense_m_freeClosed⟩

namespace Iteration

variable {M : Structure.{1}}

theoremₛ miller_dense (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η millerTwo.formula) :
    Formula.satisfies η millerDense.formula := by
  obtain_dep ⟨w,k,c,P,base,next,four,all,u⟩ := (millerTwo_sat_l (pairing z) z.1 η).mp sat
  exact (millerDense_sat_l (pairing z) z.1 η).mpr
    ⟨w,k,c,P,base,next,four,all,u,ph_of_split z base.1 base.2.2.2.1 base.2.1 four.2.1⟩

theoremₛ perfect_dense (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η perfectTwo.formula) :
    Formula.satisfies η perfectDense.formula := by
  obtain_dep ⟨w,k,c,P,hw,first,next,power,cont,b,d,s⟩ := (perfectTwo_sat_l (pairing z) z.1 η).mp sat
  exact (perfectDense_sat_l (pairing z) z.1 η).mpr
    ⟨w,k,c,P,hw,first,next,power,cont,b,d,s,ph_of_bound z hw power first b⟩

theoremₛ strengthen {old row base full : Sentence}
    (h : M.Models (YesMetaZFC.SetTheory.Theory.insert old
      (YesMetaZFC.SetTheory.Theory.insert row (withSentence base))))
    (read : ∀ _z : M.Models ZFC, ∀ η : Env M 0,
      Formula.satisfies η old.formula → Formula.satisfies η full.formula) :
    M.Models (YesMetaZFC.SetTheory.Theory.insert full
      (YesMetaZFC.SetTheory.Theory.insert old
        (YesMetaZFC.SetTheory.Theory.insert row (withSentence base)))) := by
  have z : M.Models ZFC := ⟨h.1,fun s hs => h.2 s (.inr (.inr (.inl hs)))⟩
  refine ⟨h.1,fun s hs => ?_⟩
  rcases hs with rfl | prev
  · have sat := h.2 old (.inl rfl)
    rw [Structure.satisfiesSentence_iff] at sat ⊢
    exact fun f => read z ⟨Fin.elim0,f⟩ (sat f)
  exact h.2 _ prev

universe u

theoremₛ miller_result : Definable.Result.{u} Miller.formula millerJoint true := by
  intro G z _ _ ω κ γ P δ b F K D V ch it hd hv U gen
  obtain_dep ⟨A,fam⟩ := Mad.one_hit_of_ch z ch.1 ch.2.1 ch.2.2.2.1 ch.2.2.2.2
  exact miller_joint_generic z ch (A := A) fam it hd hv gen

theoremₛ perfect_result (L : BinarySchema 1) (top : TreeFactor.Full.{u} L)
    (spec : BinaryTree.Presents.{u} L)
    (keep : Derives ZFC (Bounding.forced (TreeFactor.formula L))) :
    Definable.Result.{u} (TreeFactor.formula L) BinaryTree.terminal true := by
  intro G z _ _ ω κ γ P δ b F K D V ch it hd hv U gen
  exact BinaryTree.terminal_generic z L top spec keep ch it hd hv gen

theoremₛ dense_perfect_result (L : BinarySchema 1) (top : TreeFactor.Full.{0} L)
    (spec : BinaryTree.Presents.{0} L)
    (keep : Derives ZFC (Bounding.forced (TreeFactor.formula L))) :
    Derives ZFC (Definable.properResult (TreeFactor.formula L) perfectDense) := by
  apply Definable.derives_proper_result _ _ (BinaryTree.presentation L top spec).projections
  apply (perfect_result L top spec keep).map
  exact read_small (c := perfectTwo) fun z η sat =>
    let old := (perfect_read z η sat).1
    ⟨perfect_dense z η old,old⟩

end Iteration

def buildMillerDense := Definable.properResult Miller.formula millerDense
def buildSacksDense := Definable.properResult CountableSupport.Sacks.formula perfectDense
def buildSilverDense := Definable.properResult CountableSupport.Silver.formula perfectDense

theoremₛ derives_buildMillerDense : Derives ZFC buildMillerDense := by
  apply Definable.derives_proper_result _ _ Miller.presentation.projections
  apply Iteration.miller_result.map
  exact Iteration.read_small (c := millerTwo) fun z η sat =>
    let old := (Iteration.miller_read z η sat).1
    ⟨Iteration.miller_dense z η old,old⟩

theorem derives_buildSacksDense : Derives ZFC buildSacksDense :=
  Iteration.dense_perfect_result _ CountableSupport.Sacks.full CountableSupport.Sacks.presents
    CountableSupport.Sacks.derives_bounding_iteration

theorem derives_buildSilverDense : Derives ZFC buildSilverDense :=
  Iteration.dense_perfect_result _ CountableSupport.Silver.full CountableSupport.Silver.presents
    CountableSupport.Silver.derives_bounding_iteration

def millerDenseTheory : SetTheory.Theory :=
  YesMetaZFC.SetTheory.Theory.insert millerDense
    (YesMetaZFC.SetTheory.Theory.insert millerTwo
      (YesMetaZFC.SetTheory.Theory.insert InfinitaryCombinatorics.Forcing.Boolean.millerValues
        (withSentence millerJoint)))

def perfectDenseTheory : SetTheory.Theory :=
  YesMetaZFC.SetTheory.Theory.insert perfectDense
    (YesMetaZFC.SetTheory.Theory.insert perfectTwo
      (YesMetaZFC.SetTheory.Theory.insert strictDC (withSentence BinaryTree.terminal)))

theorem miller_dense_model : ∃ N : Structure.{1}, N.Models millerDenseTheory := by
  obtain ⟨N,h⟩ := miller_model
  exact ⟨N,Iteration.strengthen h Iteration.miller_dense⟩

theorem miller_dense_concrete : Consistent millerDenseTheory := by
  obtain ⟨_,h⟩ := miller_dense_model
  exact FirstOrderSemantics.consistent_l h

theorem sacks_dense_model : ∃ N : Structure.{1}, N.Models perfectDenseTheory := by
  obtain ⟨N,h⟩ := sacks_model
  exact ⟨N,Iteration.strengthen h Iteration.perfect_dense⟩

theorem sacks_dense_concrete : Consistent perfectDenseTheory := by
  obtain ⟨_,h⟩ := sacks_dense_model
  exact FirstOrderSemantics.consistent_l h

theorem silver_dense_model : ∃ N : Structure.{1}, N.Models perfectDenseTheory := by
  obtain ⟨N,h⟩ := silver_model
  exact ⟨N,Iteration.strengthen h Iteration.perfect_dense⟩

theorem silver_dense_concrete : Consistent perfectDenseTheory := by
  obtain ⟨_,h⟩ := silver_dense_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
