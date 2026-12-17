import InfinitaryCombinatorics.Forcing.Boolean.ConcreteAnti
import InfinitaryCombinatorics.Forcing.Boolean.CofinalityLaws
import PromiseValues

/-! The ED and anti-localization extensions each realize 𝔭 = 𝔥 = 𝔟 = ℵ₁
and 𝔡 = 𝔯 = 𝔲 = 𝔦 = 𝔠 = ℵ₂, jointly with all previous width computations. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open Characteristics

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate SeparatedValues_d / separatedValues_m (w k c P) in M using I :=
  ⟪stemBase_sat_l(w,k,c,P) ∧ nextCard_sat_l(k,c) ∧
    boundAt_sat_l(w,k) ∧ pAt_sat_l(w,k) ∧ hAt_sat_l(w,k) ∧
    ultraAt_sat_l(w,c) ∧ indepAt_sat_l(w,c) ∧ diffBound_sat_l(w,c) ∧
    diffDom_sat_l(w,c) ∧ antiAll_sat_l(w,c)⟫

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate SeparatedTwo_d / separatedTwo_m () bound in M using I :=
  ⟪∃ w k c P, separatedValues_sat_l(w,k,c,P)⟫

def separatedTwo : Sentence := ⟨separatedTwo_m,separatedTwo_m_freeClosed⟩
def separatedTheory := YesMetaZFC.SetTheory.Theory.insert separatedTwo antiTheory

namespace Iteration
variable {M : Structure.{1}}

/-- The checked ground functions decide 𝔟. The two inequalities
𝔭 ≤ 𝔥 ≤ 𝔟 then decide both smaller characteristics in this same extension. -/
theoremₛ separated_at (z : M.Models ZFC) {w k c P} (base : BaseValues_d (pairing z) w k c P)
    (b : UnbLeast_d (pairing z) w k) (d : DomLeast_d (pairing z) w c)
    (r : ReapLeast_d (pairing z) w c) (both : Stem.TwoWays_d (pairing z) w c) :
    SeparatedValues_d (pairing z) w k c P := by
  obtain ⟨common,next,u,i⟩ := stem_at z base d r
  obtain ⟨db,dd⟩ := difference_at z base.1 base.2.2.2.1 base.2.2.2.2 both
  have bn := bound_at z base.1 b
  obtain ⟨pn,hn⟩ := ph_of_bound z base.1 base.2.2.2.1 common.2.1 bn
  exact ⟨common,next,bn,pn,hn,u,i,db,dd,anti_all z base.1 db dd⟩

theoremₛ separated_read (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η Stem.separated.formula) :
    Formula.satisfies η separatedTwo.formula ∧ Formula.satisfies η Stem.difference.formula := by
  obtain_dep ⟨w,k,c,P,base,b,d,r,both⟩ := (Stem.separated_sat_l (pairing z) z.1 η).mp sat
  exact ⟨(separatedTwo_sat_l (pairing z) z.1 η).mpr
      ⟨w,k,c,P,separated_at z base b d r both⟩,
    (Stem.difference_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,base,d,r,both⟩⟩

theoremₛ separated_model (h : M.Models (withSentence Stem.separated)) :
    M.Models separatedTheory := by
  have joint := extend h separated_read
  have hd := consequence (τ := Stem.difference) h (fun z η sat => (separated_read z η sat).2)
  have widths := extend hd anti_read
  have prev := difference_model hd
  refine ⟨h.1,fun s hs => ?_⟩
  rcases hs with eq | eq | other
  · exact joint.2 s (.inl eq)
  · exact widths.2 s (.inl eq)
  exact prev.2 s other

theoremₛ realize_separated {θ : UnarySchema 2}
    (proof : Definable.Result.{1} θ Stem.separated false)
    (ordered : Definable.Ordered.{1} θ) : ∃ N : Structure.{1}, N.Models separatedTheory := by
  obtain_dep ⟨N,h⟩ := proof.model (Definable.long_model _ false ordered)
  exact ⟨N,separated_model h⟩

end Iteration

def buildEDSeparated := Definable.chainResult EventuallyDifferent.formula separatedTwo
def buildAntiSeparated := Definable.chainResult AntiLocalization.formula separatedTwo

theoremₛ derives_buildEDSeparated : Derives ZFC buildEDSeparated :=
  Definable.derives_chain_result _ _ EventuallyDifferent.chain
    (Stem.ed_separated.map (Iteration.read_small (c := Stem.difference) Iteration.separated_read))

theoremₛ derives_buildAntiSeparated : Derives ZFC buildAntiSeparated :=
  Definable.derives_chain_result _ _ AntiLocalization.chain
    (Stem.anti_separated.map (Iteration.read_small (c := Stem.difference) Iteration.separated_read))

theorem ed_separated_concrete : Consistent separatedTheory := by
  obtain ⟨_,h⟩ := Iteration.realize_separated Stem.ed_separated EventuallyDifferent.ordered
  exact FirstOrderSemantics.consistent_l h

theorem anti_separated_concrete : Consistent separatedTheory := by
  obtain ⟨_,h⟩ := Iteration.realize_separated Stem.anti_separated AntiLocalization.ordered
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
