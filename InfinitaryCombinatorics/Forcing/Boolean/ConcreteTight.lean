import InfinitaryCombinatorics.Forcing.Boolean.ConcreteBlockSplitting
import InfinitaryCombinatorics.Forcing.Boolean.IterationMAD
import MadBlockModels
import MadSharedTheory

/-! The ED and anti-localization models separate 𝔞 = ℵ₁ from 𝔦 = ℵ₂. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate StemTightTwo_d / stemTightTwo_m () bound in M using I :=
  ⟪∃ w k c P, separatedValues_sat_l(w,k,c,P) ∧ splitAt_sat_l(w,k) ∧ omegaSplitAt_sat_l(w,k) ∧
    adAt_sat_l(w,k) ∧ ∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,k) ∧
      Mad.oneHit_sat_l(w,A) ∧ tightMad_sat_l(w,A)⟫

def stemTightTwo : Sentence := ⟨stemTightTwo_m,stemTightTwo_m_freeClosed⟩
def stemTightTheory := YesMetaZFC.SetTheory.Theory.insert stemTightTwo
  (YesMetaZFC.SetTheory.Theory.insert smallTightMad stemSplitTheory)

namespace Iteration
variable {M : Structure.{1}}

/-- Keep the new tight MAD family in the same model as both splitting
numbers and all the previous width calculations. -/
theoremₛ stem_tight_read (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η Stem.tightModel.formula) :
    Formula.satisfies η stemTightTwo.formula ∧ Formula.satisfies η Stem.splitModel.formula := by
  obtain_dep ⟨w,k,c,P,base,ad,⟨A,size,_,_,hit,mad⟩,s,⟨X,small,rows⟩,b,d,r,both⟩ :=
    (Stem.tightModel_sat_l (pairing z) z.1 η).mp sat
  have sn := split_at z base.1 s
  exact ⟨(stemTightTwo_sat_l (pairing z) z.1 η).mpr
      ⟨w,k,c,P,separated_at z base b d r both,sn,omega_at z base.1 sn small rows,
        mad_at z base.1 ad,A,size,hit,mad⟩,
    (Stem.splitModel_sat_l (pairing z) z.1 η).mpr
      ⟨w,k,c,P,base,s,⟨X,small,rows⟩,b,d,r,both⟩⟩

theoremₛ stem_tight_model (h : M.Models (withSentence Stem.tightModel)) :
    M.Models stemTightTheory := by
  have joint := extend h stem_tight_read
  have prev := stem_split_model (consequence h (fun z η sat => (stem_tight_read z η sat).2))
  have tight := consequence (τ := smallTightMad) h (by
    intro z η sat
    obtain_dep ⟨w,k,_,_,base,_,⟨A,size,_,_,_,mad⟩,_⟩ :=
      (Stem.tightModel_sat_l (pairing z) z.1 η).mp sat
    exact (smallTightMad_sat_l (pairing z) z.1 η).mpr ⟨w,k,A,base.1,base.2.1,size,mad⟩)
  refine ⟨h.1,fun s hs => ?_⟩
  rcases hs with eq | eq | other
  · exact joint.2 s (.inl eq)
  · exact tight.2 s (.inr eq)
  exact prev.2 s other

theoremₛ realize_stem_tight {θ : UnarySchema 2}
    (proof : Definable.Result.{1} θ Stem.tightModel false)
    (ordered : Definable.Ordered.{1} θ) : ∃ N : Structure.{1}, N.Models stemTightTheory := by
  obtain_dep ⟨N,h⟩ := proof.model (Definable.long_model _ false ordered)
  exact ⟨N,stem_tight_model h⟩

end Iteration

def buildEDTight := Definable.chainResult EventuallyDifferent.formula stemTightTwo
def buildAntiTight := Definable.chainResult AntiLocalization.formula stemTightTwo

theoremₛ derives_buildEDTight : Derives ZFC buildEDTight :=
  Definable.derives_chain_result _ _ EventuallyDifferent.chain
    (Stem.ed_tight.map (Iteration.read_small (c := Stem.splitModel) Iteration.stem_tight_read))

theoremₛ derives_buildAntiTight : Derives ZFC buildAntiTight :=
  Definable.derives_chain_result _ _ AntiLocalization.chain
    (Stem.anti_tight.map (Iteration.read_small (c := Stem.splitModel) Iteration.stem_tight_read))

theorem ed_tight_concrete : Consistent stemTightTheory := by
  obtain ⟨_,h⟩ := Iteration.realize_stem_tight Stem.ed_tight EventuallyDifferent.ordered
  exact FirstOrderSemantics.consistent_l h

theorem anti_tight_concrete : Consistent stemTightTheory := by
  obtain ⟨_,h⟩ := Iteration.realize_stem_tight Stem.anti_tight AntiLocalization.ordered
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
