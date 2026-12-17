import InfinitaryCombinatorics.Forcing.Boolean.ConcreteSeparated
import InfinitaryCombinatorics.Forcing.Boolean.IterationBases
import BlockModels

/-! ED and anti-localization both give 𝔰 = 𝔰ω = ℵ₁ < 𝔯 = ℵ₂ over CH. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate StemSplitTwo_d / stemSplitTwo_m () bound in M using I :=
  ⟪∃ w k c P, separatedValues_sat_l(w,k,c,P) ∧ splitAt_sat_l(w,k) ∧ omegaSplitAt_sat_l(w,k)⟫

def stemSplitTwo : Sentence := ⟨stemSplitTwo_m,stemSplitTwo_m_freeClosed⟩
def stemSplitTheory := YesMetaZFC.SetTheory.Theory.insert stemSplitTwo separatedTheory

namespace Iteration
variable {M : Structure.{1}}

/-- The same family witnesses both upper bounds. Simultaneous splitting
of new countable sequences is interpreted by the earlier object formula. -/
theoremₛ stem_split_read (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η Stem.splitModel.formula) :
    Formula.satisfies η stemSplitTwo.formula ∧ Formula.satisfies η Stem.separated.formula := by
  obtain_dep ⟨w,k,c,P,base,s,⟨X,small,rows⟩,b,d,r,both⟩ :=
    (Stem.splitModel_sat_l (pairing z) z.1 η).mp sat
  have sn := split_at z base.1 s
  exact ⟨(stemSplitTwo_sat_l (pairing z) z.1 η).mpr
      ⟨w,k,c,P,separated_at z base b d r both,sn,omega_at z base.1 sn small rows⟩,
    (Stem.separated_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,base,b,d,r,both⟩⟩

theoremₛ stem_split_model (h : M.Models (withSentence Stem.splitModel)) :
    M.Models stemSplitTheory := by
  have joint := extend h stem_split_read
  have prev := separated_model
    (consequence h (fun z η sat => (stem_split_read z η sat).2))
  refine ⟨h.1,fun s hs => ?_⟩
  rcases hs with eq | other
  · exact joint.2 s (.inl eq)
  exact prev.2 s other

theoremₛ realize_stem_split {θ : UnarySchema 2}
    (proof : Definable.Result.{1} θ Stem.splitModel false)
    (ordered : Definable.Ordered.{1} θ) : ∃ N : Structure.{1}, N.Models stemSplitTheory := by
  obtain_dep ⟨N,h⟩ := proof.model (Definable.long_model _ false ordered)
  exact ⟨N,stem_split_model h⟩

end Iteration

def buildEDSplit := Definable.chainResult EventuallyDifferent.formula stemSplitTwo
def buildAntiSplit := Definable.chainResult AntiLocalization.formula stemSplitTwo

theoremₛ derives_buildEDSplit : Derives ZFC buildEDSplit :=
  Definable.derives_chain_result _ _ EventuallyDifferent.chain
    (Stem.ed_split.map (Iteration.read_small (c := Stem.separated) Iteration.stem_split_read))

theoremₛ derives_buildAntiSplit : Derives ZFC buildAntiSplit :=
  Definable.derives_chain_result _ _ AntiLocalization.chain
    (Stem.anti_split.map (Iteration.read_small (c := Stem.separated) Iteration.stem_split_read))

theorem ed_split_concrete : Consistent stemSplitTheory := by
  obtain ⟨_,h⟩ := Iteration.realize_stem_split Stem.ed_split EventuallyDifferent.ordered
  exact FirstOrderSemantics.consistent_l h

theorem anti_split_concrete : Consistent stemSplitTheory := by
  obtain ⟨_,h⟩ := Iteration.realize_stem_split Stem.anti_split AntiLocalization.ordered
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
