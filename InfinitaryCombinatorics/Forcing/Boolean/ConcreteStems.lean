import InfinitaryCombinatorics.Forcing.Boolean.ConcreteFamilies
import StemValues

/-! The internal eventually different and anti-localization iterations
both realize the same four large characteristics 𝔡, 𝔯, 𝔲, 𝔦. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate StemTwo_d / stemTwo_m () bound in M using I :=
  ⟪∃ w k c P, stemBase_sat_l(w,k,c,P) ∧ nextCard_sat_l(k,c) ∧
    ultraAt_sat_l(w,c) ∧ indepAt_sat_l(w,c)⟫

def stemTwo : Sentence := ⟨stemTwo_m,stemTwo_m_freeClosed⟩

def stemTheory : SetTheory.Theory :=
  YesMetaZFC.SetTheory.Theory.insert edValues
    (YesMetaZFC.SetTheory.Theory.insert largeIndep (withSentence stemTwo))

namespace Iteration
variable {M : Structure.{1}}

theoremₛ stem_at (z : M.Models ZFC) {w k c P} (base : BaseValues_d (pairing z) w k c P)
    (d : DomLeast_d (pairing z) w c) (r : ReapLeast_d (pairing z) w c) :
    StemBase_d (pairing z) w k c P ∧ NextCard_d (pairing z) k c ∧
    UltraAt_d (pairing z) w c ∧ IndepAt_d (pairing z) w c := by
  obtain ⟨⟨hw,one,lt,py,pow,dom⟩,next⟩ := read_base z base d
  have reap := reaping_at z hw r
  exact ⟨⟨hw,one,py,pow,lt,dom,reap⟩,next,ultra_at z hw reap (power_ultra z hw py pow),
    indep_at z hw py pow (continuum_large z hw py pow) reap⟩

theoremₛ stem_read (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η Stem.terminal.formula) :
    Formula.satisfies η stemTwo.formula ∧ Formula.satisfies η edValues.formula := by
  obtain_dep ⟨w,k,c,P,base,d,r⟩ := (Stem.terminal_sat_l (pairing z) z.1 η).mp sat
  have all := stem_at z base d r
  exact ⟨(stemTwo_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,all⟩,
    (edValues_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,all.1⟩⟩

theoremₛ stem_families (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η stemTwo.formula) :
    Formula.satisfies η edValues.formula ∧ Formula.satisfies η largeIndep.formula := by
  obtain_dep ⟨w,k,c,P,common,_,u,i⟩ := (stemTwo_sat_l (pairing z) z.1 η).mp sat
  have ⟨hw,one,py,pow,lt,_,r⟩ := common
  exact ⟨(edValues_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,common⟩,
    (largeIndep_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,one,lt,hw,py,pow,r,u,i⟩⟩

theoremₛ stem_model {θ : UnarySchema 2} (proof : Definable.Result.{1} θ Stem.terminal false)
    (ordered : Definable.Ordered.{1} θ) : ∃ N : Structure.{1}, N.Models stemTheory := by
  have row := proof.map (σ := stemTwo) (fun z η sat => (stem_read z η sat).1)
  obtain_dep ⟨N,h⟩ := row.model (Definable.long_model _ false ordered)
  exact ⟨N,extend h stem_families⟩

end Iteration

def buildED := Definable.chainResult EventuallyDifferent.formula stemTwo
def buildAntiLocalization := Definable.chainResult AntiLocalization.formula stemTwo

theoremₛ derives_buildED : Derives ZFC buildED :=
  Definable.derives_chain_result _ _ EventuallyDifferent.chain
    (Stem.diff_result.map (Iteration.read_small (c := edValues) Iteration.stem_read))

theoremₛ derives_buildAntiLocalization : Derives ZFC buildAntiLocalization :=
  Definable.derives_chain_result _ _ AntiLocalization.chain
    (Stem.anti_result.map (Iteration.read_small (c := edValues) Iteration.stem_read))

theorem ed_model : ∃ N : Structure.{1}, N.Models stemTheory :=
  Iteration.stem_model Stem.diff_result EventuallyDifferent.ordered

theorem antiLocalization_model : ∃ N : Structure.{1}, N.Models stemTheory :=
  Iteration.stem_model Stem.anti_result AntiLocalization.ordered

theorem ed_concrete : Consistent stemTheory := by
  obtain ⟨_,h⟩ := ed_model
  exact FirstOrderSemantics.consistent_l h

theorem antiLocalization_concrete : Consistent stemTheory := by
  obtain ⟨_,h⟩ := antiLocalization_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
