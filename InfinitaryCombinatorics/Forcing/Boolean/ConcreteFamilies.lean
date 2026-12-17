import InfinitaryCombinatorics.Forcing.Boolean.ContinuumFamilies
import InfinitaryCombinatorics.Forcing.Boolean.ConcreteLocalization
import InfinitaryCombinatorics.Forcing.Boolean.ConcreteLaver
import HechlerContinuum
import ChainResult

/-! In three extensions of a CH ground the six minima
𝔟, 𝔡, 𝔯, 𝔲, 𝔦 and 𝔞 equal 𝔠 = ℵ₂. Localization also realizes
both slalom minima at that same ordinal. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate LargeLocalizer_d / largeLocalizer_m () bound in M using I :=
  ⟪∃ w k c P h, longDom_sat_l(w,k,c,P) ∧ nextCard_sat_l(k,c) ∧
    boundAt_sat_l(w,c) ∧ familiesAt_sat_l(w,c) ∧
    Formula.satisfies_isFunctionFromTo_iff(h,w,w) ∧ (∀ m ∈ w, growth_sat_l(w,h,m)) ∧
    locBound_sat_l(w,h,c) ∧ locDom_sat_l(w,h,c)⟫

def largeLocalizer : Sentence := ⟨largeLocalizer_m,largeLocalizer_m_freeClosed⟩

def familyTheory : SetTheory.Theory :=
  YesMetaZFC.SetTheory.Theory.insert largeFamilies
    (YesMetaZFC.SetTheory.Theory.insert largeIndep (withSentence largeTwo))

namespace Iteration
variable {M : Structure.{1}}

theoremₛ families_read (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η largeTwo.formula) :
    Formula.satisfies η largeFamilies.formula ∧ Formula.satisfies η largeIndep.formula := by
  obtain_dep ⟨w,k,c,P,⟨hw,one,lt,py,pow,d⟩,_,b,r,u,i,a⟩ :=
    (largeTwo_sat_l (pairing z) z.1 η).mp sat
  exact ⟨(largeFamilies_sat_l (pairing z) z.1 η).mpr
      ⟨w,k,c,P,⟨hw,one,py,pow,lt,d,r⟩,b,u,a⟩,
    (largeIndep_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,one,lt,hw,py,pow,r,u,i⟩⟩

/-- The two orders have different histories, but identical terminal
syntax for 𝔟, 𝔡 and the continuum. -/
theorem same_bd : Hechler.terminal = Laver.terminal := rfl

theoremₛ high_read (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η Laver.terminal.formula) :
    Formula.satisfies η largeTwo.formula ∧ Formula.satisfies η laverTwo.formula := by
  have row := (laver_read z η sat).1
  obtain_dep ⟨w,k,c,P,hd,next,b⟩ := (laverTwo_sat_l (pairing z) z.1 η).mp row
  exact ⟨(largeTwo_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,hd,next,b,
    families_of_bound z hd.1 hd.2.2.2.1 hd.2.2.2.2.1 b⟩,row⟩

theoremₛ high_localizer (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η Localization.terminal.formula) :
    Formula.satisfies η largeLocalizer.formula ∧ Formula.satisfies η largeTwo.formula := by
  have row := (localization_read z η sat).1
  obtain_dep ⟨w,k,c,P,h,hd,next,b,loc⟩ := (localizerTwo_sat_l (pairing z) z.1 η).mp row
  have all := families_of_bound z hd.1 hd.2.2.2.1 hd.2.2.2.2.1 b
  exact ⟨(largeLocalizer_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,h,hd,next,b,all,loc⟩,
    (largeTwo_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,hd,next,b,all⟩⟩

universe u
theoremₛ hechler_result : Definable.Result.{u} Hechler.formula Hechler.terminal false := by
  intro G z enum onto ω κ γ P δ b F K D V ch it hd hv U gen
  exact Hechler.terminal_generic z enum onto ch it hd hv gen

theoremₛ laver_result : Definable.Result.{u} Laver.formula Laver.terminal true := by
  intro G z _ _ ω κ γ P δ b F K D V ch it hd hv U gen
  exact Laver.terminal_generic z ch it hd hv gen

theoremₛ localization_result :
    Definable.Result.{u} Localization.formula Localization.terminal false := by
  intro G z enum onto ω κ γ P δ b F K D V ch it hd hv U gen
  exact Localization.terminal_generic z enum onto ch it hd hv gen

theoremₛ high_model {θ : UnarySchema 2} {cs}
    (proof : Definable.Result.{1} θ Laver.terminal cs) (ext : Definable.HasLongModel θ cs) :
    ∃ N : Structure.{1}, N.Models familyTheory := by
  obtain_dep ⟨N,h⟩ := (proof.map (σ := largeTwo) (fun z η sat => (high_read z η sat).1)).model ext
  exact ⟨N,extend h families_read⟩

theoremₛ high_small {θ : UnarySchema 2} {cs} (proof : Definable.Result.{0} θ Laver.terminal cs) :
    Definable.Result.{0} θ largeTwo cs :=
  proof.map (read_small (c := laverTwo) high_read)

end Iteration

def buildHechler := Definable.chainResult Hechler.formula largeTwo
def buildLaverFamilies := Definable.properResult Laver.formula largeTwo
def buildLocalizationFamilies := Definable.chainResult Localization.formula largeLocalizer

theoremₛ derives_buildHechler : Derives ZFC buildHechler :=
  Definable.derives_chain_result _ _ Hechler.chain (Iteration.high_small Iteration.hechler_result)

theoremₛ derives_buildLaverFamilies : Derives ZFC buildLaverFamilies :=
  Definable.derives_proper_result _ _ Laver.presentation.projections
    (Iteration.high_small Iteration.laver_result)

theoremₛ derives_buildLocalizationFamilies : Derives ZFC buildLocalizationFamilies :=
  Definable.derives_chain_result _ _ Localization.chain
    (Iteration.localization_result.map
      (Iteration.read_small (c := largeTwo) Iteration.high_localizer))

theorem hechler_model : ∃ N : Structure.{1}, N.Models familyTheory :=
  Iteration.high_model Iteration.hechler_result (Definable.long_model _ false Hechler.ordered)

theorem laver_families_model : ∃ N : Structure.{1}, N.Models familyTheory :=
  Iteration.high_model Iteration.laver_result Laver.long_extension

theoremₛ localization_families_model :
    ∃ N : Structure.{1}, N.Models (YesMetaZFC.SetTheory.Theory.insert largeLocalizer familyTheory) := by
  obtain_dep ⟨N,h⟩ := Iteration.localization_result.model Localization.long_extension
  have joint := Iteration.extend h Iteration.high_localizer
  have base : N.Models (withSentence largeTwo) := by
    refine ⟨h.1,fun s hs => joint.2 s (.inr ?_)⟩
    exact hs.elim (fun a => .inr (.inl a)) Or.inl
  have all := Iteration.extend base Iteration.families_read
  exact ⟨N,h.1,fun s hs => hs.elim (fun eq => joint.2 s (.inl eq)) (all.2 s)⟩

theorem hechler_concrete : Consistent familyTheory := by
  obtain ⟨_,h⟩ := hechler_model
  exact FirstOrderSemantics.consistent_l h

theorem laver_families_concrete : Consistent familyTheory := by
  obtain ⟨_,h⟩ := laver_families_model
  exact FirstOrderSemantics.consistent_l h

theorem localization_families_concrete :
    Consistent (YesMetaZFC.SetTheory.Theory.insert largeLocalizer familyTheory) := by
  obtain ⟨_,h⟩ := localization_families_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
