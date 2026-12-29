import InfinitaryCombinatorics.InnerModel.Guessing.CCC.LocalTruth
import InfinitaryCombinatorics.InnerModel.Guessing.CountableLadders
import InfinitaryCombinatorics.InnerModel.Guessing.WeakSentence
import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Successor

/-!
# Simultaneous consequences of a failure of Pr

The cofinality in the conclusion is the fifth parameter. The strict
inequality ω₁ < χ guards both the singularity conclusion and the
inner-model lower bound. The continuum test belongs to the model
in which the conclusion is evaluated.
-/
noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing.CCC
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Width InfinitaryCombinatorics.Jensen.Square
universe u
variable {M : Structure.{u}}

variable (Z : M.Models ZF) in
set_predicate LocalExclusions / localExclusions_m (w χ μ ν d) bound in M using (pairs Z), Z, Z.1 :=
  ⟪Parameters(w,χ,μ,ν,d) ∧ HasMeeting(w,ν,χ) ∧
    ¬ LocalPr(w,μ,ν) ∧ ¬ ObjectG(w,ν,μ) ∧ ¬ ObjectW(w,ν,μ) ∧
    ¬ LateLaw(χ,μ,ν) ∧ ¬ ListOrRegular(χ,μ,ν) ∧ ¬ weak_sat(χ,μ) ∧
    (ν ∈ χ → d ∈ χ) ∧ (SmallContinuum(w,μ) → ObjectLadders(w,ν,μ))⟫

/-- Include both existing closed sentences in the five-place formula.
Slots 3 and 1 are the checked ω₁ and χ respectively. -/
def exclusions_m : Formula 1 5 :=
  .conj (countableFormula.formula.rename Fin.elim0)
    (.conj localExclusions_m
      (.imp (.mem (.bound 3) (.bound 1)) (innerMeasurable.formula.rename Fin.elim0)))

theoremₛ exclusions_m_freeClosed : exclusions_m.FreeClosed :=
  ⟨(Definitional.Formula.freeClosed_rename _ _).mpr countableFormula.freeClosed,
    localExclusions_m_freeClosed,⟨rfl,rfl⟩,
    (Definitional.Formula.freeClosed_rename _ _).mpr innerMeasurable.freeClosed⟩

def Exclusions (Z : M.Models ZF) (w χ μ ν d : M.Domain) : Prop :=
  CountableLaw (pairs Z) ∧ LocalExclusions Z w χ μ ν d ∧
    (M.mem ν χ → M.SatisfiesSentence innerMeasurable)

private theoremₛ read_sentence {n : Nat} (ρ : Env M n) (s : Sentence) :
    Formula.satisfies ρ (s.formula.rename Fin.elim0) ↔ M.SatisfiesSentence s := by
  rw [Formula.satisfies_rename]
  exact (Formula.closed_env_l s.formula s.freeClosed
    (η := ⟨Fin.elim0,ρ.free⟩) (funext fun i => Fin.elim0 i)).trans (readClosed s ρ.free)

theoremₛ exclusions_sat_l (Z : M.Models ZF) (ρ : Env M 5) :
    Formula.satisfies ρ exclusions_m ↔
      Exclusions Z (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) := by
  unfold exclusions_m Exclusions
  rw [Formula.satisfies_conj_iff,read_sentence ρ countableFormula,countable_iff Z,
    Formula.satisfies_conj_iff,localExclusions_sat_l Z ρ,Formula.satisfies_imp_iff,
    Formula.satisfies_mem_iff,read_sentence ρ innerMeasurable]
  rfl

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => pairs Z

theoremₛ exclusions_of_countable {w χ μ ν d : M.Domain} (law : CountableLaw I)
    (params : Parameters I w χ μ ν d) (bad : ¬ LocalPr I w μ ν) :
    Exclusions Z w χ μ ν d := by
  obtain ⟨hw,wc,cc,next,one,cf⟩ := params
  have meet := meeting_of_countable C law w ν χ hw one ⟨cc,wc⟩
  have ng : ¬ ObjectG I w ν μ := fun g => bad (pr_of_g C hw wc cc next one meet g)
  have nw : ¬ ObjectW I w ν μ := fun weak => ng (g_of_w C hw wc cc next one meet weak)
  have late : ¬ LateLaw I χ μ ν := fun h => nw (w_of_late C hw wc cc next one h)
  have lists : ¬ ListOrRegular I χ μ ν :=
    fun h => bad (local_with_meeting C w χ μ ν hw wc cc next one meet h)
  have weak : ¬ WeakAt Z χ μ :=
    fun h => lists (.inl (lists_of_weak Z cc.1 next.1 h ν))
  refine ⟨law,⟨⟨hw,wc,cc,next,one,cf⟩,meet,bad,ng,nw,late,lists,weak,?_,?_⟩,?_⟩
  · intro nc
    have sing := singular_of_irregular C hw wc cc (fun hr => lists (.inr ⟨hr,nc⟩))
    obtain_dep ⟨i,ic,ci⟩ := sing.2
    exact (ci.eq cf) ▸ ic
  · intro small
    have ladders := (implication_iff _ _).mp (FirstOrderSemantics.sound_l C
      countable_ladders_derives) ((countable_iff Z).mpr law)
    exact ((small_continuum_ladders_iff Z).mp ladders w χ μ ν hw wc cc next one small).mp bad
  intro nc
  apply (implication_iff _ _).mp (FirstOrderSemantics.sound_l C successorPr_lower_bound)
  exact (negated_iff _).mpr fun h =>
    bad ((successorLocal_iff Z).mp h w χ μ ν hw one nc cc next)

end InfinitaryCombinatorics.DoddJensen.Guessing.CCC
