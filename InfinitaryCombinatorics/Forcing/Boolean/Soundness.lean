import InfinitaryCombinatorics.Forcing.Boolean.Truth
import YesMetaZFC.SetTheory.Definitional.Project.ClosedEnv

/-! Boolean soundness for the original Project derivation relation.
A condition can support all the premises without being the greatest element. -/

noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC.SetTheory Definitional.Project
universe u

/-- The free assignment is immaterial by Project closedness. -/
def sentence (B : Type u) [CompleteBooleanAlgebra B] (s : Sentence) : B :=
  value (⟨Fin.elim0, fun _ => Classical.choice inferInstance⟩ : Assignment B 0) s.formula

variable {B : Type u} [CompleteBooleanAlgebra B] {b : B}
  {T : YesMetaZFC.SetTheory.Theory} {s : Sentence}

theorem Point.sentence_iff (U : Point B) (s : Sentence) :
    U.model.SatisfiesSentence s ↔ U.holds (sentence B s) := by
  let ρ : Assignment B 0 := ⟨Fin.elim0, fun _ => Classical.choice inferInstance⟩
  rw [Structure.satisfiesSentence_iff]
  change _ ↔ U.holds (value ρ s.formula)
  rw [← U.truth]
  constructor
  · intro h
    exact (Formula.closed_env_l _ s.freeClosed (ρ := ⟨Fin.elim0, (U.env ρ).free⟩)
      (Subsingleton.elim _ _)).mp (h _)
  · intro h f
    exact (Formula.closed_env_l _ s.freeClosed (Subsingleton.elim _ _)).mp h

theorem Point.models (U : Point B) (hb : U.holds b)
    (h : ∀ t, T t → b ≤ sentence B t) : U.model.Models T :=
  ⟨U.extensional, fun t ht => (U.sentence_iff t).mpr (U.mono hb (h t ht))⟩

theorem le_of_points {a : B} (h : ∀ U : Point B, U.holds b → U.holds a) : b ≤ a := by
  have e : b ⊓ aᶜ = ⊥ := by
    by_contra hn
    obtain ⟨U,hu⟩ := Point.exists_point hn
    obtain ⟨hb,ha⟩ := (U.inf _ _).mp hu
    exact (U.compl _).mp ha (h U hb)
  have le := le_himp_iff.mpr e.le
  simpa only [himp_bot, compl_compl] using le

/-- Reuse the six-rule soundness proof for the unmodified Project kernel. -/
theorem sound (h : ∀ t, T t → b ≤ sentence B t) (d : Derives T s) :
    b ≤ sentence B s :=
  le_of_points fun U hb => (U.sentence_iff s).mp
    (FirstOrderSemantics.sound_l (U.models hb h) d)

/-- A metatheorem in the host. No generic enumeration or well-founded
presentation of the point quotient is required. -/
theorem consistent_below (hb : b ≠ ⊥) (h : ∀ t, T t → b ≤ sentence B t) :
    Consistent T := by
  obtain ⟨U,hu⟩ := Point.exists_point hb
  exact FirstOrderSemantics.consistent_l (U.models hu h)

theorem consistent_insert (h : ∀ t, T t → sentence B t = ⊤) (hs : sentence B s ≠ ⊥) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert s T) := by
  apply consistent_below hs
  intro t ht
  rcases ht with rfl | ht
  · exact le_rfl
  · exact le_top.trans_eq (h t ht).symm

end InfinitaryCombinatorics.Forcing.Boolean
