import Formalizations.CHBracket.PairEquivalences

/-!
# The literal function statements and their ZF equivalences

Use the built-in YesMetaZFC negation of CH as the antecedent of
the implication. Each conversion is proved in the original calculus.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace Unordered
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

def strong : Sentence := ⟨strong_m,strong_m_freeClosed⟩
def binary : Sentence := ⟨binary_m,binary_m_freeClosed⟩
def finite : Sentence := ⟨finite_m,finite_m_freeClosed⟩
def question : Sentence := implies nativeNotCH strong

variable (zf : M.Models ZF)
include zf

theorem strong_at : M.SatisfiesSentence strong ↔ M.SatisfiesSentence Object.strong := by
  let I := canonical zf
  rw [at_env strong M.nonempty.some,at_env Object.strong M.nonempty.some]
  exact (strong_sat_l I zf.1 _).trans ((strong_iff zf).trans (Object.strong_sat_l I zf.1 _).symm)

theorem binary_at : M.SatisfiesSentence binary ↔ M.SatisfiesSentence Object.binaryStrong := by
  let I := canonical zf
  rw [at_env binary M.nonempty.some,at_env Object.binaryStrong M.nonempty.some]
  exact (binary_sat_l I zf.1 _).trans ((binary_iff zf).trans (Object.binary_sat_l I zf.1 _).symm)

theorem finite_at : M.SatisfiesSentence finite ↔ M.SatisfiesSentence twoColors := by
  let I := canonical zf
  rw [at_env finite M.nonempty.some,at_env twoColors M.nonempty.some]
  exact (finite_sat_l I zf.1 _).trans ((finite_iff zf).trans (finiteTheorem_sat_l I zf.1 _).symm)

theorem question_at : M.SatisfiesSentence question ↔ M.SatisfiesSentence Object.question := by
  rw [question,implication_at,question_iff_at M.nonempty.some,native_notCH_at zf,strong_at zf]

omit zf

theorem conversions :
    Derives ZF (iffSentence strong Object.strong) ∧
    Derives ZF (iffSentence binary Object.binaryStrong) ∧
    Derives ZF (iffSentence finite twoColors) ∧
    Derives ZF (iffSentence question Object.question) :=
  ⟨LargeModels.complete .extensionality (fun _ z => (iff_at _ _).mpr (strong_at z)),
   LargeModels.complete .extensionality (fun _ z => (iff_at _ _).mpr (binary_at z)),
   LargeModels.complete .extensionality (fun _ z => (iff_at _ _).mpr (finite_at z)),
   LargeModels.complete .extensionality (fun _ z => (iff_at _ _).mpr (question_at z))⟩

end Unordered

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
