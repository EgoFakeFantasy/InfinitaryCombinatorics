import Formalizations.CHBracket.HistoryRigid
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-!
# More terminals than reals give an uncountable history

A definable partial decoding is single-valued. Choice bounds the
number of terminals by the size of the power set of a countable
set whenever all histories can be injected into the naturals.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace ErdosRado
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

variable (z : M.Models ZFC) {w k c R P : M.Domain}

theorem compose (zf : M.Models ZF) {X Y U : M.Domain}
    (l : M.CardinalLessOrEqual I X Y) (h : M.CardinalLessOrEqual I Y U) :
    M.CardinalLessOrEqual I X U := by
  obtain ⟨f,a⟩ := l
  obtain ⟨g,b⟩ := h
  exact ZF.exists_compositionInjection zf I a b

include z

theorem decode (hc : M.IsOrdinal c) (paint : Paint_d I w c R)
    (cover : ∀ b, M.mem b c → ∃ C, M.mem C P ∧ Code_d I w R b C) :
    M.CardinalLessOrEqual I c P := by
  have zf := ZFC.models_zf_l z
  have hExt := zf.1
  obtainₛ D, hd := ⟪C ∈ P | ∃ b ∈ c, code_sat_l(w,R,b,C)⟫ using I
  obtainₛ F, hf, edge := ⟪C ∈ D ↦ b ∈ c | b ∈ c ∧ code_sat_l(w,R,b,C)⟫ using I
  case unique => exact fun _ _ _ _ a b => code_unique zf hc paint a.1 b.1 a.2 b.2
  have onto : M.IsSetSurjectiveOnto I F D c := by
    intro b hb
    obtain ⟨C,u,v⟩ := cover b hb
    have a := (hd C).mpr ⟨u,b,hb,v⟩
    exact ⟨C,a,(edge C b).mpr ⟨a,hb,v⟩⟩
  exact compose I zf (ZFC.surjection_bound_l I z hf onto)
    (ZF.exists_inclusionInjection zf I fun _ h => ((hd _).mp h).1)

theorem uncountable (hw : M.IsOmega w) (hc : M.IsOrdinal c)
    (power : M.IsPowerSetOf P w) (big : ¬ M.CardinalLessOrEqual I c P)
    (paint : Paint_d I w c R) : ∃ b, M.mem b c ∧
      ∃ H, History_d I w R b H ∧ ¬ M.CardinalLessOrEqual I H w := by
  have zf := ZFC.models_zf_l z
  by_contra bad
  apply big
  obtain ⟨S,sq⟩ := ZF.exists_cartesianProduct zf I w w
  obtain ⟨X,cube⟩ := ZF.exists_cartesianProduct zf I S w
  obtain ⟨Q,pow⟩ := ZF.exists_powerSet zf X
  have idw : M.CardinalLessOrEqual I w w := ZF.exists_inclusionInjection zf I fun _ h => h
  obtain ⟨f,hf⟩ := ZF.countable_product_l I zf hw (ZF.countable_product_l I zf hw idw idw sq) idw cube
  refine compose I zf (decode I z hc paint ?_) (ZF.power_injection_l I zf pow power hf)
  intro b hb
  obtain ⟨H,h⟩ := exists_history I zf hw (hc.mem hb) R
  exact code_exists I zf h (by_contra fun n => bad ⟨b,hb,H,h,n⟩) sq cube pow

end ErdosRado

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
