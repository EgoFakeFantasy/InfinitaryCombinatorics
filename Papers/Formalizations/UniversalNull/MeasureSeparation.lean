import Formalizations.UniversalNull.AllProbabilities
import Formalizations.UniversalNull.Endgame

/-! State the final separation with quantification over all atomless laws
visible in the ideal. The two versions use the same sets and cardinals. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.Forcing.Boolean
open InfinitaryCombinatorics.CountableSupport.Values
section
universe u
variable {M : Structure.{u}} (J : kpair_convention_l.Interpretation M)
set_predicate MeasureBreak_d / measureBreak_m (w P F) in M using J :=
  ⟪(∀ X ∈ F, Laws.outerZero_sat_l(w,P,X)) ∧
    ∃ U, Formula.satisfies_isUnion_iff(U,F) ∧ ¬ Laws.outerZero_sat_l(w,P,U)⟫
set_predicate MeasureCover_d / measureCover_m (w P F) in M using J :=
  ⟪(∀ X ∈ F, Laws.outerZero_sat_l(w,P,X)) ∧ ∀ x ∈ P, ∃ X ∈ F, x ∈ X⟫
set_predicate MeasureAdd_d / measureAdd_m (w P k) in M using J :=
  ⟪Formula.satisfies_isCardinal_iff(k) ∧
    (∃ F, Formula.satisfies_cardinalLessOrEqual_iff(F,k) ∧ MeasureBreak_d(w,P,F)) ∧
    ∀ i ∈ k, ∀ F, Formula.satisfies_cardinalLessOrEqual_iff(F,i) → ¬ MeasureBreak_d(w,P,F)⟫
set_predicate MeasureCov_d / measureCov_m (w P c) in M using J :=
  ⟪Formula.satisfies_isCardinal_iff(c) ∧
    (∃ F, Formula.satisfies_cardinalLessOrEqual_iff(F,c) ∧ MeasureCover_d(w,P,F)) ∧
    ∀ i ∈ c, ∀ F, Formula.satisfies_cardinalLessOrEqual_iff(F,i) → ¬ MeasureCover_d(w,P,F)⟫
end

variable {M : Structure.{1}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "card" => M.CardinalLessOrEqual pairs

open Laws
variable {w P F a k c : M.Domain}

section
variable (J : kpair_convention_l.Interpretation M)
set_predicate MeasureSeparation_d / measureSeparation_m () bound in M using J :=
  ⟪∃ w P a k c, window_sat_l(w,P,a,k,c) ∧ CantorMass.add_sat_l(w,P,a) ∧
    MeasureAdd_d(w,P,k) ∧ CantorMass.non_sat_l(w,P,k) ∧ MeasureCov_d(w,P,c) ∧ a ∈ k ∧ k ∈ c ∧
    CantorMass.cof_sat_l(w,P,c) ∧ domAt_sat_l(w,c)⟫
end

variable (eq : ∀ X, Universal_d pairs w P X ↔ OuterZero_d pairs w P X)
include eq in
theoremₛ measure_break : Break_d pairs w P F ↔ MeasureBreak_d pairs w P F := by
  constructor
  · rintro ⟨all,U,un,out⟩
    exact ⟨fun X h => (eq X).mp (all X h),U,un,fun h => out ((eq U).mpr h)⟩
  rintro ⟨all,U,un,out⟩
  exact ⟨fun X h => (eq X).mpr (all X h),U,un,fun h => out ((eq U).mp h)⟩

include eq in
theoremₛ measure_cover : Cover_d pairs w P F ↔ MeasureCover_d pairs w P F :=
  ⟨fun h => ⟨fun X x => (eq X).mp (h.1 X x),h.2⟩,
    fun h => ⟨fun X x => (eq X).mpr (h.1 X x),h.2⟩⟩

theoremₛ measure_separation (h : Separation_d pairs) : MeasureSeparation_d pairs := by
  obtain ⟨w,P,a,k,c,win,⟨ad,⟨kc,⟨F,fk,fb⟩,min⟩,non,⟨cc,⟨G,gc,gs⟩,low⟩,ak,kc'⟩,rest⟩ := h
  obtain ⟨_,_,_,_,eq⟩ := all_probabilities Z w P win.1 win.2.1
  exact ⟨w,P,a,k,c,win,ad,⟨kc,⟨F,fk,(measure_break Z eq).mp fb⟩,
    fun i hi H s b => min i hi H s ((measure_break Z eq).mpr b)⟩,non,
    ⟨cc,⟨G,gc,(measure_cover Z eq).mp gs⟩,
      fun i hi H s b => low i hi H s ((measure_cover Z eq).mpr b)⟩,ak,kc',rest⟩

def measureSeparation : Sentence := ⟨measureSeparation_m,measureSeparation_m_freeClosed⟩
def measureEndgameStep : Sentence :=
  ⟨forcingStep_m endgame measureSeparation,forcingStep_m_freeClosed _ _⟩

theoremₛ derives_measureEndgameStep : Derives ZFC measureEndgameStep := by
  apply lift_calculation endgame measureSeparation
  intro N z η h
  exact (measureSeparation_sat_l (pairing z) z.1 η).mpr (measure_separation z
    (calculate z (endgame_tests z ((endgame_sat_l (pairing z) z.1 η).mp h))))

theoremₛ measure_consistency (h : Consistent (Values.withSentence separation)) :
    Consistent (Values.withSentence measureSeparation) := by
  obtain_dep ⟨N,n,_⟩ := DiagramCodes.ground_of_consistency h
  have z : N.Models ZFC := ⟨n.1,fun s hs => n.2 s (.inl hs)⟩
  have result : N.Models (Values.withSentence measureSeparation) := by
    refine ⟨n.1,fun s hs => ?_⟩
    rcases hs with ax | rfl
    · exact z.2 s ax
    have sat := n.2 separation (.inr rfl)
    rw [Structure.satisfiesSentence_iff] at sat ⊢
    exact fun f => Iteration.read_small (a := separation) (b := measureSeparation)
      (c := separation) (fun z η h => ⟨(measureSeparation_sat_l (pairing z) z.1 η).mpr
        (measure_separation z ((separation_sat_l (pairing z) z.1 η).mp h)),h⟩)
        z ⟨Fin.elim0,f⟩ (sat f)
  exact FirstOrderSemantics.consistent_l result

end InfinitaryCombinatorics.Formalizations.UniversalNull
