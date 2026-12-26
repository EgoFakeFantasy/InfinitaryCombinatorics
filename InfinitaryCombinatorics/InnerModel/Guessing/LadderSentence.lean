import InfinitaryCombinatorics.InnerModel.Guessing.Equivalence
import InfinitaryCombinatorics.InnerModel.Guessing.Avoidance
import InfinitaryCombinatorics.InnerModel.Guessing.GCH

/-! # Closed statements on the two arithmetic directions

The implications with separate bounds hold at regular uncountable μ.
For μ = χ⁺, the equivalence of G and Pr needs only the meeting family
at χ. Under GCH all three hypotheses follow in the same model.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Ideal
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate LadderDirections / ladderDirections_m () in M using I :=
  ⟪∀ w μ ν, Formula.satisfies_isOmega_iff(w) → w ∈ μ →
    Formula.satisfies_isRegularCardinal_iff(μ) → hartogs_sat_l(ν,w) →
    (SmallContinuum(w,μ) → ObjectLadders(w,ν,μ) → ¬ ObjectG(w,ν,μ)) ∧
    (CountablePowers(w,ν,μ) → ¬ ObjectG(w,ν,μ) → ObjectLadders(w,ν,μ))⟫

set_predicate GuessEquivalence / guessEquivalence_m () in M using I :=
  ⟪∀ w χ μ ν, Formula.satisfies_isOmega_iff(w) → w ∈ χ →
    Formula.satisfies_isCardinal_iff(χ) → hartogs_sat_l(μ,χ) → hartogs_sat_l(ν,w) →
    HasMeeting(w,ν,χ) → (ObjectG(w,ν,μ) ↔ LocalPr(w,μ,ν))⟫

set_predicate LadderEquivalence / ladderEquivalence_m () in M using I :=
  ⟪∀ w χ μ ν, Formula.satisfies_isOmega_iff(w) → w ∈ χ →
    Formula.satisfies_isCardinal_iff(χ) → hartogs_sat_l(μ,χ) → hartogs_sat_l(ν,w) →
    (¬ LocalPr(w,μ,ν) ↔ ObjectLadders(w,ν,μ))⟫

end

def ladderDirections : Sentence := ⟨ladderDirections_m,ladderDirections_m_freeClosed⟩
def guessEquivalence : Sentence := ⟨guessEquivalence_m,guessEquivalence_m_freeClosed⟩
def ladderEquivalence : Sentence := ⟨ladderEquivalence_m,ladderEquivalence_m_freeClosed⟩

theoremₛ ladder_directions_iff (Z : M.Models ZF) :
    M.SatisfiesSentence ladderDirections ↔ LadderDirections (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed ladderDirections f).symm.trans
    (ladderDirections_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0,f⟩ : Env M 0))

theoremₛ guess_equivalence_iff (Z : M.Models ZF) :
    M.SatisfiesSentence guessEquivalence ↔ GuessEquivalence (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed guessEquivalence f).symm.trans
    (guessEquivalence_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0,f⟩ : Env M 0))

theoremₛ ladder_equivalence_iff (Z : M.Models ZF) :
    M.SatisfiesSentence ladderEquivalence ↔ LadderEquivalence (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed ladderEquivalence f).symm.trans
    (ladderEquivalence_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0,f⟩ : Env M 0))

theoremₛ gch_iff (Z : M.Models ZF) :
    M.SatisfiesSentence (gch_sentence_l kpair_convention_l) ↔ GCH_d (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed (gch_sentence_l kpair_convention_l) f).symm.trans
    (gch_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0,f⟩ : Env M 0))

theoremₛ ladder_directions_derives : Derives ZFC ladderDirections := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  apply (ladder_directions_iff (ZFC.models_zf_l C)).mpr
  intro w μ ν hw wm reg _
  exact ⟨ladders_not_g C hw wm reg,ladders_of_not_g C hw wm reg⟩

theoremₛ guess_equivalence_derives : Derives ZFC guessEquivalence := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  exact (guess_equivalence_iff (ZFC.models_zf_l C)).mpr
    (fun _ _ _ _ hw wc cc next one => object_g_iff_pr C hw wc cc next one)

theoremₛ gch_meeting_derives :
    Derives ZFC (implication (gch_sentence_l kpair_convention_l) meeting) := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  rw [implication_iff,gch_iff (ZFC.models_zf_l C),meeting_iff (ZFC.models_zf_l C)]
  exact gch_meeting C

theoremₛ gch_ladders_derives :
    Derives ZFC (implication (gch_sentence_l kpair_convention_l) ladderEquivalence) := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  let Z := ZFC.models_zf_l C
  rw [implication_iff,ladder_equivalence_iff Z]
  intro gch w χ μ ν hw wc cc next one
  have h := (implication_iff _ _).mp (FirstOrderSemantics.sound_l C gch_meeting_derives) gch
  have meet := (meeting_iff Z).mp h w ν χ hw one ⟨cc,wc⟩
  have law := (guess_equivalence_iff Z).mp (FirstOrderSemantics.sound_l C guess_equivalence_derives)
  have iff' := law w χ μ ν hw wc cc next one meet
  have ci := subset_le C (cc.1.transitive w wc)
  have reg := ZFC.hartogs_regular_l _ C hw ⟨cc,ci⟩ next
  have wm := (next.2 w (hw.isOrdinal (ZF.modelsKP Z))).mpr ci
  have dir := (ladder_directions_iff Z).mp (FirstOrderSemantics.sound_l C ladder_directions_derives)
  obtain ⟨forward,backward⟩ := dir w μ ν hw wm reg one
  obtain ⟨cont,powers⟩ := gch_ladder_arithmetic C ((gch_iff Z).mp gch) hw wc cc next one
  exact ⟨fun no => backward powers (fun g => no (iff'.mp g)),
    fun ad pr => forward cont ad (iff'.mpr pr)⟩

theoremₛ ladder_equivalence_derives :
    Derives (ZFC_GCH kpair_convention_l) ladderEquivalence := by
  apply Jensen.of_models (.inl (.zf .extensionality))
  intro M h
  have C : M.Models ZFC := ⟨h.1,fun s z => h.2 s (.inl z)⟩
  exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l C gch_ladders_derives)
    (h.2 _ (.inr rfl))

end InfinitaryCombinatorics.DoddJensen.Guessing
