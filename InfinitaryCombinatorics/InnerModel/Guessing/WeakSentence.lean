import InfinitaryCombinatorics.InnerModel.Guessing.WeakLists
import InfinitaryCombinatorics.InnerModel.Guessing.WeakCover

/-! # The two steps through W as closed object statements

No meeting family is assumed to build W from traces. Its role begins
only at the step from W to G. The hypothesis is local to χ.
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

set_predicate WeakLaw / weakLaw_m () in M using I :=
  ⟪∀ w χ μ ν, Formula.satisfies_isOmega_iff(w) → w ∈ χ →
    Formula.satisfies_isCardinal_iff(χ) → hartogs_sat_l(μ,χ) → hartogs_sat_l(ν,w) →
    ListLaw(χ,μ,ν) → ObjectW(w,ν,μ)⟫

set_predicate WeakLateLaw / weakLateLaw_m () in M using I :=
  ⟪∀ w χ μ ν, Formula.satisfies_isOmega_iff(w) → w ∈ χ →
    Formula.satisfies_isCardinal_iff(χ) → hartogs_sat_l(μ,χ) → hartogs_sat_l(ν,w) →
    LateLaw(χ,μ,ν) → ObjectW(w,ν,μ)⟫

set_predicate WeakWithMeeting / weakWithMeeting_m () in M using I :=
  ⟪∀ w χ μ ν, Formula.satisfies_isOmega_iff(w) → w ∈ χ →
    Formula.satisfies_isCardinal_iff(χ) → hartogs_sat_l(μ,χ) → hartogs_sat_l(ν,w) →
    HasMeeting(w,ν,χ) → ObjectW(w,ν,μ) → ObjectG(w,ν,μ) ∧ LocalPr(w,μ,ν)⟫

end

def weakLaw : Sentence := ⟨weakLaw_m,weakLaw_m_freeClosed⟩

theoremₛ weak_law_iff (Z : M.Models ZF) :
    M.SatisfiesSentence weakLaw ↔ WeakLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed weakLaw f).symm.trans
    (weakLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0,f⟩ : Env M 0))

def weakLateLaw : Sentence := ⟨weakLateLaw_m,weakLateLaw_m_freeClosed⟩

theoremₛ weak_late_law_iff (Z : M.Models ZF) :
    M.SatisfiesSentence weakLateLaw ↔ WeakLateLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed weakLateLaw f).symm.trans
    (weakLateLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0,f⟩ : Env M 0))

def weakWithMeeting : Sentence := ⟨weakWithMeeting_m,weakWithMeeting_m_freeClosed⟩

theoremₛ weak_with_meeting_iff (Z : M.Models ZF) :
    M.SatisfiesSentence weakWithMeeting ↔ WeakWithMeeting (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed weakWithMeeting f).symm.trans
    (weakWithMeeting_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0,f⟩ : Env M 0))

theoremₛ weak_law_derives : Derives ZFC weakLaw := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  exact (weak_law_iff (ZFC.models_zf_l C)).mpr
    (fun _ _ _ _ hw wc cc next one => w_of_lists C hw wc cc next one)

theoremₛ weak_late_law_derives : Derives ZFC weakLateLaw := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  exact (weak_late_law_iff (ZFC.models_zf_l C)).mpr
    (fun _ _ _ _ hw wc cc next one => w_of_late C hw wc cc next one)

theoremₛ weak_with_meeting_derives : Derives ZFC weakWithMeeting := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  apply (weak_with_meeting_iff (ZFC.models_zf_l C)).mpr
  intro w χ μ ν hw wc cc next one meet weak
  have g := g_of_w C hw wc cc next one meet weak
  exact ⟨g,pr_of_g C hw wc cc next one meet g⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
