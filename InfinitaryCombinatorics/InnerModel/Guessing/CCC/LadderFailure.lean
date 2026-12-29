import InfinitaryCombinatorics.InnerModel.Guessing.CCC.LocalForce
import InfinitaryCombinatorics.InnerModel.Guessing.Ladders

/-!
# Forcing ¬Pr from a ground obstruction to G

The small-continuum bound belongs to the ground model. The extension
may have new reals. No meeting assumption is required when failure of
G is known directly, in particular from a strong AD ladder system.
-/
noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing.CCC
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate ForcesBothFromNotG / forcesBothFromNotG_m () in M using I :=
  ⟪∀ w χ μ ν d, Parameters(w,χ,μ,ν,d) → ¬ ObjectG(w,ν,μ) → ForcesBothAt(w,χ,μ,ν,d)⟫

set_predicate ForcesLadderFailure / forcesLadderFailure_m () in M using I :=
  ⟪∀ w χ μ ν d, Parameters(w,χ,μ,ν,d) → SmallContinuum(w,μ) →
    ObjectLadders(w,ν,μ) → ForcesBothAt(w,χ,μ,ν,d)⟫

end

def forcesBothFromNotG : Sentence := ⟨forcesBothFromNotG_m,forcesBothFromNotG_m_freeClosed⟩

def forcesLadderFailure : Sentence :=
  ⟨forcesLadderFailure_m,forcesLadderFailure_m_freeClosed⟩

theoremₛ forcesBothFromNotG_iff (Z : M.Models ZF) :
    M.SatisfiesSentence forcesBothFromNotG ↔ ForcesBothFromNotG (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed forcesBothFromNotG f).symm.trans
    (forcesBothFromNotG_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0,f⟩ : Env M 0))

theoremₛ forcesLadderFailure_iff (Z : M.Models ZF) :
    M.SatisfiesSentence forcesLadderFailure ↔
      ForcesLadderFailure (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed forcesLadderFailure f).symm.trans
    (forcesLadderFailure_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0,f⟩ : Env M 0))

theoremₛ forces_both_from_not_g_derives : Derives ZFC forcesBothFromNotG := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  apply (forcesBothFromNotG_iff (ZFC.models_zf_l C)).mpr
  exact fun _ _ _ _ _ params bad => forces_both_of_not_g C params bad

theoremₛ forces_ladder_failure_derives : Derives ZFC forcesLadderFailure := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  apply (forcesLadderFailure_iff (ZFC.models_zf_l C)).mpr
  intro w χ μ ν d params small ad
  apply forces_both_of_not_g C params
  obtain ⟨hw,wc,cc,next,_,_⟩ := params
  have ci := subset_le C (cc.1.transitive w wc)
  have reg := ZFC.hartogs_regular_l _ C hw ⟨cc,ci⟩ next
  have wm := (next.2 w (hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l C)))).mpr ci
  exact ladders_not_g C hw wm reg small ad

end InfinitaryCombinatorics.DoddJensen.Guessing.CCC
