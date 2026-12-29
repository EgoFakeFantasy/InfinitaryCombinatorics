import InfinitaryCombinatorics.InnerModel.Guessing.CCC.ExclusionForce
import InfinitaryCombinatorics.InnerModel.Guessing.CCC.Native
import InfinitaryCombinatorics.InnerModel.Guessing.NativeWeak
import InfinitaryCombinatorics.InnerModel.Lists.WeakNative

/-!
# Reading the joint exclusion formula and forcing it on native preorders

The graph interpretation describes the five-place formula itself.
The preservation theorems below assert the internal forcing relation
for one row of five names at the specified condition.
-/
noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing.CCC
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
open Ordinal PcfProject YesMetaZFC.SetTheory.Ideal ShelahGuessing
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {χ : Cardinal.{u}} {P : Type u} [Preorder P] {B : V.{u}.Domain}

theorem exclusions_native_iff (hc : ℵ₁ ≤ χ) (d : Cardinal.{u}) :
    Exclusions zf (ordinals.val (ℵ₀ : Cardinal.{u}).ord) (ordinals.val χ.ord)
      (ordinals.val (Order.succ χ).ord) (ordinals.val (ℵ₁ : Cardinal.{u}).ord)
      (ordinals.val d.ord) ↔
    PCF.CountableCoverFormula.{u} ∧
      (χ.ord.cof = d ∧ H ℵ₁ χ ∧ ¬ Pr (Order.succ χ) ℵ₁ ∧ ¬ G χ ∧ ¬ W χ ∧
        ¬ LateLists χ ∧ ¬ (CoherentLists χ ∨ (χ.IsRegular ∧ ℵ₁ < χ)) ∧ ¬ WeakSquare χ ∧
        (ℵ₁ < χ → d < χ) ∧ (2 ^ (ℵ₀ : Cardinal.{u}) < Order.succ χ → StrongADLadders χ)) ∧
      (ℵ₁ < χ → HasInnerMeasurable.{u}) := by
  have inf := aleph0_lt_aleph_one.le.trans hc
  unfold Exclusions LocalExclusions
  rw [← countable_iff zf,countable_native_iff,parameters_native_iff hc,hasMeeting_iff,
    localPr_iff,g_native_iff inf,w_native_iff inf,lateLists_iff hc,listOrRegular_iff hc,
    weakAt_iff,smallContinuum_iff,ladders_native_iff inf,← hasInnerMeasurable_iff]
  simp only [ordinals.lt,ord_lt_ord]

variable (a : Presents P B) (p : P)

def ForcesJoint (χ d : Cardinal.{u}) : Prop :=
  ∃ x c m n e, Checks (a.code p) (ordinals.val (ℵ₀ : Cardinal.{u}).ord) (ordinals.val χ.ord)
    (ordinals.val (Order.succ χ).ord) (ordinals.val (ℵ₁ : Cardinal.{u}).ord)
    (ordinals.val d.ord) x c m n e ∧
    Forces_d V B (relation a) B exclusions_m
      ⟨fun i => [x,c,m,n,e].get i,fun _ => B⟩ (a.code p)

variable (h : InfinitaryCombinatorics.Forcing.CCC P)
include h

private theorem joint_of_sentence (law : V.{u}.SatisfiesSentence forcesExclusions)
    (hc : ℵ₁ ≤ χ) (bad : ¬ Pr (Order.succ χ) ℵ₁) : ForcesJoint a p χ χ.ord.cof := by
  have params := (parameters_native_iff hc χ.ord.cof).mpr rfl
  have atχ := (forcesExclusions_iff zf).mp law _ _ _ _ _ params
    (fun pr => bad (localPr_iff.mp pr))
  obtain ⟨x,c,m,n,e,ck,force⟩ := atχ _ _ _ (order a)
    ((ccc_iff a).mpr h) _ (a.point p) (positive a p)
  refine ⟨x,c,m,n,e,ck,?_⟩
  apply (forces_env_l zf.1 exclusions_m exclusions_m_freeClosed _ _ ?_ _).mp force
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (fun i => Fin.elim0 i)))))

theorem forces_joint_of_countable (law : PCF.CountableCoverFormula.{u}) (hc : ℵ₁ ≤ χ)
    (bad : ¬ Pr (Order.succ χ) ℵ₁) : ForcesJoint a p χ χ.ord.cof :=
  joint_of_sentence a p h ((implication_iff _ _).mp
    (FirstOrderSemantics.sound_l sg_project_zfc countable_exclusions_derives)
    (countable_native_iff.mpr law)) hc bad

theorem forces_joint_of_ssh (ssh : PCF.ShelahStrong.{u}) (hc : ℵ₁ ≤ χ)
    (bad : ¬ Pr (Order.succ χ) ℵ₁) : ForcesJoint a p χ χ.ord.cof :=
  joint_of_sentence a p h ((implication_iff _ _).mp
    (FirstOrderSemantics.sound_l sg_project_zfc inclusion_exclusions_derives)
    (inclusion_ssh_iff.mpr ssh)) hc bad

end InfinitaryCombinatorics.DoddJensen.Guessing.CCC
