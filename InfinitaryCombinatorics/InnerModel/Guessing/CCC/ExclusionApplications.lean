import InfinitaryCombinatorics.InnerModel.Guessing.CCC.NativeExclusions
import InfinitaryCombinatorics.PCF.CCCLinked
import InfinitaryCombinatorics.Forcing.Random
import YesMetaZFC.Model.Forcing.Truth.ClosedTruth

/-!
# Joint exclusions for Boolean and random forcing

A single presentation handles every positive condition and predecessor.
The truth theorem takes a generic filter as an argument. No existence
of such a filter over the full graph universe is used.
-/
noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing.CCC
open Set Cardinal ShelahGuessing MeasureTheory
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Constructible.Universe
open Ordinal PcfProject
universe u
variable {P : Type u} [Preorder P]

section
variable {B : V.{u}.Domain} {a : Presents P B} {p : P} {χ d : Cardinal.{u}}
variable {U : V.{u}.Domain → Prop}

/-- Read the whole forced conjunction at the images of the five ground
ordinals under a single check embedding. -/
theorem ForcesJoint.truth (h : ForcesJoint a p χ d)
    (g : Generic_d V B (relation a) B U) (hp : U (a.code p)) :
    ∃ j : Ground V (extension_l V zf B (relation a) B U),
      (∀ t s, Check_d V (a.code p) t s → Qval_d V B (relation a) B U s (j.val t)) ∧
      Exclusions (ZFC.models_zf_l (preserves_zfc_l (order a) sg_project_zfc g))
        (j.val (ordinals.val (ℵ₀ : Cardinal.{u}).ord)) (j.val (ordinals.val χ.ord))
        (j.val (ordinals.val (Order.succ χ).ord)) (j.val (ordinals.val (ℵ₁ : Cardinal.{u}).ord))
        (j.val (ordinals.val d.ord)) := by
  obtain ⟨x,c,m,n,e,ck,force⟩ := h
  obtain ⟨j,check,_⟩ := check_ground (order a) sg_project_zfc g hp
  let ρ : Env V 5 := ⟨fun i => [x,c,m,n,e].get i,fun _ => B⟩
  let ξ : Env (extension_l V zf B (relation a) B U) 5 :=
    ⟨fun i => j.val ([ordinals.val (ℵ₀ : Cardinal.{u}).ord,ordinals.val χ.ord,
      ordinals.val (Order.succ χ).ord,ordinals.val (ℵ₁ : Cardinal.{u}).ord,
      ordinals.val d.ord].get i),fun _ => j.val B⟩
  have values : ∀ i, Qval_d V B (relation a) B U (ρ.bound i) (ξ.bound i) :=
    Fin.cases (check _ _ ck.1) (Fin.cases (check _ _ ck.2.1)
      (Fin.cases (check _ _ ck.2.2.1) (Fin.cases (check _ _ ck.2.2.2.1)
        (Fin.cases (check _ _ ck.2.2.2.2) (fun i => Fin.elim0 i)))))
  have sat := (forcing_closed_truth_l zf (order a) g exclusions_m exclusions_m_freeClosed
    ρ ξ values).mp ⟨a.code p,hp,force⟩
  exact ⟨j,check,(exclusions_sat_l _ ξ).mp sat⟩

theorem ForcesJoint.inner_measurable (h : ForcesJoint a p χ d)
    (g : Generic_d V B (relation a) B U) (hp : U (a.code p)) (hc : ℵ₁ < χ) :
    (extension_l V zf B (relation a) B U).SatisfiesSentence innerMeasurable := by
  obtain ⟨j,_,joint⟩ := h.truth g hp
  exact joint.2.2 (j.mem.mpr (ordinals.into (ord_lt_ord.mpr hc)))

end

/-- The countable instance suffices for the joint formula. Under
pp-SSH the same condition also forces the all-width inclusion law. -/
def JointPreservation (P : Type u) [Preorder P] : Prop :=
  ∃ a : Presents P (ordinals.val (#P).ord),
    (PCF.CountableCoverFormula.{u} → ∀ p, ∀ χ : Cardinal.{u}, ℵ₁ ≤ χ →
      ¬ Pr (Order.succ χ) ℵ₁ → ForcesJoint a p χ χ.ord.cof) ∧
    (PCF.ShelahStrong.{u} → ∀ p, ForcesSSH a p ∧
      ∀ χ : Cardinal.{u}, ℵ₁ ≤ χ → ¬ Pr (Order.succ χ) ℵ₁ → ForcesJoint a p χ χ.ord.cof)

theorem ccc_joint_preservation (h : InfinitaryCombinatorics.Forcing.CCC P) :
    JointPreservation P := by
  obtain ⟨a⟩ := Presents.exists_ordinal P
  exact ⟨a,fun cov p _ => forces_joint_of_countable a p h cov,
    fun ssh p => ⟨forces_ssh_of_ssh a p h ssh,fun _ => forces_joint_of_ssh a p h ssh⟩⟩

theorem boolean_joint_preservation {A : Type u} [CompleteBooleanAlgebra A]
    (h : InfinitaryCombinatorics.Forcing.ChainCondition ℵ₁ A) :
    JointPreservation {b : A // b ≠ ⊥} :=
  ccc_joint_preservation (PCF.positive_ccc fun S pos anti =>
    le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp (h S pos anti)))

theorem random_joint_preservation {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] : JointPreservation (InfinitaryCombinatorics.Forcing.Random.Poset μ) :=
  ccc_joint_preservation (InfinitaryCombinatorics.Forcing.Random.ccc μ)

end InfinitaryCombinatorics.DoddJensen.Guessing.CCC
