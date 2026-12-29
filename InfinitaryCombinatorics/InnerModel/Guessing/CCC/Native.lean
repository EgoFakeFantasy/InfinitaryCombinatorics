import InfinitaryCombinatorics.InnerModel.Guessing.CCC.NativeOrder
import InfinitaryCombinatorics.InnerModel.Guessing.CCC.Sentence
import InfinitaryCombinatorics.InnerModel.Guessing.CCC.LadderFailure
import InfinitaryCombinatorics.InnerModel.Guessing.NativeLadders
import InfinitaryCombinatorics.InnerModel.Guessing.NativeGCH
import InfinitaryCombinatorics.InnerModel.Guessing.NativeSystems
import InfinitaryCombinatorics.InnerModel.Guessing.NativeGlobal

/-! # Applying the ccc derivations to a native forcing preorder

The conclusion is the internal forcing predicate at each actual
condition in a presentation of the given preorder. The names of ω,
χ, χ⁺, ω₁ and cf(χ) are all ground checks. No generic over the full
graph universe is assumed to exist.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing.CCC
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open Ordinal PcfProject YesMetaZFC.SetTheory.Ideal
open ShelahGuessing
open YesMetaZFC.Model.Forcing.Internal
variable {μ κ θ χ : Cardinal.{u}} {α : Ordinal.{u}}
variable {P : Type u} [Preorder P] {B : V.{u}.Domain}

theorem parameters_native_iff (hc : ℵ₁ ≤ χ) (d : Cardinal.{u}) :
    Parameters (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord) (ordinals.val χ.ord)
      (ordinals.val (Order.succ χ).ord) (ordinals.val (ℵ₁ : Cardinal.{u}).ord)
      (ordinals.val d.ord) ↔ χ.ord.cof = d := by
  constructor
  · rintro ⟨_,_,_,_,_,h⟩
    exact (ord_injective (ordinals.injective (cofinality_read h))).symm
  rintro rfl
  exact ⟨graph_omega,ordinals.into (ord_lt_ord.mpr (aleph_one_le_iff.mp hc)),
    ordinals.cardinal χ,hartogs χ,graph_one,graph_cf (aleph0_lt_aleph_one.le.trans hc)⟩

theorem target_native_iff (pr : Bool) (hc : ℵ₁ ≤ χ) (d : Cardinal.{u}) :
    Target (pairs zf) pr (ordinals.val (ℵ₀ : Cardinal.{u}).ord) (ordinals.val χ.ord)
      (ordinals.val (Order.succ χ).ord) (ordinals.val (ℵ₁ : Cardinal.{u}).ord)
      (ordinals.val d.ord) ↔
    χ.ord.cof = d ∧ (if pr then ¬ Pr (Order.succ χ) ℵ₁ else ¬ G χ) := by
  unfold Target
  rw [parameters_native_iff hc,localPr_iff,g_native_iff (aleph0_lt_aleph_one.le.trans hc)]

variable (a : Presents P B) (p : P)

/-- Every width of the inclusion formula, which reads as pp-SSH in
the full graph universe by `inclusion_ssh_iff`. -/
def ForcesSSH : Prop :=
  Forces_d V B (relation a) B inclusionLaw_m ⟨Fin.elim0,fun _ => B⟩ (a.code p)

/-- The value `false` selects failure of G and `true` selects failure
of Pr. The parameter d records the ground cofinality of χ. -/
def ForcesFailure (pr : Bool) (χ d : Cardinal.{u}) : Prop :=
  ∃ x c m n e, Checks (a.code p) (ordinals.val (ℵ₀ : Cardinal.{u}).ord) (ordinals.val χ.ord)
    (ordinals.val (Order.succ χ).ord) (ordinals.val (ℵ₁ : Cardinal.{u}).ord)
    (ordinals.val d.ord) x c m n e ∧
    Forces_d V B (relation a) B (target_m pr)
      ⟨fun i => [x,c,m,n,e].get i,fun _ => B⟩ (a.code p)

/-- Both forcing predicates evaluated with one tuple of five names.
The quantifier over the target is inside the quantifiers over names. -/
def ForcesBoth (χ d : Cardinal.{u}) : Prop :=
  ∃ x c m n e, Checks (a.code p) (ordinals.val (ℵ₀ : Cardinal.{u}).ord) (ordinals.val χ.ord)
    (ordinals.val (Order.succ χ).ord) (ordinals.val (ℵ₁ : Cardinal.{u}).ord)
    (ordinals.val d.ord) x c m n e ∧
    ∀ pr : Bool, Forces_d V B (relation a) B (target_m pr)
      ⟨fun i => [x,c,m,n,e].get i,fun _ => B⟩ (a.code p)

theorem ForcesBoth.single {a : Presents P B} {p : P} {χ d : Cardinal.{u}}
    (h : ForcesBoth a p χ d) (pr : Bool) : ForcesFailure a p pr χ d := by
  obtain ⟨x,c,m,n,e,ck,both⟩ := h
  exact ⟨x,c,m,n,e,ck,both pr⟩

/-- Only countably infinite sets occur in the covering sentence. -/
def ForcesCountableCover : Prop :=
  Forces_d V B (relation a) B countableLaw_m ⟨Fin.elim0,fun _ => B⟩ (a.code p)

variable (h : InfinitaryCombinatorics.Forcing.CCC P)
include h

theorem forces_ssh_of_ssh (ssh : PCF.ShelahStrong.{u}) : ForcesSSH a p := by
  have law := (implication_iff _ _).mp
    (FirstOrderSemantics.sound_l sg_project_zfc inclusion_preservation_derives)
    (inclusion_ssh_iff.mpr ssh)
  have force := (forcesCover_iff zf inclusion).mp law _ _ _ _
    ⟨graph_omega,(ccc_iff a).mpr h⟩ (order a) _ (a.point p) (positive a p)
  exact (forces_env_l zf.1 inclusionLaw_m inclusionLaw_m_freeClosed _ _
    (fun i => Fin.elim0 i) _).mp force

theorem forces_countable_of_countable (cov : PCF.CountableCoverFormula.{u}) :
    ForcesCountableCover a p := by
  have law := (implication_iff _ _).mp
    (FirstOrderSemantics.sound_l sg_project_zfc countable_preservation_derives)
    (countable_native_iff.mpr cov)
  have force := (forcesCover_iff zf countableFormula).mp law _ _ _ _
    ⟨graph_omega,(ccc_iff a).mpr h⟩ (order a) _ (a.point p) (positive a p)
  exact (forces_env_l zf.1 countableLaw_m countableLaw_m_freeClosed _ _
    (fun i => Fin.elim0 i) _).mp force

private theorem read_forces_at (pr : Bool)
    (law : ForcesAt (pairs zf) pr (ordinals.val (ℵ₀ : Cardinal.{u}).ord) (ordinals.val χ.ord)
      (ordinals.val (Order.succ χ).ord) (ordinals.val (ℵ₁ : Cardinal.{u}).ord)
      (ordinals.val χ.ord.cof.ord)) :
    ForcesFailure a p pr χ χ.ord.cof := by
  obtain ⟨x,c,m,n,e,ck,force⟩ := law _ _ _ (order a)
    ((ccc_iff a).mpr h) _ (a.point p) (positive a p)
  refine ⟨x,c,m,n,e,ck,?_⟩
  apply (forces_env_l zf.1 (target_m pr) (target_m_freeClosed pr) _ _ ?_ _).mp force
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (fun i => Fin.elim0 i)))))

private theorem forces_failure (pr : Bool) (hc : ℵ₁ ≤ χ)
    (law : V.{u}.SatisfiesSentence (forcesLocal pr))
    (bad : if pr then ¬ Pr (Order.succ χ) ℵ₁ else ¬ G χ) :
    ForcesFailure a p pr χ χ.ord.cof := by
  have params := (parameters_native_iff hc χ.ord.cof).mpr rfl
  have fail := (target_native_iff pr hc χ.ord.cof).mpr ⟨rfl,bad⟩
  exact read_forces_at a p h pr ((forcesLocal_iff zf pr).mp law _ _ _ _ _ params fail.2)

theorem forces_not_pr_of_meeting (hc : ℵ₁ ≤ χ) (meet : H ℵ₁ χ)
    (bad : ¬ Pr (Order.succ χ) ℵ₁) : ForcesFailure a p true χ χ.ord.cof := by
  have law := (forcesPrAt_iff zf).mp
    (FirstOrderSemantics.sound_l sg_project_zfc local_not_pr_preservation_derives)
  exact read_forces_at a p h true (law _ _ _ _ _ ((parameters_native_iff hc χ.ord.cof).mpr rfl)
    (hasMeeting_iff.mpr meet) (fun pr => bad (localPr_iff.mp pr)))

theorem forces_not_g (hc : ℵ₁ ≤ χ) (bad : ¬ G χ) :
    ForcesFailure a p false χ χ.ord.cof :=
  forces_failure a p h false hc
    (FirstOrderSemantics.sound_l sg_project_zfc not_g_preservation_derives) bad

private theorem read_both_at
    (law : ForcesBothAt (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord) (ordinals.val χ.ord)
      (ordinals.val (Order.succ χ).ord) (ordinals.val (ℵ₁ : Cardinal.{u}).ord)
      (ordinals.val χ.ord.cof.ord)) :
    ForcesBoth a p χ χ.ord.cof := by
  obtain ⟨x,c,m,n,e,ck,left,right⟩ := law _ _ _ (order a)
    ((ccc_iff a).mpr h) _ (a.point p) (positive a p)
  exact ⟨x,c,m,n,e,ck,(checked_both_iff zf _ _ _ _ _ _ _ _ _).mp ⟨left,right⟩⟩

/-- No meeting family is needed to start from failure of G. -/
theorem forces_both_from_not_g (hc : ℵ₁ ≤ χ) (bad : ¬ G χ) :
    ForcesBoth a p χ χ.ord.cof := by
  have law := (forcesBothFromNotG_iff zf).mp
    (FirstOrderSemantics.sound_l sg_project_zfc forces_both_from_not_g_derives)
  exact read_both_at a p h (law _ _ _ _ _ ((parameters_native_iff hc χ.ord.cof).mpr rfl)
    (fun g => bad ((g_native_iff (aleph0_lt_aleph_one.le.trans hc)).mp g)))

/-- The continuum bound is tested only in the ground universe. -/
theorem forces_both_from_ladders (hc : ℵ₁ ≤ χ)
    (small : 2 ^ (ℵ₀ : Cardinal.{u}) < Order.succ χ) (ad : StrongADLadders χ) :
    ForcesBoth a p χ χ.ord.cof := by
  have law := (forcesLadderFailure_iff zf).mp
    (FirstOrderSemantics.sound_l sg_project_zfc forces_ladder_failure_derives)
  exact read_both_at a p h (law _ _ _ _ _ ((parameters_native_iff hc χ.ord.cof).mpr rfl)
    (smallContinuum_iff.mpr small) ((ladders_native_iff (aleph0_lt_aleph_one.le.trans hc)).mpr ad))

theorem forces_not_pr_of_ssh (ssh : PCF.ShelahStrong.{u}) (hc : ℵ₁ ≤ χ)
    (bad : ¬ Pr (Order.succ χ) ℵ₁) : ForcesFailure a p true χ χ.ord.cof :=
  forces_failure a p h true hc ((implication_iff _ _).mp
    (FirstOrderSemantics.sound_l sg_project_zfc not_pr_preservation_derives)
    (inclusion_ssh_iff.mpr ssh)) bad

theorem forces_not_pr_of_countable (cov : PCF.CountableCoverFormula.{u}) (hc : ℵ₁ ≤ χ)
    (bad : ¬ Pr (Order.succ χ) ℵ₁) : ForcesFailure a p true χ χ.ord.cof :=
  forces_failure a p h true hc ((implication_iff _ _).mp
    (FirstOrderSemantics.sound_l sg_project_zfc countable_not_pr_preservation_derives)
    (countable_native_iff.mpr cov)) bad

end InfinitaryCombinatorics.DoddJensen.Guessing.CCC
