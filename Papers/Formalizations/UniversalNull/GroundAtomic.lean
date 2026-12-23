import Formalizations.UniversalNull.GroundRefinement

/-! Compute both directions of the internal equality recursion. Its
second matching clause reverses the arguments of the recursive call.
Structural induction on just the first tree keeps this orientation. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open InfinitaryCombinatorics.Forcing
open InfinitaryCombinatorics.Forcing.Boolean (Name Assignment)
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.SmallGraph YesMetaZFC.Model.Forcing.Internal
attribute [local implicit_reducible] sg_model FirstOrderSemantics.reduct
universe u

variable {B : Type u} [CompleteBooleanAlgebra B]

abbrev groundEq (r s t : SG_set.{u}) (B : Type u) [CompleteBooleanAlgebra B] :=
  Eq_force_d sg_structure (groundCarrier B) (groundOrder B) (groundLabel (⊥ : B)) r s t

theorem ground_match_iff (k : Bool) (x y : Name B) (p : B) (v : x.idx → y.idx → B)
    (ih : ∀ i j (r : B), r ≠ ⊥ →
      ((if k then groundEq (groundLabel r) (groundName (y.child j)) (groundName (x.child i)) B
       else groundEq (groundLabel r) (groundName (x.child i)) (groundName (y.child j)) B) ↔
        r ≤ v i j)) :
    Eq_match_d sg_structure k (groundCarrier B) (groundOrder B) (groundLabel (⊥ : B))
      (groundLabel p) (groundName x) (groundName y) ↔
    p ≤ ⨅ i, x.weight i ⇨ ⨆ j, y.weight j ⊓ v i j := by
  let F (i : x.idx) (r d : SG_set.{u}) :=
    if k then groundEq r d (groundName (x.child i)) B
    else groundEq r (groundName (x.child i)) d B
  have step (i : x.idx) :
      (∀ q, groundBelow q (p ⊓ x.weight i) → groundSearch q y (F i)) ↔
        p ⊓ x.weight i ≤ ⨆ j, y.weight j ⊓ v i j :=
    ground_search_dense (fun r hr j => ih i j r hr) _
  constructor
  · intro h
    refine le_iInf fun i => le_himp_iff.mpr ((step i).mp ?_)
    intro q l
    obtain ⟨a,rfl,ha,m⟩ := below_labeled l
    exact h _ _ ((groundName_entry x _ _).mpr ⟨i,rfl,rfl⟩) _
      (ground_below.mpr ⟨ha,m.trans inf_le_left⟩) (ground_entry.mpr (m.trans inf_le_right))
  intro h s b e q l m
  obtain ⟨i,rfl,rfl⟩ := (groundName_entry x s b).mp e
  obtain ⟨a,rfl,ha,kp⟩ := below_labeled (p := p) l
  exact (step i).mpr (le_himp_iff.mp (h.trans (iInf_le _ i))) _
    (ground_below.mpr ⟨ha,le_inf kp (ground_entry.mp m)⟩)

theorem ground_eq_iff (x y : Name B) (p : B) :
    groundEq (groundLabel p) (groundName x) (groundName y) B ↔
      p ≤ Name.eqv x y := by
  induction x generalizing p y with
  | mk I f w ih =>
    rw [groundEq,eq_force_unfold_l sg_structure (ZFC.models_zf_l sg_project_zfc)
      (groundName_valid _) (groundName_valid _),
      and_iff_right (show sg_structure.mem (groundLabel p) (groundCarrier B) from groundLabel_in p),
      Name.eqv_mk,le_inf_iff]
    exact and_congr
      (ground_match_iff false (.mk I f w) y p (fun i j => Name.eqv (f i) (y.child j))
        fun i j r _ => ih i (y.child j) r)
      (ground_match_iff true y (.mk I f w) p (fun j i => Name.eqv (f i) (y.child j))
        fun j i r _ => ih i (y.child j) r)

theorem ground_mem_iff (x y : Name B) (p : B) :
    Mem_force_d sg_structure (groundCarrier B) (groundOrder B) (groundLabel (⊥ : B))
      (groundLabel p) (groundName x) (groundName y) ↔ p ≤ Name.mem x y := by
  let F (r d : SG_set.{u}) := groundEq r (groundName x) d B
  exact (and_iff_right (groundLabel_in p)).trans
    (ground_search_dense (y := y) (F := F) (v := fun j => Name.eqv x (y.child j))
      (fun r _ j => ground_eq_iff x (y.child j) r) p)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
