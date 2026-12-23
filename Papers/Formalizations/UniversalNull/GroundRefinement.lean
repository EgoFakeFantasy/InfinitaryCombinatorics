import Formalizations.UniversalNull.GroundNames

/-! The internal search for a stronger positive condition is the
Boolean lower bound on a join. This applies to all entries of a name,
including repetitions and zero weights. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open InfinitaryCombinatorics.Forcing
open InfinitaryCombinatorics.Forcing.Boolean (Name Assignment)
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.SmallGraph YesMetaZFC.Model.Forcing.Internal
attribute [local implicit_reducible] sg_model FirstOrderSemantics.reduct
universe u

variable {B : Type u} [CompleteBooleanAlgebra B]

theorem ground_neg_iff {p a : B} :
    (∀ q : B, q ≠ ⊥ → q ≤ p → ¬ q ≤ a) ↔ p ≤ aᶜ := by
  rw [le_compl_iff_disjoint_right,disjoint_iff]
  exact ⟨fun h => Classical.byContradiction fun hp => h (p ⊓ a) hp inf_le_left inf_le_right,
    fun e _ h l r => h (bot_unique ((le_inf l r).trans_eq e))⟩

theorem ground_dense_iff {p a : B} :
    (∀ q : B, q ≠ ⊥ → q ≤ p → ∃ r : B, r ≠ ⊥ ∧ r ≤ q ∧ r ≤ a) ↔ p ≤ a := by
  constructor
  · intro h
    rw [← compl_compl a,← ground_neg_iff]
    intro q hq l k
    obtain ⟨r,hr,hrq,hra⟩ := h q hq l
    exact hr (bot_unique ((le_inf hra (hrq.trans k)).trans inf_compl_eq_bot.le))
  intro h q hq l
  exact ⟨q,hq,le_rfl,l.trans h⟩

def groundSearch (q : SG_set.{u}) (y : Name B) (F : SG_set.{u} → SG_set.{u} → Prop) :=
  ∃ r d c, Below_d sg_structure (groundCarrier B) (groundOrder B) (groundLabel (⊥ : B)) r q ∧
    Entry_d sg_structure d c (groundName y) ∧ Entry_d sg_structure r c (groundOrder B) ∧ F r d

theorem groundSearch_iff {y : Name B} {F : SG_set.{u} → SG_set.{u} → Prop} {v : y.idx → B}
    (f : ∀ r : B, r ≠ ⊥ → ∀ j, F (groundLabel r) (groundName (y.child j)) ↔ r ≤ v j)
    (q : B) :
    groundSearch (groundLabel q) y F ↔
      ∃ r : B, r ≠ ⊥ ∧ r ≤ q ∧ r ≤ ⨆ j, y.weight j ⊓ v j := by
  constructor
  · rintro ⟨z,d,c,l,e,m,k⟩
    obtain ⟨r,rfl,hr,rq⟩ := below_labeled (p := q) l
    obtain ⟨i,rfl,rfl⟩ := (groundName_entry y d c).mp e
    exact ⟨r,hr,rq,le_iSup_of_le i (le_inf (ground_entry.mp m) ((f r hr i).mp k))⟩
  rintro ⟨r,hr,rq,h⟩
  obtain ⟨j,hj⟩ := compatible_piece hr h
  let s := r ⊓ (y.weight j ⊓ v j)
  have ls : s ≤ q := inf_le_left.trans rq
  have a : s ≤ y.weight j := inf_le_right.trans inf_le_left
  have b : s ≤ v j := inf_le_right.trans inf_le_right
  exact ⟨groundLabel s,groundName (y.child j),groundLabel (y.weight j),
    ground_below.mpr ⟨hj,ls⟩,(groundName_entry y _ _).mpr ⟨j,rfl,rfl⟩,
    ground_entry.mpr a,(f s hj j).mpr b⟩

theorem ground_search_dense {y : Name B} {F : SG_set.{u} → SG_set.{u} → Prop}
    {v : y.idx → B}
    (f : ∀ r : B, r ≠ ⊥ → ∀ j, F (groundLabel r) (groundName (y.child j)) ↔ r ≤ v j)
    (p : B) :
    (∀ q, groundBelow q p → groundSearch q y F) ↔ p ≤ ⨆ j, y.weight j ⊓ v j := by
  rw [← ground_dense_iff]
  constructor
  · exact fun h q hq l => (groundSearch_iff f q).mp (h _ (ground_below.mpr ⟨hq,l⟩))
  intro h q l
  obtain ⟨b,rfl,hb,k⟩ := below_labeled l
  exact (groundSearch_iff f b).mpr (h b hb k)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
