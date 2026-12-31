import Formalizations.UniversalNull.GroveColumns
import Formalizations.UniversalNull.TupleAmalgam

/-! Read the pinned and moving positions in the random extension of
the actual relative product. This uses the full product fixed-input theorem. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open Relative
variable {R T : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra T]
    (f : CompleteLatticeHom R T)
variable (hi : Function.Injective f)

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})


variable (F J : Type) [Fintype F] [Fintype J]

theorem grove_reading :
    ∃ v : CompleteLatticeHom (TupleBA f (F ⊕ J)) (Extension (inputs b a J) (pinnedGrove f F)),
      Function.Injective v ∧
      (∀ x, v (tupleMap f (inLeft F J) x) = extend _ _ ((groveCol f hi F).right x)) ∧
      (∀ y, v (tupleMap f (inRight F J) y) =
        rebase _ (groveCol f hi F).left (groveJ f hi b a hb ha J y)) ∧
      ∀ x, x ∈ range v ↔ ∀ g,
        ((groveAct f hi F).act.append (tupleMotion b a hb ha J)).map g x = x := by
  obtain ⟨d⟩ := columns _ _ (tupleBase_inj f hi J) (tupleBase_inj f hi F)
  obtain ⟨e,l,r⟩ := tuple_product f d
  obtain ⟨u,h,k,t,fix⟩ := fixed_product_inputs (groveCol f hi F) (Grove.motion f).act d
    (groveAct f hi F).act b a hb ha (groveAct f hi F).left (groveAct f hi F).right
    (Grove.fixed f) (Grove.compress f b a hb ha) (groveJ f hi b a hb ha J)
    (groveJ_inj f hi b a hb ha J) (groveJ_fixed f hi b a hb ha J)
    (groveJ_base f hi b a hb ha J)
  refine ⟨u.comp (asComplete e.symm),h.comp e.symm.injective,?_,?_,?_⟩
  · intro x
    rw [CompleteLatticeHom.comp_apply,asComplete_apply,← r,OrderIso.symm_apply_apply,t]
  · intro y
    rw [CompleteLatticeHom.comp_apply,asComplete_apply,← l,OrderIso.symm_apply_apply,k]
  intro v
  rw [← fix]
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨e.symm x,rfl⟩
  rintro ⟨x,rfl⟩
  exact ⟨e x,by rw [CompleteLatticeHom.comp_apply,asComplete_apply,OrderIso.symm_apply_apply]⟩

def groveRead := (grove_reading f hi b a hb ha F J).choose

theorem groveRead_pin (x : TupleBA f F) :
    groveRead f hi b a hb ha F J (tupleMap f (inLeft F J) x) =
      extend _ _ ((groveCol f hi F).right x) :=
  (grove_reading f hi b a hb ha F J).choose_spec.2.1 x

theorem groveRead_extra (y : TupleBA f J) :
    groveRead f hi b a hb ha F J (tupleMap f (inRight F J) y) =
      rebase _ (groveCol f hi F).left (groveJ f hi b a hb ha J y) :=
  (grove_reading f hi b a hb ha F J).choose_spec.2.2.1 y

variable {F J} {G I : Type} [Fintype G] [Fintype I]

theorem tuple_left (d : F ↪ G) (e : I ↪ J) (x : TupleBA f F) :
    tupleMap f (d.sumMap e) (tupleMap f (inLeft F I) x) =
      tupleMap f (inLeft G J) (tupleMap f d x) := by
  rw [← CompleteLatticeHom.comp_apply,← tupleMap_comp,
    ← CompleteLatticeHom.comp_apply,← tupleMap_comp]
  rfl

theorem tuple_right (d : F ↪ G) (e : I ↪ J) (x : TupleBA f I) :
    tupleMap f (d.sumMap e) (tupleMap f (inRight F I) x) =
      tupleMap f (inRight G J) (tupleMap f e x) := by
  rw [← CompleteLatticeHom.comp_apply,← tupleMap_comp,
    ← CompleteLatticeHom.comp_apply,← tupleMap_comp]
  rfl

theorem groveRead_natural (d : F ↪ G) (e : I ↪ J) (x : TupleBA f (F ⊕ I)) :
    groveRead f hi b a hb ha G J (tupleMap f (d.sumMap e) x) =
      rebase _ (grovePos f hi d) (pickInputs b a e _ (groveRead f hi b a hb ha F I x)) := by
  refine DFunLike.congr_fun (tuple_ext f
    ((groveRead f hi b a hb ha G J).comp (tupleMap f (d.sumMap e)))
    ((rebase _ (grovePos f hi d)).comp ((pickInputs b a e _).comp
      (groveRead f hi b a hb ha F I))) ?_ ?_) x
  · intro y
    simp only [CompleteLatticeHom.comp_apply,tuple_left,groveRead_pin,pick_base,rebase_comm,
      grovePos_right]
  intro z
  simp only [CompleteLatticeHom.comp_apply,tuple_right,groveRead_extra,pick_lift,groveJ_pick,
    rebase_comp]
  have h : (grovePos f hi d).comp (groveCol f hi F).left = (groveCol f hi G).left :=
    CompleteLatticeHom.ext (grovePos_left f hi d)
  rw [h]


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
