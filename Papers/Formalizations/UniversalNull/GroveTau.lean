import Formalizations.UniversalNull.TupleIdentity
import Formalizations.UniversalNull.InitialReverse
import Formalizations.UniversalNull.GroveReadings

/-! One reverse state per pinned tuple, simultaneous in the extra
tuple, the mask and the full completed event. -/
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

open MassOp

set_option maxHeartbeats 900000 in
theorem grove_tau (I : Type) [Fintype I] :
    ∃ θ : BoundedLatticeHom (pinnedGrove f I) (Extension (inputs b a I) (GroveBA f)),
      (∀ v, v ≠ ⊥ → ∃ g, θ ((groveAct f hi I).act.map g v) ≠ ⊥) ∧
      ∀ (D : NameIntegral (booleanState θ)) {J : Type} [Fintype J]
        {H : Set (J → Input)}, MeasurableSet H → ∀ x : TupleBA f (I ⊕ J),
      D.massOp.run (massAt (inputs b a J) H (groveRead f hi b a hb ha I J x)) =
        massAt (inputs b a J) H (splitTuple _ b a I J (groveJ f hi b a hb ha _ x)) := by
  obtain ⟨θ,l,r⟩ := relative_sampler (groveCol f hi I) (extend _ _) (groveJ f hi b a hb ha I)
    (groveJ_base f hi b a hb ha I)
  refine ⟨θ,relative_sampler_hit (groveCol f hi I) (extend _ _) (groveJ f hi b a hb ha I)
    (groveJ_base f hi b a hb ha I) (groveJ_inj f hi b a hb ha I) (Grove.motion f).act
    (groveAct f hi I).act (groveAct f hi I).left (groveAct f hi I).right
    (Grove.orbit f) θ l r,?_⟩
  intro D J _ H mH x
  refine tuple_identity f D (groveRead f hi b a hb ha I J).toBoundedLatticeHom
    ((splitTuple _ b a I J).comp (groveJ f hi b a hb ha _)) H mH ?_ x
  intro p q
  change D.massOp.run (massAt _ H (groveRead f hi b a hb ha I J ((p.concat q).val f))) =
    massAt _ H (splitTuple _ b a I J (groveJ f hi b a hb ha _ ((p.concat q).val f)))
  rw [eval_mass,← tuple_concat,inf_comm,InfHomClass.map_inf,groveRead_extra,groveRead_pin,
    InfHomClass.map_inf,← groveJ_pick,← groveJ_pick,InfHomClass.map_inf,split_prefix,split_extra,
    mass_cut,mass_cut,mass_lift _ mH,mass_lift _ mH,cut_pull _ _ l,r]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
