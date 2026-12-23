import Formalizations.UniversalNull.GroveReadings

/-! The full frame at birth over any complete embedding. All finite
position systems use the same base and their actual relative products. -/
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


abbrev pinAlgs (I : Type) [PinSet I] := pinnedGrove f I

abbrev tupleAlgs (I : Type) [PinSet I] := TupleBA f I

scoped instance tupleAlgs_complete : ∀ I [PinSet I], CompleteBooleanAlgebra (tupleAlgs f I) :=
  fun I _ => catComplete (X := FibrePoint f I)

set_option maxHeartbeats 1000000 in
def groveFrame : SamplerFrame b a hb ha (GroveBA f) (pinAlgs f) (tupleAlgs f) where
  baseAct := (Grove.motion f).act
  act F _ := (groveAct f hi F).act
  ground F _ := (groveCol f hi F).left
  position d := grovePos f hi d
  row d := tupleMap f d
  pinned F _ := (groveCol f hi F).right
  sample I _ := groveJ f hi b a hb ha I
  read F J _ _ := groveRead f hi b a hb ha F J
  compress := Grove.compress f b a hb ha
  compressed F _ := compression_product _ (groveCol f hi F) (Grove.motion f).act
    (groveAct f hi F).act (fun g x => ((groveAct f hi F).left g x).symm)
    (groveAct f hi F).right (Grove.fixed f) (Grove.compress f b a hb ha)
  ground_inj F _ := (groveCol f hi F).injL
  position_inj d := carryR_inj _ _ _ (tupleMap_inj f hi d) (tupleMap_base f d)
  pinned_inj F _ := (groveCol f hi F).injR
  sample_inj I _ := groveJ_inj f hi b a hb ha I
  read_inj F J _ _ := (grove_reading f hi b a hb ha F J).choose_spec.1
  ground_act F _ := (groveAct f hi F).left
  position_act {F G} _ _ d := carryR_action _ _ _ (tupleMap_inj f hi d)
    (tupleMap_base f d) (groveAct f hi F) (groveAct f hi G)
  pos_id F _ := grovePos_self f hi
  pos_comp d e := grovePos_comp f hi d e
  pos_ground d := grovePos_left f hi d
  pos_pin d := grovePos_right f hi d
  pin_fix F _ := grovePos_fix f hi
  sample_fix I _ := groveJ_fixed f hi b a hb ha I
  read_fix F J _ _ := (grove_reading f hi b a hb ha F J).choose_spec.2.2.2
  pin F J _ _ := groveRead_pin f hi b a hb ha F J
  extra F J _ _ := groveRead_extra f hi b a hb ha F J
  pick d := groveJ_pick f hi b a hb ha d
  natural d e := groveRead_natural f hi b a hb ha d e

theorem groveFrame_fixed (x : GroveBA f) :
    x ∈ range (Grove.base f) ↔ ∀ g, (groveFrame f hi b a hb ha).baseAct.map g x = x :=
  Grove.fixed_iff f x

theorem groveFrame_prefix (r : R) :
    (groveFrame f hi b a hb ha).sample Unit (tupleSingle f (f r)) =
      extend _ _ (Grove.base f r) := by
  rw [tupleSingle_over]
  exact groveJ_base f hi b a hb ha Unit r

theorem groveFrame_pin (r : R) :
    (groveFrame f hi b a hb ha).pinned Unit (tupleSingle f (f r)) =
      (groveFrame f hi b a hb ha).ground Unit (Grove.base f r) := by
  rw [tupleSingle_over]
  exact ((groveCol f hi Unit).comm (Grove.base_inj f hi) r).symm


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
