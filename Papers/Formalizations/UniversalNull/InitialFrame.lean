import Formalizations.UniversalNull.SamplerFrame
import Formalizations.UniversalNull.MountedReadings

/-! Assemble the same equivariant forest and the same choice of readings
for all pairs of finite index sets. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

open MassOp

abbrev mounts (Z : Type u) [TopologicalSpace Z] (F : Type) [PinSet F] := MountBA Z F
abbrev rows (Z : Type u) [TopologicalSpace Z] (F : Type) [PinSet F] := RowBA Z F

variable [Nonempty Z] [CompactSpace Z]
variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

variable (e : ForestBA Z ≃o events (residual (World Z)))
    (rep : ∀ p, e (cone p) = opens p)
    (α : Dynamics (ForestBA Z))
    (act : ∀ g p, α.map g (cone p) = cone (moveOpen g p))
    (comp : Compresses (law b a) α)


def forestJ (I : Type) [Fintype I] :=
  (initial_sampling b a hb ha e rep α act I).choose

theorem forestJ_spec (I : Type) [Fintype I] :
    Sampling b a hb ha e α (forestJ b a hb ha e rep α act I) :=
  (initial_sampling b a hb ha e rep α act I).choose_spec

def forestV (F J : Type) [Fintype F] [Fintype J] :=
  (initial_reading b a hb ha (forestJ_spec b a hb ha e rep α act J) comp F).exists.choose

theorem forestV_spec (F J : Type) [Fintype F] [Fintype J] :
    ReadsOn b a hb ha α (forestJ b a hb ha e rep α act J)
      (forestV b a hb ha e rep α act comp F J) :=
  (initial_reading b a hb ha (forestJ_spec b a hb ha e rep α act J) comp F).exists.choose_spec

set_option maxHeartbeats 800000 in
def initialFrame : SamplerFrame b a hb ha (ForestBA Z) (mounts Z) (rows Z) where
  baseAct := α
  act F _ := mountAct α F
  ground F _ := groundCol Z F
  position f := mountMap f
  row f := rowsMap f
  pinned F _ := labelCol Z F
  sample I _ := forestJ b a hb ha e rep α act I
  read F J _ _ := forestV b a hb ha e rep α act comp F J
  compress := comp
  compressed F _ := mount_compress α comp F
  ground_inj F _ := (mounted_free Z F).injL
  position_inj f := mount_inj f
  pinned_inj F _ := (mounted_free Z F).injR
  sample_inj I _ := (forestJ_spec b a hb ha e rep α act I).inj
  read_inj F J _ _ := (forestV_spec b a hb ha e rep α act comp F J).inj
  ground_act F _ := mount_ground_eq α
  position_act f := mount_equivariant α f
  pos_id F _ := mount_id
  pos_comp f g := mount_comp f g
  pos_ground f := mount_ground f
  pos_pin f := mount_label f
  pin_fix F _ := mount_fixed α act
  sample_fix I _ := (forestJ_spec b a hb ha e rep α act I).fixed
  read_fix F J _ _ := (forestV_spec b a hb ha e rep α act comp F J).fixed
  pin F J _ _ := (forestV_spec b a hb ha e rep α act comp F J).pin
  extra F J _ _ := (forestV_spec b a hb ha e rep α act comp F J).extra
  pick f := sample_pick b a hb ha (forestJ_spec b a hb ha e rep α act _)
    (forestJ_spec b a hb ha e rep α act _) f
  natural f d := reading_natural b a hb ha (forestJ_spec b a hb ha e rep α act _)
    (forestJ_spec b a hb ha e rep α act _) (forestV_spec b a hb ha e rep α act comp _ _)
    (forestV_spec b a hb ha e rep α act comp _ _) f d

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
