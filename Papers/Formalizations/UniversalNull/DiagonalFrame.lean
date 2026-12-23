import Formalizations.UniversalNull.FixedSamplerFrame
import Formalizations.UniversalNull.DiagonalReadings

/-! The new ground is the old full one-input extension. Its group
action moves the new input together with the previous ground. -/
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
variable {b : Measure Bool} [IsProbabilityMeasure b] {a : Measure ℕ} [IsProbabilityMeasure a]
    {hb : ∀ i, 0 < b {i}} {ha : ∀ i, 0 < a {i}}
    {Y : Type u} [CompleteBooleanAlgebra Y]
    {A U : ∀ F : Type, [PinSet F] → Type u}
    [∀ F [PinSet F], CompleteBooleanAlgebra (A F)]
    [∀ F [PinSet F], CompleteBooleanAlgebra (U F)]
variable (S : SamplerFrame b a hb ha Y A U)


abbrev withHead (U : ∀ F : Type, [PinSet F] → Type u) (I : Type) [PinSet I] :=
  U (Unit ⊕ I)

set_option maxHeartbeats 1600000 in
def SamplerFrame.addDiagonal :
    SamplerFrame b a hb ha (Extension (inputs b a Unit) Y)
      (withInput (inputs b a Unit) A) (withHead U) where
  baseAct := S.baseAct.append (tupleMotion b a hb ha Unit)
  act F _ := (S.act F).append (tupleMotion b a hb ha Unit)
  ground F _ := rebase _ (S.ground F)
  position f := rebase _ (S.position f)
  row f := S.row (shiftRow Unit f)
  pinned F _ := S.diagPin F
  sample I _ := S.diagSample I
  read F J _ _ := S.diagRead F J
  compress := unit_compress b a hb ha _ S.compress
  compressed F _ := unit_compress b a hb ha _ (S.compressed F)
  ground_inj F _ := rebase_inj _ _ (S.ground_inj F)
  position_inj f := rebase_inj _ _ (S.position_inj f)
  pinned_inj F _ := (S.read_inj F Unit).comp (S.row_inj _)
  sample_inj I _ := (splitIso b a Unit I Y).injective.comp (S.sample_inj _)
  read_inj F J _ _ := (splitIso b a Unit J (A F)).injective.comp
    ((S.read_inj F _).comp (S.row_inj _))
  ground_act F _ := append_natural _ _ _ _ (S.ground_act F)
  position_act f := append_natural _ _ _ _ (S.position_act f)
  pos_id F _ x := by
    have e : S.position (Function.Embedding.refl F) = CompleteLatticeHom.id (A F) :=
      CompleteLatticeHom.ext (S.pos_id F)
    rw [e,rebase_id]
  pos_comp f g := by
    rw [S.pos_comp]
    exact CompleteLatticeHom.ext fun v => (rebase_comp _ _ _ v).symm
  pos_ground {F G} _ _ f y := by
    have e : (S.position f).comp (S.ground F) = S.ground G :=
      CompleteLatticeHom.ext (S.pos_ground f)
    rw [rebase_comp,e]
  pos_pin f := S.diag_pin_map f
  pin_fix F _ := S.diag_pin_fixed F
  sample_fix I _ := split_fixed b a hb ha Unit I S.baseAct (S.sample _) (S.sample_fix _)
  read_fix F J _ _ := S.diag_read_fixed F J
  pin F J _ _ := S.diag_pin J
  extra F J _ _ := S.diag_extra F
  pick d := S.diag_pick d
  natural f d := S.diag_natural f d

def SamplerFrame.diagArrow : FrameArrow S S.addDiagonal where
  y := extend _ Y
  pos F _ := extend _ (A F)
  u I _ := S.row (inRight Unit I)
  base_inj := extend_inj _
  pos_inj _ _ := extend_inj _
  base_act _ _ := rfl
  pos_act _ _ _ _ := rfl
  ground _ _ _ := rfl
  position _ _ := rfl
  pin _ _ _ := S.diag_old_pin _
  sampling I _ x := by
    change _ = S.diagSample I _
    rw [diagSample,CompleteLatticeHom.comp_apply,← S.pick,split_extra]
  reading _ _ _ _ _ := S.diag_old_read _

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
