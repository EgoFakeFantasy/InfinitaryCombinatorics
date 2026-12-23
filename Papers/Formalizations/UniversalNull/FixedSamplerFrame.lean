import Formalizations.UniversalNull.CrossColumn
import Formalizations.UniversalNull.ProductFixedInputs

/-! Adjoin a common fixed full random point to all finite positions and
the ground. Every reading square is a commuting square of complete maps. -/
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

variable {Γ : Type} [MeasurableSpace Γ] [MeasurableSpace.CountablyGenerated Γ]
    (γ : Measure Γ) [IsProbabilityMeasure γ]

abbrev withInput (A : ∀ F : Type, [PinSet F] → Type u)
    [∀ F [PinSet F], CompleteBooleanAlgebra (A F)] (F : Type) [PinSet F] :=
  Extension γ (A F)

set_option maxHeartbeats 1250000 in
def SamplerFrame.addFixed :
    SamplerFrame b a hb ha (Extension γ Y) (withInput γ A) (withInput γ U) where
  baseAct := S.baseAct.append (fixedMotion Move γ)
  act F _ := (S.act F).append (fixedMotion Move γ)
  ground F _ := rebase γ (S.ground F)
  position f := rebase γ (S.position f)
  row f := rebase γ (S.row f)
  pinned F _ := rebase γ (S.pinned F)
  sample I _ := crossColumn γ (S.sample I)
  read F J _ _ := crossColumn γ (S.read F J)
  compress := compression_fixed _ _ S.compress _
  compressed F _ := compression_fixed _ _ (S.compressed F) _
  ground_inj F _ := rebase_inj γ _ (S.ground_inj F)
  position_inj f := rebase_inj γ _ (S.position_inj f)
  pinned_inj F _ := rebase_inj γ _ (S.pinned_inj F)
  sample_inj I _ := cross_inj γ _ (S.sample_inj I)
  read_inj F J _ _ := cross_inj γ _ (S.read_inj F J)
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
  pos_pin {F G} _ _ f x := by
    have e : (S.position f).comp (S.pinned F) = (S.pinned G).comp (S.row f) :=
      CompleteLatticeHom.ext (S.pos_pin f)
    rw [rebase_comp,rebase_comp,e]
  pin_fix F _ v := rebase_fixed γ (S.act F).map (S.pinned F) (S.pin_fix F) v
  sample_fix I _ := cross_motion γ (S.sample I) S.baseAct _ (S.sample_fix I)
  read_fix F J _ _ := cross_motion γ (S.read F J) (S.act F) _ (S.read_fix F J)
  pin F J _ _ := cross_pin γ _ _ _ (S.pin F J)
  extra F J _ _ := cross_lift γ _ _ _ _ (S.extra F J)
  pick {I J} _ _ d y := by
    have e : (S.sample J).comp (S.row d) =
        (pickInputs b a d Y).comp (S.sample I) := CompleteLatticeHom.ext fun x => (S.pick d x).symm
    rw [cross_eq,cross_eq,rebase_comp,e]
    exact (common_rekey _ _ _ y).symm
  natural f d x := cross_inputs γ _ _ _ _ _ _ (S.natural f d) x

def SamplerFrame.fixedArrow : FrameArrow S (S.addFixed γ) where
  y := extend γ Y
  pos F _ := extend γ (A F)
  u I _ := extend γ (U I)
  base_inj := extend_inj γ
  pos_inj _ _ := extend_inj γ
  base_act _ _ := rfl
  pos_act _ _ _ _ := rfl
  ground _ _ _ := rfl
  position _ _ := rfl
  pin _ _ _ := rfl
  sampling _ _ _ := (cross_old _ _ _).symm
  reading _ _ _ _ _ := (cross_old _ _ _).symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
