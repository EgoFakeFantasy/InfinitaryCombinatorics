import Formalizations.UniversalNull.ChainNatural

/-! The completed sampler frame, with a map from every old stage. -/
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

variable {κ : Type u} [Preorder κ]
    {b : Measure Bool} [IsProbabilityMeasure b] {a : Measure ℕ} [IsProbabilityMeasure a]
    {hb : ∀ i, 0 < b {i}} {ha : ∀ i, 0 < a {i}}
    {Y : κ → Type u} [∀ j, CompleteBooleanAlgebra (Y j)]
    {A U : κ → ∀ F : Type, [PinSet F] → Type u}
    [∀ j F [PinSet F], CompleteBooleanAlgebra (A j F)]
    [∀ j F [PinSet F], CompleteBooleanAlgebra (U j F)]
variable {S : ∀ j, SamplerFrame b a hb ha (Y j) (A j) (U j)}
    {D : ∀ j, SamplerData (S j)} (P : SamplerChain S D)
variable [IsDirectedOrder κ]

set_option maxHeartbeats 1200000 in
def SamplerChain.frame : SamplerFrame b a hb ha P.endY P.endA P.endU where
  baseAct := P.yAct.act
  act F _ := (P.aAct F).act
  ground F _ := (P.ground F).induced
  position f := (P.position f).induced
  row f := P.row f
  pinned F _ := P.pinned F
  sample I _ := P.sample I
  read F J _ _ := P.read F J
  compress := P.yAct.compress _ (fun i => (S i).compress)
  compressed F _ := (P.aAct F).compress _ (fun i => (S i).compressed F)
  ground_inj F _ := (P.ground F).induced_inj
  position_inj f := (P.position f).induced_inj
  pinned_inj F _ := (P.pin_exists F).choose_spec.1
  sample_inj I _ := (P.sample_exists I).choose_spec.1
  read_inj F J _ _ := (P.read_exists F J).choose_spec.1
  ground_act F _ := P.yAct.natural (P.aAct F) (P.ground F) (fun i => (S i).ground_act F)
  position_act {F G} _ _ f := (P.aAct F).natural (P.aAct G) (P.position f)
    (fun i => (S i).position_act f)
  pos_id _ _ := P.end_pos_id
  pos_comp f g := P.end_pos_comp f g
  pos_ground f := P.end_ground f
  pos_pin f x := ((P.row_exists f).choose_spec x).symm
  pin_fix F _ := (P.pin_exists F).choose_spec.2.2
  sample_fix I _ := (P.sample_exists I).choose_spec.2.2
  read_fix F J _ _ := (P.read_exists F J).choose_spec.2.2
  pin _ _ _ _ := P.end_pin
  extra _ _ _ _ := P.end_extra
  pick f := P.end_pick f
  natural f d := P.end_natural f d

def SamplerChain.into (i : κ) : FrameArrow (S i) P.frame where
  y := P.yChain.into i
  pos F _ := (P.aChain F).into i
  u I _ := (P.uChain I).into i
  base_inj := P.yChain.into_inj i
  pos_inj F _ := (P.aChain F).into_inj i
  base_act := P.yAct.dense.comm i
  pos_act F _ := (P.aAct F).dense.comm i
  ground F _ z := (P.ground_old F i z).symm
  position f z := (P.pos_old f i z).symm
  pin F _ z := (P.pin_old F i z).symm
  sampling I _ z := (P.sample_old I i z).symm
  reading F J _ _ z := (P.read_old F J i z).symm

theorem SamplerChain.end_nested (F : Type) [PinSet F] (i j : κ) (h : i ≤ j) :
    range ((P.uChain F).into i) ⊆ range ((P.uChain F).into j) := by
  rintro _ ⟨v,rfl⟩
  exact ⟨_,(P.uChain F).into_old h v⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
