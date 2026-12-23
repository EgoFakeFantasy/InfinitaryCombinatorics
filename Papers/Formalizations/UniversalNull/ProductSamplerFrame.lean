import Formalizations.UniversalNull.ProductNaturality
import Formalizations.UniversalNull.SamplerArrow

/-! The relative product operation on all finite position algebras.
The parameter W is fixed and common to every component of the frame. -/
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
variable {S : SamplerFrame b a hb ha Y A U}
open Relative
variable {R W : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]
variable (P : ProductRoot S R W)

theorem ProductRoot.ground_left (F : Type) [PinSet F] (x : Y) :
    P.newGround F (P.baseCol.left x) = (P.posCol F).left (S.ground F x) :=
  carry_left P.baseCol (P.posCol F) (S.ground F) (S.ground_inj F) (fun _ => rfl) x

theorem ProductRoot.ground_right (F : Type) [PinSet F] (w : W) :
    P.newGround F (P.baseCol.right w) = (P.posCol F).right w :=
  carry_right P.baseCol (P.posCol F) (S.ground F) (S.ground_inj F) (fun _ => rfl) w

theorem ProductRoot.position_ground [PinSet I] [PinSet J] (f : I ↪ J) (x : P.newY) :
    P.newPos f (P.newGround I x) = P.newGround J x := by
  have eq : (P.newPos f).comp (P.newGround I) = P.newGround J := by
    apply rectangle_ext P.baseCol
    · intro z
      simp only [CompleteLatticeHom.comp_apply,ground_left,newPos,carry_left,S.pos_ground]
    intro w
    simp only [CompleteLatticeHom.comp_apply,ground_right,newPos,carry_right]
  exact DFunLike.congr_fun eq x

theorem ProductRoot.position_pin [PinSet I] [PinSet J] (f : I ↪ J) (x : P.newU I) :
    P.newPos f (P.newPin I x) = P.newPin J (P.newRow f x) := by
  have eq : (P.newPos f).comp (P.newPin I) = (P.newPin J).comp (P.newRow f) := by
    apply rectangle_ext (P.rowCol I)
    · intro z
      simp only [CompleteLatticeHom.comp_apply,newPos,newPin,newRow,carry_left,S.pos_pin]
    intro w
    simp only [CompleteLatticeHom.comp_apply,newPos,newPin,newRow,carry_right]
  exact DFunLike.congr_fun eq x

set_option maxHeartbeats 1500000 in
def ProductRoot.frame : SamplerFrame b a hb ha P.newY P.newA P.newU where
  baseAct := P.newBaseAct.act
  act F _ := (P.newAct F).act
  ground F _ := P.newGround F
  position f := P.newPos f
  row f := P.newRow f
  pinned F _ := P.newPin F
  sample I _ := P.newSample I
  read F J _ _ := P.newRead F J
  compress := compression_product _ P.baseCol S.baseAct P.newBaseAct.act
    (fun h z => (P.newBaseAct.left h z).symm) P.newBaseAct.right P.fix S.compress
  compressed F _ := compression_product _ (P.posCol F) (S.act F) (P.newAct F).act
    (fun h z => ((P.newAct F).left h z).symm) (P.newAct F).right (P.a_fix F) (S.compressed F)
  ground_inj F _ := carry_inj P.baseCol (P.posCol F) _ (S.ground_inj F) (fun _ => rfl)
  position_inj f := carry_inj _ _ _ (S.position_inj f) (P.pos f)
  pinned_inj F _ := carry_inj _ _ _ (S.pinned_inj F) (P.pin F)
  sample_inj I _ := (P.sample_exists I).choose_spec.1
  read_inj F J _ _ := (P.read_exists F J).choose_spec.1
  ground_act F _ := carry_action _ _ _ (S.ground_inj F) (fun _ => rfl) P.newBaseAct
    (P.newAct F) (S.ground_act F)
  position_act {F G} _ _ f := carry_action _ _ _ (S.position_inj f) (P.pos f) (P.newAct F)
    (P.newAct G) (S.position_act f)
  pos_id F _ x := by
    have eq : P.newPos (Function.Embedding.refl F) = CompleteLatticeHom.id _ := by
      apply rectangle_ext (P.posCol F)
      · intro z
        simp only [newPos,carry_left,S.pos_id,CompleteLatticeHom.id_apply]
      intro w
      simp only [newPos,carry_right,CompleteLatticeHom.id_apply]
    exact DFunLike.congr_fun eq x
  pos_comp {F G H} _ _ _ f g := by
    apply rectangle_ext (P.posCol F)
    · intro z
      simp only [newPos,carry_left,S.pos_comp,CompleteLatticeHom.comp_apply]
    intro w
    simp only [newPos,carry_right,CompleteLatticeHom.comp_apply]
  pos_ground f := P.position_ground f
  pos_pin f := P.position_pin f
  pin_fix F _ := carry_fixed (P.rowCol F) (P.posCol F) _ (S.pinned_inj F) (P.pin F)
    (P.newAct F) (S.pin_fix F)
  sample_fix I _ := (P.sample_exists I).choose_spec.2.2.2
  read_fix F J _ _ := (P.read_exists F J).choose_spec.2.2.2
  pin _ _ _ _ := P.new_pin
  extra _ _ _ _ := P.new_extra
  pick f := P.new_pick f
  natural f d := P.new_natural f d

def ProductRoot.arrow : FrameArrow S P.frame where
  y := P.baseCol.left
  pos F _ := (P.posCol F).left
  u I _ := (P.rowCol I).left
  base_inj := P.baseCol.injL
  pos_inj F _ := (P.posCol F).injL
  base_act h z := (P.newBaseAct.left h z).symm
  pos_act F _ h z := ((P.newAct F).left h z).symm
  ground F _ z := (P.ground_left F z).symm
  position {F G} _ _ f z := (carry_left (P.posCol F) (P.posCol G) (S.position f)
    (S.position_inj f) (P.pos f) z).symm
  pin F _ z := (carry_left (P.rowCol F) (P.posCol F) (S.pinned F)
    (S.pinned_inj F) (P.pin F) z).symm
  sampling I _ z := (P.sample_left I z).symm
  reading F J _ _ z := (P.read_left F J z).symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
