import Formalizations.UniversalNull.ProductMap

/-! Every fixed ground coordinate has the same image in the sampled,
pinned and mixed readings. This supplies the base maps for all products. -/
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

structure ProductRoot (S : SamplerFrame b a hb ha Y A U)
    (R W : Type u) [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W] where
  y : CompleteLatticeHom R Y
  w : CompleteLatticeHom R W
  iy : Function.Injective y
  iw : Function.Injective w
  fix : ∀ g t, S.baseAct.map g (y t) = y t

variable (P : ProductRoot S R W)

variable (F : Type) [PinSet F] [PinSet I] [PinSet J]

def ProductRoot.aMap := (S.ground F).comp P.y

theorem ProductRoot.a_inj : Function.Injective (P.aMap F) :=
  (S.ground_inj F).comp P.iy

theorem ProductRoot.a_fix (g : Move) (x : R) :
    (S.act F).map g (P.aMap F x) = P.aMap F x := by
  rw [aMap,CompleteLatticeHom.comp_apply,S.ground_act,P.fix]

theorem ProductRoot.pos (f : I ↪ J) (x : R) :
    S.position f (P.aMap I x) = P.aMap J x :=
  S.pos_ground f _

theorem ProductRoot.in_sample (x : R) :
    ((extend (inputs b a F) Y).comp P.y) x ∈ range (S.sample F) := by
  apply (S.sample_fix F _).mpr
  intro g
  exact congrArg (extend (inputs b a F) Y) (P.fix g x)

def ProductRoot.uMap :=
  factorColumn _ _ (S.sample_inj F) (P.in_sample F)

theorem ProductRoot.sample (x : R) :
    S.sample F (P.uMap F x) = extend _ Y (P.y x) :=
  factor_comm _ _ (S.sample_inj F) (P.in_sample F) x

theorem ProductRoot.u_inj : Function.Injective (P.uMap F) :=
  factor_inj _ _ (S.sample_inj F) (P.in_sample F) ((extend_inj _).comp P.iy)

theorem ProductRoot.row (f : I ↪ J) (x : R) : S.row f (P.uMap I x) = P.uMap J x := by
  apply S.sample_inj J
  rw [← S.pick,P.sample,P.sample,pick_base]

theorem ProductRoot.read (J : Type) [PinSet J] (x : R) :
    S.read F J (P.uMap (F ⊕ J) x) = extend _ _ (P.aMap F x) := by
  rw [← P.row (inRight F J),S.extra,P.sample]
  rfl

theorem ProductRoot.pin (x : R) : S.pinned F (P.uMap F x) = P.aMap F x := by
  apply extend_inj (inputs b a Unit)
  rw [← S.pin,P.row,P.read]

def ProductRoot.baseCol := Classical.choice (columns _ _ P.iy P.iw)

def ProductRoot.posCol := Classical.choice (columns _ _ (P.a_inj F) P.iw)

def ProductRoot.rowCol := Classical.choice (columns _ _ (P.u_inj F) P.iw)

abbrev ProductRoot.newY := ProductBA P.y P.w

abbrev ProductRoot.newA := ProductBA (P.aMap F) P.w

abbrev ProductRoot.newU := ProductBA (P.uMap F) P.w

def ProductRoot.newGround :=
  carry P.baseCol (P.posCol F) (S.ground F) (S.ground_inj F) (fun _ => rfl)

def ProductRoot.newPos (f : I ↪ J) :=
  carry (P.posCol I) (P.posCol J) (S.position f) (S.position_inj f) (P.pos f)

def ProductRoot.newRow (f : I ↪ J) :=
  carry (P.rowCol I) (P.rowCol J) (S.row f) (S.row_inj f) (P.row f)

def ProductRoot.newPin :=
  carry (P.rowCol F) (P.posCol F) (S.pinned F) (S.pinned_inj F) (P.pin F)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
