import Formalizations.UniversalNull.SamplerRoot
import Formalizations.UniversalNull.ProductAction

/-! All sampled and mixed readings over the common product. Both
columns are specified, and the range is the entire fixed algebra. -/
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

def ProductRoot.newBaseAct := carriedAction P.baseCol S.baseAct P.fix

def ProductRoot.newAct (F : Type) [PinSet F] := carriedAction (P.posCol F) (S.act F) (P.a_fix F)

variable (F J : Type) [PinSet F] [PinSet J]
theorem ProductRoot.sample_exists :
    ∃ u : CompleteLatticeHom (P.newU F) (Extension (inputs b a F) P.newY),
      Function.Injective u ∧
      (∀ z, u ((P.rowCol F).left z) = rebase _ P.baseCol.left (S.sample F z)) ∧
      (∀ w, u ((P.rowCol F).right w) = extend _ _ (P.baseCol.right w)) ∧
      ∀ v, v ∈ range u ↔ ∀ h, (P.newBaseAct.act.append (tupleMotion b a hb ha F)).map h v = v :=
  fixed_product_inputs P.baseCol S.baseAct (P.rowCol F) P.newBaseAct.act b a hb ha
    P.newBaseAct.left P.newBaseAct.right P.fix S.compress
    (S.sample F) (S.sample_inj F) (S.sample_fix F) (P.sample F)

theorem ProductRoot.read_exists :
    ∃ u : CompleteLatticeHom (P.newU (F ⊕ J)) (Extension (inputs b a J) (P.newA F)),
      Function.Injective u ∧
      (∀ z, u ((P.rowCol (F ⊕ J)).left z) = rebase _ (P.posCol F).left (S.read F J z)) ∧
      (∀ w, u ((P.rowCol (F ⊕ J)).right w) = extend _ _ ((P.posCol F).right w)) ∧
      ∀ v, v ∈ range u ↔ ∀ h, ((P.newAct F).act.append (tupleMotion b a hb ha J)).map h v = v :=
  fixed_product_inputs (P.posCol F) (S.act F) (P.rowCol (F ⊕ J)) (P.newAct F).act b a hb ha
    (P.newAct F).left (P.newAct F).right (P.a_fix F) (S.compressed F)
    (S.read F J) (S.read_inj F J) (S.read_fix F J) (P.read F J)

def ProductRoot.newSample := (P.sample_exists F).choose

def ProductRoot.newRead := (P.read_exists F J).choose

theorem ProductRoot.sample_left (x : U F) :
    P.newSample F ((P.rowCol F).left x) = rebase _ P.baseCol.left (S.sample F x) :=
  (P.sample_exists F).choose_spec.2.1 x

theorem ProductRoot.sample_right (w : W) :
    P.newSample F ((P.rowCol F).right w) = extend _ _ (P.baseCol.right w) :=
  (P.sample_exists F).choose_spec.2.2.1 w

theorem ProductRoot.read_left (x : U (F ⊕ J)) :
    P.newRead F J ((P.rowCol (F ⊕ J)).left x) = rebase _ (P.posCol F).left (S.read F J x) :=
  (P.read_exists F J).choose_spec.2.1 x

theorem ProductRoot.read_right (w : W) :
    P.newRead F J ((P.rowCol (F ⊕ J)).right w) = extend _ _ ((P.posCol F).right w) :=
  (P.read_exists F J).choose_spec.2.2.1 w

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
