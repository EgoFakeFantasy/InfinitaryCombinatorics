import Formalizations.UniversalNull.SamplerChain
import Formalizations.UniversalNull.ChainFixedInputs

/-! Reconstruction of the three families of readings at a directed
limit. Their exact ranges use the fixed-algebra density theorem. -/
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

variable (F J : Type) [PinSet F] [PinSet J]

theorem SamplerChain.pin_exists :
    ∃ u : CompleteLatticeHom (P.endU F) (P.endA F), Function.Injective u ∧
      (∀ i z, u ((P.uChain F).into i z) = (P.aChain F).into i ((S i).pinned F z)) ∧
      (∀ v, v ∈ range u ↔ ∀ g, (P.aAct F).act.map g v = v) :=
  (P.uChain F).onto_ground (P.aChain F) (P.aAct F)
    (fun i => (S i).pinned F) (fun i => (S i).pinned_inj F)
    (fun h => (P.arrow h).pin F) (fun i => (S i).pin_fix F)

def SamplerChain.pinned := (P.pin_exists F).choose

theorem SamplerChain.pin_old (i : κ) (z : U i F) :
    P.pinned F ((P.uChain F).into i z) = (P.aChain F).into i ((S i).pinned F z) :=
  (P.pin_exists F).choose_spec.2.1 i z

theorem SamplerChain.sample_exists :
    ∃ u : CompleteLatticeHom (P.endU F) (Extension (inputs b a F) (P.endY)), Function.Injective u ∧
      (∀ i z, u ((P.uChain F).into i z) = rebase _ ((P.yChain).into i) ((S i).sample F z)) ∧
      (∀ v, v ∈ range u ↔ ∀ g, (P.yAct.act.append (tupleMotion b a hb ha F)).map g v = v) :=
  (P.uChain F).onto_inputs (P.yChain) P.yAct b a hb ha
    (fun i => (S i).compress)
    (fun i => (S i).sample F) (fun i => (S i).sample_inj F)
    (fun h => (P.arrow h).sampling F) (fun i => (S i).sample_fix F)

def SamplerChain.sample := (P.sample_exists F).choose

theorem SamplerChain.sample_old (i : κ) (z : U i F) :
    P.sample F ((P.uChain F).into i z) = rebase _ ((P.yChain).into i) ((S i).sample F z) :=
  (P.sample_exists F).choose_spec.2.1 i z

theorem SamplerChain.read_exists :
    ∃ u : CompleteLatticeHom (P.endU (F ⊕ J)) (Extension (inputs b a J) (P.endA F)), Function.Injective u ∧
      (∀ i z, u ((P.uChain (F ⊕ J)).into i z) = rebase _ ((P.aChain F).into i) ((S i).read F J z)) ∧
      (∀ v, v ∈ range u ↔ ∀ g, ((P.aAct F).act.append (tupleMotion b a hb ha J)).map g v = v) :=
  (P.uChain (F ⊕ J)).onto_inputs (P.aChain F) (P.aAct F) b a hb ha
    (fun i => (S i).compressed F)
    (fun i => (S i).read F J) (fun i => (S i).read_inj F J)
    (fun h => (P.arrow h).reading F J) (fun i => (S i).read_fix F J)

def SamplerChain.read := (P.read_exists F J).choose

theorem SamplerChain.read_old (i : κ) (z : U i (F ⊕ J)) :
    P.read F J ((P.uChain (F ⊕ J)).into i z) = rebase _ ((P.aChain F).into i) ((S i).read F J z) :=
  (P.read_exists F J).choose_spec.2.1 i z

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
