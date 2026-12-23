import Formalizations.UniversalNull.ChainProbability
import Formalizations.UniversalNull.ChainFixedInputs

/-! A directed system of specified sampler maps. Correctness of the
projection squares is derived from coherence of the quotient states. -/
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

structure SamplerChain (S : ∀ j, SamplerFrame b a hb ha (Y j) (A j) (U j))
    (D : ∀ j, SamplerData (S j)) where
  arrow : ∀ {i j}, i ≤ j → FrameArrow (S i) (S j)
  preserve : ∀ {i j} (h : i ≤ j), (arrow h).Preserves (D i) (D j)
  base_id : ∀ i z, (arrow (le_refl i)).y z = z
  pos_id : ∀ i F [PinSet F] z, (arrow (le_refl i)).pos F z = z
  base_comp : ∀ {i j k} (h : i ≤ j) (l : j ≤ k),
    (arrow l).y.comp (arrow h).y = (arrow (h.trans l)).y
  pos_comp : ∀ {i j k} (h : i ≤ j) (l : j ≤ k) F [PinSet F],
    ((arrow l).pos F).comp ((arrow h).pos F) = (arrow (h.trans l)).pos F

variable {S : ∀ j, SamplerFrame b a hb ha (Y j) (A j) (U j)}
    {D : ∀ j, SamplerData (S j)} (P : SamplerChain S D)

def SamplerChain.yChain : BooleanChain Y where
  step h := (P.arrow h).y
  inj h := (P.arrow h).base_inj
  self := P.base_id
  comp h l := P.base_comp h l

variable (F : Type) [PinSet F] [PinSet I] [PinSet J]

def SamplerChain.aChain : BooleanChain (fun i => A i F) where
  step h := (P.arrow h).pos F
  inj h := (P.arrow h).pos_inj F
  self i := P.pos_id i F
  comp h l := P.pos_comp h l F

def SamplerChain.uChain : BooleanChain (fun i => U i F) where
  step h := (P.arrow h).u F
  inj h := (P.arrow h).u_inj F
  self i z := by
    apply (S i).pinned_inj F
    rw [← FrameArrow.pin,P.pos_id]
  comp {i j k} h l := by
    apply CompleteLatticeHom.ext
    intro x
    apply (S k).pinned_inj F
    simp only [CompleteLatticeHom.comp_apply,← FrameArrow.pin]
    exact DFunLike.congr_fun (P.pos_comp h l F) _

def SamplerChain.yAct : ChainAction P.yChain where
  atStage i := (S i).baseAct
  comm h := (P.arrow h).base_act

def SamplerChain.aAct : ChainAction (P.aChain F) where
  atStage i := (S i).act F
  comm h := (P.arrow h).pos_act F

def SamplerChain.ground : ChainMap P.yChain (P.aChain F) where
  atStage i := (S i).ground F
  inj i := (S i).ground_inj F
  comm h := (P.arrow h).ground F
  correct {i j} h := Coherent.support _ _ ((D i).groundProb F).property
    ((D j).groundProb F).property ((P.preserve h).ground F)

def SamplerChain.position (f : I ↪ J) : ChainMap (P.aChain I) (P.aChain J) where
  atStage i := (S i).position f
  inj i := (S i).position_inj f
  comm h := (P.arrow h).position f
  correct {i j} h := Coherent.support _ _ ((D i).posProb f).property
    ((D j).posProb f).property ((P.preserve h).position f)

abbrev SamplerChain.endY := P.yChain.limit

abbrev SamplerChain.endA := (P.aChain F).limit

abbrev SamplerChain.endU := (P.uChain F).limit

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
