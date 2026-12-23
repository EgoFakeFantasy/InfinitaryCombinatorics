import Formalizations.UniversalNull.ChainRows

/-! The diagrams for the limit readings commute on whole joint
events by completeness, using the old diagrams at a dense union. -/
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

variable {F G : Type} [PinSet F] [PinSet G] [PinSet I] [PinSet J]

theorem SamplerChain.end_pin (x : P.endU F) :
    P.read F J (P.row (inLeft F J) x) = extend _ _ (P.pinned F x) := by
  have eq : (P.read F J).comp (P.row (inLeft F J)) =
      (extend (inputs b a J) _).comp (P.pinned F) := by
    apply (P.uChain F).ext_limit
    intro i z
    simp only [CompleteLatticeHom.comp_apply,row_old,read_old,pin_old,SamplerFrame.pin,rebase_comm]
  exact DFunLike.congr_fun eq x

theorem SamplerChain.end_extra (x : P.endU J) :
    P.read F J (P.row (inRight F J) x) =
      rebase _ (P.ground F).induced (P.sample J x) := by
  have eq : (P.read F J).comp (P.row (inRight F J)) =
      (rebase _ (P.ground F).induced).comp (P.sample J) := by
    apply (P.uChain J).ext_limit
    intro i z
    have c : (P.ground F).induced.comp (P.yChain.into i) =
        ((P.aChain F).into i).comp ((S i).ground F) :=
      CompleteLatticeHom.ext (P.ground_old F i)
    simp only [CompleteLatticeHom.comp_apply,row_old,read_old,sample_old,SamplerFrame.extra,
      rebase_comp,c]
  exact DFunLike.congr_fun eq x

theorem SamplerChain.end_pick (f : I ↪ J) (x : P.endU I) :
    pickInputs b a f _ (P.sample I x) = P.sample J (P.row f x) := by
  have eq : (pickInputs b a f _).comp (P.sample I) = (P.sample J).comp (P.row f) := by
    apply (P.uChain I).ext_limit
    intro i z
    simp only [CompleteLatticeHom.comp_apply,row_old,sample_old,pick_lift,SamplerFrame.pick]
  exact DFunLike.congr_fun eq x

theorem SamplerChain.end_natural (f : F ↪ G) (d : I ↪ J) (x : P.endU (F ⊕ I)) :
    P.read G J (P.row (f.sumMap d) x) =
      rebase _ (P.position f).induced (pickInputs b a d _ (P.read F I x)) := by
  have eq : (P.read G J).comp (P.row (f.sumMap d)) =
      (rebase _ (P.position f).induced).comp ((pickInputs b a d _).comp (P.read F I)) := by
    apply (P.uChain (F ⊕ I)).ext_limit
    intro i z
    have c : (P.position f).induced.comp ((P.aChain F).into i) =
        ((P.aChain G).into i).comp ((S i).position f) :=
      CompleteLatticeHom.ext (P.pos_old f i)
    simp only [CompleteLatticeHom.comp_apply,row_old,read_old,pick_lift,SamplerFrame.natural,
      rebase_comp,c]
  exact DFunLike.congr_fun eq x

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
