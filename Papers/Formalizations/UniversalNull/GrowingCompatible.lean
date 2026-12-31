import Formalizations.UniversalNull.GrowingArrows

/-! Extensionality at precisely the coordinates used by composition.
The other components are proof fields. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Q Q' Q'' R W : Type u}
    [CompleteBooleanAlgebra Q] [CompleteBooleanAlgebra Q'] [CompleteBooleanAlgebra Q'']
    [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]

variable {G : Routes I} {D : Diagram s G Q} {D' : Diagram s G Q'} {D'' : Diagram s G Q''}

theorem DiagramMap.eq_of (m n : DiagramMap D D') (t : m.out = n.out)
    (h : ∀ i, m.mark i = n.mark i) : m = n := by
  have e : m.mark = n.mark := funext h
  cases m
  cases n
  congr

theorem CutMap.eq_of {L : Type u} {P T : CutMark s L} (m n : CutMap P T)
    (x : m.base = n.base) (y : m.arrow.y = n.arrow.y)
    (a : ∀ F [PinSet F], m.arrow.pos F = n.arrow.pos F)
    (u : ∀ F [PinSet F], m.arrow.u F = n.arrow.u F) : m = n := by
  have k : m.arrow = n.arrow := by
    generalize m.arrow = f at y a u ⊢
    generalize n.arrow = g at y a u ⊢
    have r : @f.pos = @g.pos := by funext F i; exact a F
    have l : @f.u = @g.u := by funext F i; exact u F
    cases f
    cases g
    congr
  cases m
  cases n
  congr

variable {κ : Type u} [LinearOrder κ] [WellFoundedLT κ]

variable {A : Schedule κ I} {T : κ → Type u} [∀ t, CompleteBooleanAlgebra (T t)]
    {D : ∀ r, Diagram s (G.pull (A.atStage r)) (T r)}
    (E : Growing D) (p : E.Regular)

theorem Growing.into_step {r t : κ} (h : r ≤ t) :
    (E.step h).thenMap ((E.into p t).pull (A.later h)) = E.into p r := by
  apply DiagramMap.eq_of
  · exact Endpoint.ext (E.tops.into_old h)
  intro i
  have a : (⟨r,i.property⟩ : A.atMark i.val) ≤ ⟨t,A.mono h i.property⟩ := h
  exact CutMap.eq_of _ _ ((E.x i.val).into_step a) ((E.y i.val).into_step a)
    (fun F _ => ((E.column i.val).sampler.aChain F).into_step a)
    (fun F _ => ((E.column i.val).sampler.uChain F).into_step a)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
