import Formalizations.UniversalNull.GrowingArrows

/-! Charges, small size and all strict paths at a limit where new
marks may appear cofinally often. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I κ : Type u} [LinearOrder κ] {s : CutLaw} {G : Routes I}

variable {A : Schedule κ I} {T : κ → Type u} [∀ t, CompleteBooleanAlgebra (T t)]
    {D : ∀ r, Diagram s (G.pull (A.atStage r)) (T r)}
    (E : Growing D)
variable [WellFoundedLT κ] (p : E.Regular)

include p

theorem Growing.charged_end (i : I) : Charged ((E.newCut i).A Unit) := by
  obtain ⟨r⟩ := A.occurs i
  exact (E.absolute_end p i r).extend ((E.good r.val).terminal ⟨i,r.property⟩)

theorem Growing.good_limit (o : κ) (h : #κ ≤ 𝔠) : E.limit.Good where
  charged := (E.absolute_top p o).extend (E.good o).charged
  terminal := E.charged_end p
  size := (E.tops.endpoint (fun l => (E.step l).root) p.top o
    (E.good o).charged h (fun i => (E.good i).size)).2.2
  small i := (E.column i).small (Classical.arbitrary (A.atMark i)) ((mk_le_of_injective
    (show Function.Injective (fun r : A.atMark i => r.val) from Subtype.val_injective)).trans h)
    (fun r => (E.good r.val).small ⟨i,r.property⟩)
    ((E.charged_end p i).restrict _ (E.newCut i).turn.inj)
  main i a := by
    obtain ⟨r⟩ := A.occurs i
    exact Endpoint.lift_strict (E.top_square p i a r) ((E.good r.val).main _ _)
  seen e i a := by
    obtain ⟨r⟩ := A.common i e
    exact Endpoint.lift_strict (E.path_square p e i a r) ((E.good r.val).seen _ _ _)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
