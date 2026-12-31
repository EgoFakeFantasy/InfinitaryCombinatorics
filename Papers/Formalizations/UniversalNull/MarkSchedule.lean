import Formalizations.UniversalNull.StageTail
import Formalizations.UniversalNull.MarkedDiagram

/-! Individual marks, including descendants, persist from their
appearance. Limit paths may use two different starting stages. -/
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

structure Schedule (κ I : Type u) [LinearOrder κ] where
  active : κ → Set I
  mono : Monotone active
  covers : ∀ i, ∃ t, i ∈ active t

variable (A : Schedule κ I)

abbrev Schedule.atMark (i : I) := {t : κ // i ∈ A.active t}
abbrev Schedule.together (i j : I) := {t : κ // i ∈ A.active t ∧ j ∈ A.active t}

instance Schedule.occurs (i : I) : Nonempty (A.atMark i) :=
  let t := A.covers i
  ⟨⟨t.choose,t.choose_spec⟩⟩

instance Schedule.common (i j : I) : Nonempty (A.together i j) := by
  obtain ⟨t,h⟩ := A.covers i
  obtain ⟨r,l⟩ := A.covers j
  exact ⟨⟨max t r,A.mono (le_max_left _ _) h,A.mono (le_max_right _ _) l⟩⟩

def Schedule.whole (i : I) : StageTail (A.atMark i) κ where
  index x := x.val
  mono _ _ h := h
  upper x t h := ⟨⟨t,A.mono h x.property⟩,rfl⟩

def Schedule.first (i j : I) : StageTail (A.together i j) (A.atMark i) where
  index x := ⟨x.val,x.property.1⟩
  mono _ _ h := h
  upper x t h := ⟨⟨t.val,t.property,A.mono h x.property.2⟩,rfl⟩

def Schedule.second (i j : I) : StageTail (A.together i j) (A.atMark j) where
  index x := ⟨x.val,x.property.2⟩
  mono _ _ h := h
  upper x t h := ⟨⟨t.val,A.mono h x.property.1,t.property⟩,rfl⟩

theorem Schedule.eventual_ext {i : I} {B : A.atMark i → Type u}
    [∀ t, CompleteBooleanAlgebra (B t)] (E : BooleanChain B)
    {M : Type u} [CompleteBooleanAlgebra M] {a b : Endpoint E.limit M}
    (t : κ) (p : ∀ r : A.atMark i, t ≤ r.val →
      (E.coneAtEnd.edge r).thenMap a = (E.coneAtEnd.edge r).thenMap b) :
    a = b := by
  apply E.coneAtEnd.ext
  intro r
  let k : A.atMark i := ⟨max t r.val,A.mono (le_max_right _ _) r.property⟩
  have l : r ≤ k := le_max_right _ _
  apply Endpoint.ext
  intro x
  have m := congrArg (fun z => z.map (E.step l x)) (p k (le_max_left _ _))
  change a.map (E.into k (E.step l x)) = b.map (E.into k (E.step l x)) at m
  rw [E.into_old] at m
  exact m


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
