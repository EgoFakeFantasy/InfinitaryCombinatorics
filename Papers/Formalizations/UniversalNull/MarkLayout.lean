import Formalizations.UniversalNull.FreshTagRoom

/-! A fixed set of slots for the descendants of a single outer
mark. In the preparation its address consists of the location,
the layout and a slot. This keeps every earlier address fixed. -/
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

variable {Ω : Type u} [LinearOrder Ω]
variable {J : Type u} {F : Routes J}

abbrev Label := ULift.{u} (Set ℕ)

theorem label_size : #Label.{u} = 𝔠 := by
  simpa [Label] using congrArg (Cardinal.lift.{u}) mk_set_nat

def promiseSet (p : Bool) : Type u := if p then Label.{u} else ULift.{u} Empty

structure Layout where
  listed : Bool
  slots : Set Label.{u}
  promised : Label.{u} → Bool
  main : Label.{u} → Prop
  seen : Label.{u} → Label.{u} → Prop
  prior : Label.{u} → Label.{u} → Prop
  self : ∀ i, seen i i
  past : ∀ {i j}, prior i j → seen j i

def Layout.inner (b : Layout.{u}) : Routes Label.{u} :=
  ⟨fun i => promiseSet (b.promised i),b.main,b.seen,b.prior,b.self,b.past⟩

def Layout.graph (b : Layout.{u}) := b.inner.wrap (promiseSet b.listed)

def Layout.includes (b : Layout.{u}) : Option Label.{u} → Prop
  | none => True
  | some j => j ∈ b.slots

def Layout.listing : Layout.{u} where
  listed := true
  slots := ∅
  promised _ := false
  main _ := False
  seen i j := i = j
  prior _ _ := False
  self _ := rfl
  past := False.elim

abbrev Position (Ω : Type u) := Ω × Layout.{u}
abbrev Occurrence (Ω : Type u) := Position Ω × Option Label.{u}

def allMarks (Ω : Type u) [LinearOrder Ω] : Routes (Occurrence Ω) where
  items i := i.1.2.graph.items i.2
  main i := i.1.2.graph.main i.2
  seen e i := (e.1 = i.1 ∧ e.1.2.graph.seen e.2 i.2) ∨
    (i.1.1 < e.1.1 ∧ i.1.2.graph.main i.2)
  prior i j := (i.1 = j.1 ∧ i.1.2.graph.prior i.2 j.2) ∨
    (i.1.1 < j.1.1 ∧ i.1.2.graph.main i.2)
  self i := Or.inl ⟨rfl,i.1.2.graph.self _⟩
  past := by
    rintro ⟨i,x⟩ ⟨j,y⟩ (⟨e,p⟩|q)
    · change i = j at e
      subst j
      exact Or.inl ⟨rfl,i.2.graph.past p⟩
    exact Or.inr q


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
