import Formalizations.UniversalNull.PreparationDensity

/-! A point in a strategic construction remembers all incoming
arrows. Extension between two such points requires exact agreement
on the whole earlier history. -/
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

variable {S T U : MarkSupport Ω}

variable {p q r : Prep s Ω}

variable {κ : Type u} [LinearOrder κ] {P : κ → Prep s Ω}

variable {t u v : κ}

theorem Incoming.ext_arrow (a b : PrepArrow p q)
    (e : (⟨p,a⟩ : Incoming q) = ⟨p,b⟩) : a = b := by
  injection e

structure HistoryStage (s : CutLaw) (Ω : Type u) [LinearOrder Ω] (t : κ) where
  now : Prep s Ω
  prev : Set.Iio t → Incoming now

variable {x : HistoryStage s Ω t} {y : HistoryStage s Ω u}

def HistoryStage.Link (x : HistoryStage s Ω t) (y : HistoryStage s Ω u) (h : t < u) :=
  ∃ a : PrepArrow x.now y.now, y.prev ⟨t,h⟩ = ⟨x.now,a⟩ ∧
    ∀ j : Set.Iio t, y.prev ⟨j.val,j.property.trans h⟩ = (x.prev j).push a

def HistoryStage.Smooth (x : HistoryStage s Ω t) := Middle t → Exhausts x.prev

def HistoryStage.repeatAt (p : Prep s Ω) (t : κ) : HistoryStage s Ω t :=
  ⟨p,fun _ => ⟨p,PrepArrow.ident p⟩⟩

def HistoryStage.next (x : HistoryStage s Ω t) (h : t < u) (m : PrepArrow x.now q) :
    HistoryStage s Ω u where
  now := q
  prev i := if a : i.val < t then (x.prev ⟨i.val,a⟩).push m else ⟨x.now,m⟩

theorem HistoryStage.next_link (x : HistoryStage s Ω t) (h : t < u) (m : PrepArrow x.now q) :
    x.Link (x.next h m) h := by
  refine ⟨m,?_,?_⟩
  · exact dif_neg (lt_irrefl t)
  intro j
  exact dif_pos j.property

theorem HistoryStage.push_next {h : t < u} (l : x.Link y h)
    (k : u < v) (m : PrepArrow y.now q) : x.Link (y.next k m) (h.trans k) := by
  obtain ⟨a,e,p⟩ := l
  refine ⟨a.thenMap m,?_,?_⟩
  · exact (dif_pos h).trans (congrArg (fun z => z.push m) e)
  intro j
  exact (dif_pos (j.property.trans h)).trans (congrArg (fun z => z.push m) (p j))


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
