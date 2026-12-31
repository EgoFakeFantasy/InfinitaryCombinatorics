import Formalizations.UniversalNull.MarkSchedule
import Formalizations.UniversalNull.DiagramPull

/-! An increasing system of diagrams. The shape at a stage consists
of precisely the marks that have appeared by then. The arrows agree
on every earlier occurrence, including its positioned algebras. -/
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

def Schedule.atStage (A : Schedule κ I) (t : κ) (i : A.active t) := i.val

def Schedule.later (A : Schedule κ I) {r t : κ} (h : r ≤ t) (i : A.active r) :
    A.active t := ⟨i.val,A.mono h i.property⟩


variable {A : Schedule κ I} {T : κ → Type u} [∀ t, CompleteBooleanAlgebra (T t)]
    {D : ∀ r, Diagram s (G.pull (A.atStage r)) (T r)}

structure Growing {A : Schedule κ I} {T : κ → Type u} [∀ t, CompleteBooleanAlgebra (T t)]
    (D : ∀ r, Diagram s (G.pull (A.atStage r)) (T r)) where
  good : ∀ r, (D r).Good
  step : ∀ {r t}, (h : r ≤ t) → DiagramMap (D r) ((D t).pull (A.later h))
  self : ∀ r, step (le_refl r) = DiagramMap.ident (D r) (good r)
  comp : ∀ {r t v} (h : r ≤ t) (k : t ≤ v),
    (step h).thenMap ((step k).pull (A.later h)) = step (h.trans k)

variable (E : Growing D)

def Growing.tops : BooleanChain T where
  step h := (E.step h).out.map
  inj h := (E.step h).out.inj
  self r x := congrArg (fun m => m.out.map x) (E.self r)
  comp h k := congrArg (fun m => m.out.map) (E.comp h k)

def Growing.node (D : ∀ r, Diagram s (G.pull (A.atStage r)) (T r))
    (i : I) (t : A.atMark i) : CutMark s (G.items i) := (D t.val).cut ⟨i,t.property⟩

def Growing.column (i : I) : CutChain (Growing.node D i) where
  maps {r t} h := (E.step (show r.val ≤ t.val from h)).mark ⟨i,r.property⟩
  base_id r x := congrArg (fun m => (m.mark ⟨i,r.property⟩).arrow.y x) (E.self r.val)
  pos_id r F _ z := congrArg (fun m => (m.mark ⟨i,r.property⟩).arrow.pos F z) (E.self r.val)
  base_comp {r t v} h k := congrArg (fun m => (m.mark ⟨i,r.property⟩).arrow.y)
    (E.comp (show r.val ≤ t.val from h) (show t.val ≤ v.val from k))
  pos_comp {r t v} h k F _ := congrArg (fun m => (m.mark ⟨i,r.property⟩).arrow.pos F)
    (E.comp (show r.val ≤ t.val from h) (show t.val ≤ v.val from k))

abbrev Growing.y (i : I) := (E.column i).sampler.yChain
abbrev Growing.x (i : I) := (E.column i).xChain
abbrev Growing.a (i : I) := (E.column i).sampler.aChain Unit

structure Growing.Regular (E : Growing D) : Prop where
  top : E.tops.Continuous
  y : ∀ i, (E.y i).Continuous
  a : ∀ i, (E.a i).Continuous

def Growing.newCut (i : I) := (E.column i).mark (Classical.arbitrary (A.atMark i))

def Growing.enter (i : I) (t : A.atMark i) : CutMap (Growing.node D i t) (E.newCut i) :=
  (E.column i).into (Classical.arbitrary (A.atMark i)) t


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
