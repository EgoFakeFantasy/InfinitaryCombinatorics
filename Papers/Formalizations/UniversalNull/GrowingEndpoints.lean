import Formalizations.UniversalNull.GrowingMaps
import Formalizations.UniversalNull.ConeMorphism

/-! Define the limiting top, child paths and intermediate legs via
their concrete dense unions. The old equations remain literal equalities
of complete embeddings into the new endpoint. -/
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

def Growing.newTop (i : I) (p : G.main i) : Endpoint (E.newCut i).Y E.tops.limit :=
  (E.topMaps i p).across (E.y i).coneAtEnd (E.tops.coneTail (A.whole i))

def Growing.newPath (e i : I) (p : G.seen e i) :
    Endpoint (E.newCut i).Y ((E.newCut e).A Unit) :=
  (E.pathMaps e i p).across ((E.y i).coneTail (A.first i e)) ((E.a e).coneTail (A.second i e))

def Growing.newLeg (i j : I) (p : G.prior i j) : Endpoint (E.newCut i).Y (E.newCut j).X :=
  (E.legMaps i j p).across ((E.y i).coneTail (A.first i j)) ((E.x j).coneTail (A.second i j))

def Growing.out (r : κ) : Endpoint (T r) E.tops.limit := E.tops.coneAtEnd.edge r

theorem Growing.top_old (r : κ) (i : I) (h : i ∈ A.active r) (p : G.main i) :
    (E.enter i ⟨r,h⟩).y.thenMap (E.newTop i p) =
      ((D r).top ⟨i,h⟩ p).thenMap (E.out r) :=
  Endpoint.ext ((E.topMaps i p).across_apply (E.y i).coneAtEnd
    (E.tops.coneTail (A.whole i)) ⟨r,h⟩)

theorem Growing.path_old (r : κ) (e i : I) (k : e ∈ A.active r)
    (h : i ∈ A.active r) (p : G.seen e i) :
    (E.enter i ⟨r,h⟩).y.thenMap (E.newPath e i p) =
      ((D r).path ⟨e,k⟩ ⟨i,h⟩ p).thenMap (E.enter e ⟨r,k⟩).a :=
  Endpoint.ext ((E.pathMaps e i p).across_apply ((E.y i).coneTail (A.first i e))
    ((E.a e).coneTail (A.second i e)) ⟨r,h,k⟩)

theorem Growing.leg_old (r : κ) (i j : I) (h : i ∈ A.active r)
    (k : j ∈ A.active r) (p : G.prior i j) :
    (E.enter i ⟨r,h⟩).y.thenMap (E.newLeg i j p) =
      ((D r).leg ⟨i,h⟩ ⟨j,k⟩ p).thenMap (E.enter j ⟨r,k⟩).x :=
  Endpoint.ext ((E.legMaps i j p).across_apply ((E.y i).coneTail (A.first i j))
    ((E.x j).coneTail (A.second i j)) ⟨r,h,k⟩)

theorem Growing.new_self (i) :
    E.newPath i i (G.self i) = (E.newCut i).turn := by
  apply (E.y i).coneAtEnd.ext
  intro r
  have k := E.path_old r.val i i r.property r.property (G.self i)
  rw [Diagram.self] at k
  exact k.trans (E.enter i r).turn


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
