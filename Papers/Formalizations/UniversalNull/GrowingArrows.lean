import Formalizations.UniversalNull.GrowingLimit

/-! All old arrows into the increasing direct limit. Strict path
probabilities lift from any old stage by continuity on common tails. -/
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

theorem Growing.top_respects (i : I) (a : G.main i) : (E.topMaps i a).Respects :=
  fun {r t} h => (E.step (show r.val ≤ t.val from h)).main ⟨i,r.property⟩ a

theorem Growing.path_respects (e i : I) (a : G.seen e i) : (E.pathMaps e i a).Respects :=
  fun {r t} h => (E.step (show r.val ≤ t.val from h)).seen
    ⟨e,r.property.2⟩ ⟨i,r.property.1⟩ a

include p in
theorem Growing.top_square (i : I) (a : G.main i) (r : A.atMark i) :
    ((D r.val).top ⟨i,r.property⟩ a).Lifts (E.newTop i a) (E.enter i r).y (E.out r.val) :=
  (E.topMaps i a).across_path (E.y i).coneAtEnd (E.tops.coneTail (A.whole i))
    (E.top_respects i a) (p.y i) (E.tops.tail_cont (A.whole i) p.top) r

include p in
theorem Growing.path_square (e i : I) (a : G.seen e i) (r : A.together i e) :
    ((D r.val).path ⟨e,r.property.2⟩ ⟨i,r.property.1⟩ a).Lifts (E.newPath e i a)
      (E.enter i ⟨r.val,r.property.1⟩).y (E.enter e ⟨r.val,r.property.2⟩).a :=
  (E.pathMaps e i a).across_path ((E.y i).coneTail (A.first i e))
    ((E.a e).coneTail (A.second i e)) (E.path_respects e i a)
    ((E.y i).tail_cont (A.first i e) (p.y i)) ((E.a e).tail_cont (A.second i e) (p.a e)) r

include p in
theorem Growing.absolute_top (t : κ) : Absolute (E.out t).map :=
  E.tops.absolute (fun h => (E.step h).root) p.top t

include p in
theorem Growing.absolute_end (i : I) (r : A.atMark i) : Absolute (E.enter i r).a.map :=
  (E.a i).absolute (fun {r t} h =>
    (E.step (show r.val ≤ t.val from h)).ends ⟨i,r.property⟩) (p.a i) r

def Growing.into (p : E.Regular) (r : κ) :
    DiagramMap (D r) (E.limit.pull (A.atStage r)) where
  out := E.out r
  mark i := E.enter i.val ⟨r,i.property⟩
  main i a := E.top_square p i.val a ⟨r,i.property⟩
  seen e i a := E.path_square p e.val i.val a ⟨r,i.property,e.property⟩
  root := E.absolute_top p r
  ends i := E.absolute_end p i.val ⟨r,i.property⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
