import Formalizations.UniversalNull.GrowingDiagram

/-! Projecting from the child end computes the projection through
a leg by cancellation. This gives the missing correct squares for
all legs, without any additional measure assumptions. -/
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

theorem Diagram.project_leg (D : Diagram s G Q) (i j) (p : G.prior i j) (x : (D.cut j).X) :
    project (D.path j i (G.past p)).map ((D.cut j).turn.map ((D.cut j).low.map x)) =
      project (D.leg i j p).map x := by
  rw [← D.path_eq j i j p (G.past p) (G.self j),D.self]
  change project (((D.cut j).turn.map.comp (D.cut j).low.map).comp (D.leg i j p).map) _ = _
  rw [project_comp,project_comp,project_map _ (D.cut j).turn.inj,project_map _ (D.cut j).low.inj]

theorem DiagramMap.leg_project (m : DiagramMap D D') (i j) (p : G.prior i j) (x : (D.cut j).X) :
    project (D'.leg i j p).map ((m.mark j).x.map x) =
      (m.mark i).y.map (project (D.leg i j p).map x) := by
  rw [← D.project_leg,← D'.project_leg]
  have a : (D'.cut j).turn.map ((D'.cut j).low.map ((m.mark j).x.map x)) =
      (m.mark j).a.map ((D.cut j).turn.map ((D.cut j).low.map x)) := by
    change _ = (m.mark j).arrow.pos Unit ((D.cut j).frame.ground Unit ((D.cut j).lower x))
    rw [(m.mark j).arrow.ground,(m.mark j).comm]
    rfl
  rw [a]
  exact (m.seen j i (G.past p)).correct _

variable {κ : Type u} [LinearOrder κ]

variable {A : Schedule κ I} {T : κ → Type u} [∀ t, CompleteBooleanAlgebra (T t)]
    {D : ∀ r, Diagram s (G.pull (A.atStage r)) (T r)}
    (E : Growing D)

def Growing.topMaps (i : I) (p : G.main i) :
    ChainMap (E.y i) (E.tops.onTail (A.whole i)) where
  atStage t := ((D t.val).top ⟨i,t.property⟩ p).map
  inj t := ((D t.val).top ⟨i,t.property⟩ p).inj
  comm {r t} h := ((E.step (show r.val ≤ t.val from h)).main ⟨i,r.property⟩ p).comm
  correct {r t} h := ((E.step (show r.val ≤ t.val from h)).main ⟨i,r.property⟩ p).correct

def Growing.pathMaps (e i : I) (p : G.seen e i) :
    ChainMap ((E.y i).onTail (A.first i e)) ((E.a e).onTail (A.second i e)) where
  atStage t := ((D t.val).path ⟨e,t.property.2⟩ ⟨i,t.property.1⟩ p).map
  inj t := ((D t.val).path ⟨e,t.property.2⟩ ⟨i,t.property.1⟩ p).inj
  comm {r t} h := ((E.step (show r.val ≤ t.val from h)).seen
    ⟨e,r.property.2⟩ ⟨i,r.property.1⟩ p).comm
  correct {r t} h := ((E.step (show r.val ≤ t.val from h)).seen
    ⟨e,r.property.2⟩ ⟨i,r.property.1⟩ p).correct

def Growing.legMaps (i j : I) (p : G.prior i j) :
    ChainMap ((E.y i).onTail (A.first i j)) ((E.x j).onTail (A.second i j)) where
  atStage t := ((D t.val).leg ⟨i,t.property.1⟩ ⟨j,t.property.2⟩ p).map
  inj t := ((D t.val).leg ⟨i,t.property.1⟩ ⟨j,t.property.2⟩ p).inj
  comm {r t} h x := congrArg (fun z => z.map x) ((E.step (show r.val ≤ t.val from h)).leg
    ⟨i,r.property.1⟩ ⟨j,r.property.2⟩ p)
  correct {r t} h := (E.step (show r.val ≤ t.val from h)).leg_project
    ⟨i,r.property.1⟩ ⟨j,r.property.2⟩ p


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
