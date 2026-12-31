import Formalizations.UniversalNull.ForwardTemplate
import Formalizations.UniversalNull.FullHit
import Formalizations.UniversalNull.PlacedInsertion

/-! Hit on actual placements, after adding arbitrary marks before
and after the sampler. The new test uses the very same diagram as
the old placement. -/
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

variable {J : Type u} {F : Routes J} (E : Diagram s (F.stack G) Q)
    {i : I} (h : G.First i)

variable (g : E.Good)

variable {L O : Type u} {M : Routes L} {H : Routes O}
    {V : Diagram s (M.stack ((G.wrap (ULift.{u} Empty)).stack H)) Q'}
    (f : RouteMap F M)
    (m : DiagramMap (E.birth h g)
      (V.along (f.stack (RouteMap.inl (G.wrap (ULift.{u} Empty)) H))))

def Diagram.arrival (k : V.Good) :=
  (E.recovered h g f m).out.thenMap (V.wholeChild k).out

theorem Diagram.arrives (k : V.Good) :
    E.Placed V.completeInsert
      ((f.stack (RouteMap.ident G)).thenMap
        (M.keepBefore G ((G.wrap (ULift.{u} Empty)).stack H)))
      (E.arrival h g f m k) :=
  Diagram.Placed.trans ⟨E.recovered h g f m,rfl⟩ (V.place_child k)

theorem Diagram.arrival_x (k : V.Good) (x : ℕ → Q) :
    (E.arrival h g f m k).map ∘ x = Endpoint.insertReal (m.mark (.inr none)).arrow
      V.later.atTop (E.later.budRead h (g.pull Sum.inr) ∘ x) := by
  funext n
  change (V.wholeChild k).out.map ((E.recovered h g f m).out.map (x n)) = _
  rw [V.wholeChild_image,E.recovered_read h g f m]
  rfl

theorem Diagram.arrival_hit (k : V.Good) (x : ℕ → Q)
    {ν : CantorCode (E.later.bud h (g.pull Sum.inr)).Y}
    (a : Tracks (E.later.bud h (g.pull Sum.inr)).frame (E.later.budRead h (g.pull Sum.inr) ∘ x) ν)
    (T : CompactTree Q') (q : Q')
    (pos : (ν.up (V.later.atTop.map.comp (m.mark (.inr none)).arrow.y)).positive T s.b q)
    {r : Q'} (n : r ≠ ⊥) (l : r ≤ q) :
    ∃ w : V.later.atTop.expanded V.later.focus.frame,
      w ≠ ⊥ ∧ w ≤ (V.wholeOld k).out.map r ∧
        w ≤ inTree (pushTree (V.wholeOld k).out.map T) ((E.arrival h g f m k).map ∘ x) := by
  rw [E.arrival_x h g f m k]
  obtain ⟨w,u,p,_,j⟩ := Tracks.hit_below (m.mark (.inr none)).arrow V.later.atTop a T q pos n l
  exact ⟨w,u,p,j⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
