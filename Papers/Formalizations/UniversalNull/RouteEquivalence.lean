import Formalizations.UniversalNull.DiagramColours

/-! Relabelling the positions of a diagram never changes a promise
index. The following equalities address the dependency of an index
type on its position. -/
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

variable {J K : Type u} {F : Routes J} {H : Routes K}
    {V : Diagram s F Q} {V' : Diagram s F Q'} {Z : Diagram s H Q''}

def RouteMap.Plain (e : RouteMap G F) := ∀ i t, HEq (e.items i t) t

theorem RouteMap.Plain.trans {e : RouteMap G F} {f : RouteMap F H} (p : e.Plain) (q : f.Plain) :
    (e.thenMap f).Plain := fun i t => (q _ _).trans (p i t)

theorem RouteMap.Plain.eq {e f : RouteMap G F} (p : e.Plain) (q : f.Plain)
    (a : ∀ i, e.atMark i = f.atMark i) : e = f :=
  RouteMap.ext a fun i t => (p i t).trans (q i t).symm

theorem RouteMap.plain_id (G : Routes I) : (RouteMap.ident G).Plain := fun _ _ => HEq.rfl

theorem RouteMap.plain_pull (G : Routes I) (f : J → I) : (G.restriction f).Plain :=
  fun _ _ => HEq.rfl

theorem RouteMap.plain_left (G : Routes I) (F : Routes J) : (RouteMap.inl G F).Plain :=
  fun _ _ => HEq.rfl

theorem RouteMap.plain_right (G : Routes I) (F : Routes J) : (RouteMap.inr G F).Plain :=
  fun _ _ => HEq.rfl

theorem RouteMap.Plain.stack {L : Type u} {M : Routes L} {e : RouteMap G F}
    {f : RouteMap H M} (p : e.Plain) (q : f.Plain) : (e.stack f).Plain := by
  rintro (i|j) t
  · exact p i t
  exact q j t

structure RouteIso (G : Routes I) (F : Routes J) where
  index : I ≃ J
  items : ∀ i, G.items i = F.items (index i)
  main : ∀ i, G.main i ↔ F.main (index i)
  seen : ∀ e i, G.seen e i ↔ F.seen (index e) (index i)
  prior : ∀ i j, G.prior i j ↔ F.prior (index i) (index j)

variable (e : RouteIso G F) (f : RouteIso F H)

def RouteIso.go : RouteMap G F where
  atMark := e.index
  items i := cast (e.items i)
  main i := (e.main i).mp
  seen i j := (e.seen i j).mp
  prior i j := (e.prior i j).mp

theorem RouteIso.plain : e.go.Plain := fun i t => cast_heq (e.items i) t

def RouteIso.symm : RouteIso F G where
  index := e.index.symm
  items i := by simpa using (e.items (e.index.symm i)).symm
  main i := by simpa using (e.main (e.index.symm i)).symm
  seen i j := by simpa using (e.seen (e.index.symm i) (e.index.symm j)).symm
  prior i j := by simpa using (e.prior (e.index.symm i) (e.index.symm j)).symm

def RouteIso.trans : RouteIso G H where
  index := e.index.trans f.index
  items i := (e.items i).trans (f.items _)
  main i := (e.main i).trans (f.main _)
  seen i j := (e.seen i j).trans (f.seen _ _)
  prior i j := (e.prior i j).trans (f.prior _ _)

theorem RouteIso.cancel : e.go.thenMap e.symm.go = RouteMap.ident G :=
  (e.plain.trans e.symm.plain).eq (RouteMap.plain_id _) (fun i => e.index.symm_apply_apply i)

theorem RouteIso.cancel' : e.symm.go.thenMap e.go = RouteMap.ident F :=
  (e.symm.plain.trans e.plain).eq (RouteMap.plain_id _) (fun i => e.index.apply_symm_apply i)

theorem RouteIso.surj (i) : Function.Surjective (e.go.items i) :=
  (Equiv.cast (e.items i)).surjective

theorem RouteIso.roll (V : Diagram s F Q) : (V.along e.go).along e.symm.go = V := by
  change V.along (e.symm.go.thenMap e.go) = V
  rw [e.cancel']
  rfl

theorem RouteIso.lift (V : Diagram s F Q) (g : V.Good) :
    V.Placed (V.along e.go) e.symm.go (Endpoint.ident _) :=
  Diagram.Placed.equal g _ (e.roll V).symm


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
