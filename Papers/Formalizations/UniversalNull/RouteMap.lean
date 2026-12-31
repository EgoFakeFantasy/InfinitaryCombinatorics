import Formalizations.UniversalNull.DiagramPull
import Formalizations.UniversalNull.DiagramRandom

/-! Maps of incidences. Reindexing a list of null promises and the
mark occurrences leaves the underlying algebras unchanged. Composition
on the algebra and name fields is definitional. -/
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

def CutMark.relist {L L' : Type u} (P : CutMark s L) (f : L' → L) : CutMark s L' where
  X := P.X
  Y := P.Y
  A := P.A
  U := P.U
  lower := P.lower
  inj := P.inj
  frame := P.frame
  data := P.data
  fixed := P.fixed
  list r := P.list (f r)
  digits := P.digits
  tests h :=
    let p := P.tests (h.map f)
    ⟨p.unbounded,fun r => p.list (f r)⟩

def CutMap.relist {L L' : Type u} {P T : CutMark s L} (m : CutMap P T)
    (f : L' → L) : CutMap (P.relist f) (T.relist f) :=
  ⟨m.base,m.arrow,m.preserve,m.comm,fun r => m.list (f r),m.code⟩

structure RouteMap (G : Routes I) (F : Routes J) where
  atMark : I → J
  items : ∀ i, G.items i → F.items (atMark i)
  main : ∀ i, G.main i → F.main (atMark i)
  seen : ∀ e i, G.seen e i → F.seen (atMark e) (atMark i)
  prior : ∀ i j, G.prior i j → F.prior (atMark i) (atMark j)

def RouteMap.ident (G : Routes I) : RouteMap G G :=
  ⟨id,fun _ => id,fun _ => id,fun _ _ => id,fun _ _ => id⟩

def Routes.restriction (F : Routes J) (f : I → J) : RouteMap (F.pull f) F :=
  ⟨f,fun _ => id,fun _ => id,fun _ _ => id,fun _ _ => id⟩

def RouteMap.thenMap (e : RouteMap G F) (f : RouteMap F H) : RouteMap G H where
  atMark i := f.atMark (e.atMark i)
  items i t := f.items _ (e.items i t)
  main i p := f.main _ (e.main i p)
  seen i j p := f.seen _ _ (e.seen i j p)
  prior i j p := f.prior _ _ (e.prior i j p)

def Diagram.along (V : Diagram s F Q) (e : RouteMap G F) : Diagram s G Q where
  cut i := (V.cut (e.atMark i)).relist (e.items i)
  top i p := V.top _ (e.main i p)
  path i j p := V.path _ _ (e.seen i j p)
  leg i j p := V.leg _ _ (e.prior i j p)
  self i := V.self _
  top_eq i j p a b := V.top_eq _ _ (e.prior i j p) (e.main i a) (e.main j b)
  path_eq t i j p a b := V.path_eq _ _ _ (e.prior i j p) (e.seen t i a) (e.seen t j b)

theorem Diagram.Good.along (h : V.Good) (e : RouteMap G F) : (V.along e).Good :=
  ⟨h.charged,fun i => h.terminal (e.atMark i),h.size,fun i => h.small (e.atMark i),
    fun i p => h.main _ (e.main i p),fun i j p => h.seen _ _ (e.seen i j p)⟩

def DiagramMap.along (m : DiagramMap V V') (e : RouteMap G F) :
    DiagramMap (V.along e) (V'.along e) :=
  ⟨m.out,fun i => (m.mark (e.atMark i)).relist (e.items i),fun i p => m.main _ (e.main i p),
    fun i j p => m.seen _ _ (e.seen i j p),m.root,fun i => m.ends (e.atMark i)⟩

def DiagramBase.along (b : DiagramBase V R) (e : RouteMap G F) :
    DiagramBase (V.along e) R :=
  ⟨b.start,fun i => b.enter (e.atMark i),fun i p => b.main _ (e.main i p),
    fun i j p => b.seen _ _ (e.seen i j p)⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
