import Formalizations.UniversalNull.ReadPoints
import Formalizations.UniversalNull.HullCoding

/-! Stone restriction at a point of a zone. Clopen events are
preserved exactly, before passing to any residual truth value. -/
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

variable {B C : Completion (Joint s Ω)}

variable {x y : ℕ → Completion (Joint s Ω)} {a b : ℕ → p.Q}

def Prep.view (p : Prep s Ω) (w : Point (Completion (Joint s Ω))) (h : w p.zone) :
    Point p.Q where
  toFun a := w (p.cell a)
  map_inf' a b := by rw [p.cell_inf,InfHomClass.map_inf]
  map_sup' a b := by rw [p.cell_sup,SupHomClass.map_sup]
  map_top' := by rw [p.cell_top]; exact propext (iff_true_intro h)
  map_bot' := by rw [p.cell_bot,BotHomClass.map_bot]

theorem Prep.Read.view {u : p.Q} (d : p.Read B u)
    {w : Point (Completion (Joint s Ω))} (h : w p.zone) :
    w B ↔ p.view w h u := by
  change w B ↔ w (p.cell u)
  unfold Read at d
  rw [← d,InfHomClass.map_inf]
  exact ⟨fun b => ⟨h,b⟩,fun b => b.2⟩

theorem Prep.view_bits (f : ∀ i, p.Read (x i) (a i))
    {w : Point (Completion (Joint s Ω))} (h : w p.zone) :
    pointName x w = pointName a (p.view w h) := by
  funext n
  exact Bool.eq_iff_iff.mpr ((pointName_bit x w n).trans
    (((f n).view h).trans (pointName_bit _ _ n).symm))

theorem Prep.read_of_view {u : p.Q}
    (d : ∀ w : Point (Completion (Joint s Ω)), ∀ h : w p.zone, w B ↔ p.view w h u) :
    p.Read B u := by
  have e : traceSet (p.zone ⊓ B) = traceSet (p.cell u) := by
    rw [trace_inf]
    ext w
    refine ⟨fun t => (d w t.1).mp t.2,fun t => ?_⟩
    have h : w p.zone := (trace_le _ _).mpr (p.cell_zone u) t
    exact ⟨h,(d w h).mpr t⟩
  exact le_antisymm ((trace_le _ _).mp e.le) ((trace_le _ _).mp e.ge)

theorem Prep.read_inWindow (f : ∀ i, p.Read (x i) (a i)) (V : Window) :
    p.Read (inWindow x V) (inWindow a V) := by
  apply Prep.read_of_view
  intro w h
  change w ∈ traceSet (inWindow x V) ↔ p.view w h ∈ traceSet (inWindow a V)
  rw [trace_window,trace_window,mem_preimage,mem_preimage,Prep.view_bits f h]


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
