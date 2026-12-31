import Formalizations.UniversalNull.PrefixGap
import Formalizations.UniversalNull.CombinePetals

/-! Join a prefix to a suffix without imposing any state in the gap.
It suffices to control the paths actually crossing it. -/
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

variable {J : Type u} {F : Routes J} (D : Diagram s G Q)
    {V : Diagram s F Q'} (b : DiagramBase V Q)

structure Diagram.Safe : Prop where
  main : ∀ i p, ((D.top i p).thenMap b.start).Strict
  ends : ∀ e i p, ((D.top i p).thenMap (b.a e)).Strict

theorem Diagram.safe_stack (g : D.Good) (v : V.Good) (t : D.Safe b) :
    (D.stack b).Good where
  charged := v.charged
  terminal := by rintro (i|i); exact g.terminal i; exact v.terminal i
  size := v.size
  small := by rintro (i|i); exact g.small i; exact v.small i
  main := by rintro (i|i) a; exact t.main i a; exact v.main i a
  seen := by
    rintro (e|e) (i|i) a
    · exact g.seen e i a
    · exact False.elim a
    · exact t.ends e i a
    exact v.seen e i a

variable {D b}

theorem Diagram.Safe.of_map {A : Diagram s (G.stack F) W}
    (g : A.Good) (m : DiagramMap A (D.stack b)) : D.Safe b :=
  ⟨fun i p => Endpoint.lift_strict (m.main (.inl i) p) (g.main _ _),
    fun e i p => Endpoint.lift_strict (m.seen (.inr e) (.inl i) p) (g.seen _ _ _)⟩

variable {K : Type u} {H : Routes K} {Z : Diagram s (F.stack H) Q'}
    {c : DiagramBase Z Q}

theorem Diagram.Safe.merge (a : D.Safe (c.pull Sum.inl)) (b : D.Safe (c.pull Sum.inr)) :
    D.Safe c where
  main := a.main
  ends := by rintro (e|e); exact a.ends e; exact b.ends e


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
