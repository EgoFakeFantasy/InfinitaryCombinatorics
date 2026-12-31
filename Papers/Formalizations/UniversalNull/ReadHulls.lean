import Formalizations.UniversalNull.ReadWindows
import Formalizations.UniversalNull.ReadPoints

/-! Capture an entire small family of final null set codes. The
approximations on the small top satisfy all budget, separation and
increase clauses. -/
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

variable {μ : Measure Bits} {H : NullHull μ (Completion (Joint s Ω))} {L : NullHull μ p.Q}

def Prep.ReadHull (p : Prep s Ω) (H : NullHull μ (Completion (Joint s Ω))) (L : NullHull μ p.Q) :=
  ∀ j n V, p.Read (H.val j n V) (L.val j n V)

theorem Prep.ReadHull.up (d : p.ReadHull H L) (h : q ≤ p) :
    q.ReadHull H (L.up (Prep.up h).map) :=
  fun j n V => (d j n V).up h

theorem Prep.ReadHull.member (d : p.ReadHull H L) (f : ∀ i, p.Read (x i) (a i)) :
    p.Read (H.belongs x) (L.belongs a) :=
  Prep.read_iInf fun j => Prep.read_iSup fun n =>
    Prep.read_iSup fun V => (d j n V).inf (Prep.read_inWindow f V)

theorem Prep.read_hull (h : Room Ω) (H : NullHull μ (Completion (Joint s Ω))) (p : Prep s Ω) :
    ∃ q ≤ p, ∃ L, q.ReadHull H L := by
  letI := countable_windows
  obtain ⟨q,k,e,t⟩ := Prep.read_countable h
    (fun i : ℕ × ℕ × Window => H.val i.1 i.2.1 i.2.2) p
  let r (j n : ℕ) (V : Window) := e (j,n,V)
  have u (j n V) : q.Read (H.val j n V) (r j n V) := t (j,n,V)
  refine ⟨q,k,⟨r,?_,?_,?_,?_⟩,u⟩
  · intro j n
    exact (Prep.read_iSup (u j n)).unique (by rw [H.total]; exact q.read_top)
  · intro j n V W h
    exact ((u j n V).inf (u j n W)).unique (by rw [H.sep _ _ _ _ h]; exact q.read_bot)
  · exact fun j n V h => H.small j n V ((u j n V).nonzero h)
  exact fun j n m k V W h => H.inc j n m k V W (((u j n V).inf (u j m W)).nonzero h)

theorem Prep.read_hulls (h : Room Ω) (size : #I ≤ 𝔠)
    (H : I → NullHull μ (Completion (Joint s Ω))) (p : Prep s Ω) :
    ∃ q ≤ p, ∃ L : I → NullHull μ q.Q, ∀ i, q.ReadHull (H i) (L i) := by
  obtain ⟨q,k,e⟩ := Prep.meet size h (fun i => Prep.read_hull h (H i)) p
  choose t u v w using e
  exact ⟨q,k,fun i => (v i).up (Prep.up (u i)).map,fun i => (w i).up (u i)⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
