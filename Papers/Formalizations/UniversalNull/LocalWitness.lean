import Formalizations.UniversalNull.NameFamily
import Formalizations.UniversalNull.BoundedReading
import Formalizations.UniversalNull.EscapingCut

/-! Pass from a family in the final completion to an escape name
in a single small top. The original condition and the entire list
are kept during this passage. -/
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

variable {A : RealFamily (Completion (Joint s Ω))} {v : p.Q}

def Prep.Member (p : Prep s Ω) (A : RealFamily (Completion (Joint s Ω)))
    (v : p.Q) (a : ℕ → p.Q) :=
  p.cell v ≤ A.val (p.cell ∘ a)

theorem Prep.Read.recover (d : p.Read B v) : p.cell v ≤ B := d.ge.trans inf_le_right

theorem Prep.member_of_read (d : p.Read B v) (f : ∀ n, p.Read (x n) (a n))
    (k : B ≤ A.val x) : p.Member A v a := by
  have eq : ∀ n, p.zone ⊓ x n = p.zone ⊓ (p.cell ∘ a) n :=
    fun n => (f n).trans (p.read_cell _).symm
  exact d.ge.trans ((inf_le_inf_left _ k).trans ((A.agree eq).le.trans inf_le_right))

theorem Prep.Member.replace (d : p.Member A v a) (e : ∀ n, v ⊓ a n = v ⊓ b n) :
    p.Member A v b := by
  have g (n) : p.cell v ⊓ (p.cell ∘ a) n = p.cell v ⊓ (p.cell ∘ b) n := by
    rw [Function.comp_apply,Function.comp_apply,← p.cell_inf,← p.cell_inf,e n]
  exact (inf_eq_left.mpr d).ge.trans ((A.agree g).le.trans inf_le_right)

theorem Prep.Member.up (d : p.Member A v a) (h : q ≤ p) :
    q.Member A ((Prep.up h).map v) ((Prep.up h).map ∘ a) :=
  Prep.member_of_read ((p.read_cell v).up h) (fun n => (p.read_cell (a n)).up h) d

theorem Prep.Read.disjoint (d : p.Read B v) {t : p.Q} (g : p.Read C t) (l : B ⊓ C = ⊥) :
    v ⊓ t = ⊥ := (d.inf g).unique (by rw [l]; exact p.read_bot)

variable {j : p.support.nodes} {k : p.support.graph.main j}

def Prep.listed (p : Prep s Ω) (j : p.support.nodes) (k : p.support.graph.main j) :=
  (p.diagram.cut j).atTop (p.diagram.top j k)

def Prep.digits (p : Prep s Ω) (j : p.support.nodes) (k : p.support.graph.main j) :=
  (p.diagram.cut j).testAt (p.diagram.top j k)

theorem Prep.listed_up (h : q ≤ p) (i : p.support.graph.items j) :
    (p.listed j k i).up (Prep.up h).map =
      q.listed (MarkSupport.embed (Prep.sites h) j) k i :=
  ((Prep.arrow h).act.mark j).atTop _ ((Prep.arrow h).act.main j k).comm i

theorem Prep.digits_up (h : q ≤ p) :
    (p.digits j k).up (Prep.up h).map =
      q.digits (MarkSupport.embed (Prep.sites h) j) k :=
  ((Prep.arrow h).act.mark j).testAt _ ((Prep.arrow h).act.main j k).comm

theorem Prep.get_escape (room : Room Ω) (watch : p.Read B v)
    {U : p.support.graph.items j → BoundedHull (Completion (Joint s Ω))}
    (read : ∀ i, p.ReadBounded (U i) (p.listed j k i))
    {b₀ : WindowBound (Completion (Joint s Ω))} (common : ∀ i, (U i).bound = b₀)
    (cover : ∀ y, B ⊓ A.val y ≤ ⨆ i, (U i).shell.belongs y)
    (e : A.Evades b₀ B) :
    ∃ q, ∃ h : q ≤ p, ∃ a : ℕ → q.Q,
      let i := MarkSupport.embed (Prep.sites h) j
      let t := (Prep.up h).map v
      (q.diagram.cut i).Escape (q.diagram.top i k) t a ∧ q.Member A t a := by
  obtain ⟨d,test⟩ := p.put_digits (p.digits j k)
  obtain ⟨x,inside,out⟩ := e.witness d
  obtain ⟨q,h,a,ha⟩ := Prep.read_countable room x p
  let j' := MarkSupport.embed (Prep.sites h) j
  have u (i) : q.ReadBounded (U i) (q.listed j' k i) := by
    rw [← Prep.listed_up h]
    exact (read i).up h
  have t : q.ReadDigits d (q.digits j' k) := by
    rw [← Prep.digits_up h]
    exact test.up h
  refine ⟨q,h,a,⟨?_,?_⟩,
    Prep.member_of_read (watch.up h) ha inside⟩
  · exact (watch.up h).mono (Prep.read_iSup fun i => (u i).1.member ha)
      ((inf_eq_left.mpr inside).ge.trans (cover x))
  intro i
  have l := (u i).2
  rw [common i] at l
  exact (watch.up h).disjoint (t.bounded l ha) out


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
