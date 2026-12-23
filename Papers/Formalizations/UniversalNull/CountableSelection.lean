import Formalizations.UniversalNull.LocalWitness
import Formalizations.UniversalNull.Growth

/-! Local countable selection for a point in a union. This uses
the charge of the one small top that captures all the membership
values. No chain condition on the preparation is used. -/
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

def RealFamily.part {ι : Type*} (A : ι → RealFamily Q) (t : Set ι) :=
  RealFamily.union (fun i : t => A i)

theorem Charged.subjoin (c : Charged Q) (w : I → Q) :
    ∃ t : Set I, t.Countable ∧ (⨆ i, w i) ≤ ⨆ i : t, w i.val := by
  obtain ⟨f,e⟩ := c.countable_join w
  let t : Set I := ⋃ n, (f n : Set I)
  refine ⟨t,countable_iUnion fun n => (f n).countable_toSet,?_⟩
  rw [← e]
  exact iSup_le fun n => Finset.sup_le fun i hi =>
    le_iSup (fun j : t => w j.val) ⟨i,mem_iUnion.mpr ⟨n,hi⟩⟩

variable {Y : I → RealFamily (Completion (Joint s Ω))}

theorem Prep.Member.select (room : Room Ω) (size : #I ≤ 𝔠)
    (e : p.Member (RealFamily.union Y) v a) :
    ∃ q, ∃ h : q ≤ p, ∃ t : Set I, t.Countable ∧
      q.Member (RealFamily.part Y t) ((Prep.up h).map v) ((Prep.up h).map ∘ a) := by
  let z := p.cell ∘ a
  obtain ⟨q,h,r,d⟩ := Prep.read_many room size (fun i => (Y i).val z) p
  obtain ⟨t,c,u⟩ := q.good.charged.subjoin r
  have f : q.Read ((RealFamily.union Y).val z) (⨆ i, r i) := Prep.read_iSup d
  have l : (Prep.up h).map v ≤ ⨆ i : t, r i.val :=
    (((p.read_cell v).up h).mono f e).trans u
  have g : q.Read ((RealFamily.part Y t).val z) (⨆ i : t, r i.val) :=
    Prep.read_iSup fun i : t => d i.val
  refine ⟨q,h,t,c,Prep.member_of_read (q.read_cell _) (fun n => (p.read_cell (a n)).up h) ?_⟩
  exact (q.cell_mono l).trans g.recover

variable {j : p.support.nodes} {k : p.support.graph.main j}

def CutMark.New {L : Type u} (P : CutMark s L) (o : Endpoint P.Y Q) (w : Q) (b : ℕ → Q) :=
  Nonempty L ∧ ∃ a, (P.Escape o w a ∨ Growth (P.testAt o) w a) ∧ b = P.padded o w a

theorem CutMark.New.up {L : Type u} {P T : CutMark s L} {o : Endpoint P.Y Q}
    {o' : Endpoint T.Y R} {w : Q} {b : ℕ → Q} (u : P.New o w b)
    (m : CutMap P T) (f : Endpoint Q R)
    (k : ∀ y, f.map (o.map y) = o'.map (m.arrow.y y)) :
    T.New o' (f.map w) (f.map ∘ b) := by
  obtain ⟨n,a,d,rfl⟩ := u
  exact ⟨n,_,d.imp (m.escape f k) (m.growth f k),m.padded f k⟩

theorem Diagram.fresh_of_new {i : I} {k : G.main i} {w : Q} {b : ℕ → Q}
    (e : (D.cut i).New (D.top i k) w b) : D.Fresh i k b := by
  obtain ⟨n,a,d,rfl⟩ := e
  rcases d with r|r
  · exact Diagram.escape_fresh n r
  exact Diagram.growth_fresh (D := D) (j := k) n r

theorem Prep.fresh_member (room : Room Ω) (size : #I ≤ 𝔠) (watch : p.Read B v)
    (listed : Nonempty (p.support.graph.items j))
    {U : p.support.graph.items j → BoundedHull (Completion (Joint s Ω))}
    (read : ∀ i, p.ReadBounded (U i) (p.listed j k i))
    {b₀ : WindowBound (Completion (Joint s Ω))} (common : ∀ i, (U i).bound = b₀)
    (cover : ∀ y, B ⊓ (RealFamily.union Y).val y ≤ ⨆ i, (U i).shell.belongs y)
    (e : (RealFamily.union Y).Evades b₀ B) :
    ∃ r, ∃ h : r ≤ p, ∃ a : ℕ → r.Q, ∃ t : Set I, t.Countable ∧
      r.Member (RealFamily.part Y t) ((Prep.up h).map v) a ∧
      let i := MarkSupport.embed (Prep.sites h) j
      (r.diagram.cut i).New (r.diagram.top i k) ((Prep.up h).map v) a := by
  obtain ⟨q,h,x,d,z⟩ := Prep.get_escape room watch read common cover e
  let i := MarkSupport.embed (Prep.sites h) j
  let o := q.diagram.top i k
  let y := (q.diagram.cut i).padded o ((Prep.up h).map v) x
  have m : q.Member (RealFamily.union Y) ((Prep.up h).map v) y :=
    z.replace (fun n => (combineBits_yes _ _ _ n).symm)
  obtain ⟨r,u,t,c,b⟩ := m.select room size
  refine ⟨r,u.trans h,(Prep.up u).map ∘ y,t,c,?_,?_⟩
  · rw [← Prep.up_apply]
    exact b
  dsimp only
  rw [← Prep.up_apply]
  have l : (q.diagram.cut i).New o ((Prep.up h).map v) y := ⟨listed,x,.inl d,rfl⟩
  exact l.up ((Prep.arrow u).act.mark i) (Prep.up u) ((Prep.arrow u).act.main i k).comm


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
