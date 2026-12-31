import Formalizations.UniversalNull.HighListing
import Formalizations.UniversalNull.CountableSelection

/-! A counterexample to nullity would give an escape with a
countable colour set above every ordinal, below the original
condition. The colour set may at this stage depend on the escape. -/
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

variable {Y : Label.{u} → RealFamily (Completion (Joint s Ω))}

structure EscapeAt (Y : Label.{u} → RealFamily (Completion (Joint s Ω)))
    (p : Prep s Ω) (v : p.Q) (β : Ω) where
  next : Prep s Ω
  le : next ≤ p
  j : next.support.nodes
  main : next.support.graph.main j
  high : β < next.support.loc j
  point : ℕ → next.Q
  part : Set Label.{u}
  count : part.Countable
  member : next.Member (RealFamily.part Y part) ((Prep.up le).map v) point
  fresh : (next.diagram.cut j).New (next.diagram.top j main) ((Prep.up le).map v) point

theorem Prep.unbounded_witness (large : 𝔠 < Order.cof Ω) (watch : p.Read B v)
    (U : Label.{u} → BoundedHull (Completion (Joint s Ω)))
    {b₀ : WindowBound (Completion (Joint s Ω))} (common : ∀ i, (U i).bound = b₀)
    (inU : ∀ i y, B ⊓ (Y i).val y ≤ (U i).shell.belongs y)
    (e : (RealFamily.union Y).Evades b₀ B) (β : Ω) :
    Nonempty (EscapeAt Y p v β) := by
  have room := room_of_cof large
  obtain ⟨q,h,c,d⟩ := Prep.read_boundeds room label_size.le U p
  obtain ⟨r,f,j,k,l,m,b⟩ := Prep.high_list large q β c
  let H (z) := U (m.symm z)
  have a (z) : r.ReadBounded (H z) (r.listed j k z) := by
    obtain ⟨i,rfl⟩ := m.surjective z
    rw [b]
    unfold H
    rw [m.symm_apply_apply]
    exact (d i).up f
  have cover (y) : B ⊓ (RealFamily.union Y).val y ≤ ⨆ i, (H i).shell.belongs y := by
    change B ⊓ (⨆ i, (Y i).val y) ≤ _
    rw [inf_iSup_eq]
    refine iSup_le fun i => (inU i y).trans (le_iSup_of_le (m i) ?_)
    rw [show H (m i) = U i from congrArg U (m.symm_apply_apply i)]
  obtain ⟨t,u,x,w,count,member,new⟩ :=
    Prep.fresh_member room label_size.le (watch.up (f.trans h))
      (Nonempty.map m inferInstance) a (fun z => common (m.symm z)) cover e
  dsimp only at new
  rw [Prep.up_apply] at member new
  exact ⟨⟨t,u.trans (f.trans h),MarkSupport.embed (Prep.sites u) j,k,l,
    x,w,count,member,new⟩⟩

theorem EscapeAt.read {β : Ω} (e : EscapeAt Y p v β) (w : p.Read B v) :
    e.next.Read B ((Prep.up e.le).map v) :=
  w.up e.le

theorem EscapeAt.positive {β : Ω} (e : EscapeAt Y p v β) (n : v ≠ ⊥) :
    (Prep.up e.le).map v ≠ ⊥ := (Prep.up e.le).pos_map n


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
