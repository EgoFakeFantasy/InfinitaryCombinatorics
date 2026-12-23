import Formalizations.UniversalNull.ShortJoin
import Formalizations.UniversalNull.OrdinaryUnion
import Formalizations.UniversalNull.EncodedUnions

/-! Above every ordinal a fresh member of a hypothetical cover can be
selected without changing the initial positive Boolean test. A
countable part of the cover suffices for that one member. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Ω : Type u} [LinearOrder Ω]
variable {p q : Prep s Ω} {v : p.Q} {B : Completion (Joint s Ω)}

structure HighMember (X : I → RealFamily (Completion (Joint s Ω))) (p : Prep s Ω)
    (v : p.Q) (β : Ω) where
  next : Prep s Ω
  le : next ≤ p
  j : next.support.nodes
  main : next.support.graph.main j
  high : β < next.support.loc j
  point : ℕ → next.Q
  part : Set I
  count : part.Countable
  member : next.Member (RealFamily.part X part) ((Prep.up le).map v) point
  fresh : (next.diagram.cut j).New (next.diagram.top j main) ((Prep.up le).map v) point

theorem positive_ordinary_test [WellFoundedLT Ω] [Nonempty Ω] [NoMaxOrder Ω] (room : Room Ω) (pos : B ≠ ⊥) :
    ∃ w ≤ B, w ≠ ⊥ ∧ (RealFamily.union (oldNullFamily s Ω)).Evades (ordinaryBound s Ω) w := by
  letI := s.diffuse
  by_contra e
  apply pos
  apply ordinary_union_full (s := s) room
  apply RealFamily.null_of_no_escape _ (WindowBound.constant_diffuse _ _)
  exact fun t h a => Classical.byContradiction fun n => e ⟨t,h,n,a⟩

variable {X : I → RealFamily (Completion (Joint s Ω))}

theorem high_member (large : 𝔠 < Order.cof Ω) (read : p.Read B v)
    {Y : Label.{u} → RealFamily (Completion (Joint s Ω))}
    {b₀ : WindowBound (Completion (Joint s Ω))}
    (null : ∀ i, (Y i).NullAt b₀ B)
    (cover : ∀ y, B ⊓ (RealFamily.union Y).val y ≤ (RealFamily.union X).val y)
    (e : (RealFamily.union Y).Evades b₀ B)
    (β : Ω) : Nonempty (HighMember X p v β) := by
  choose H a b using null
  obtain ⟨w⟩ := Prep.unbounded_witness large read H a b e β
  have hit : w.next.cell ((Prep.up w.le).map v) ≤
      (RealFamily.union Y).val (w.next.cell ∘ w.point) :=
    w.member.trans (iSup_le fun i : w.part => le_iSup (fun j => (Y j).val _) i.val)
  have k := (le_inf (w.read read).recover hit).trans (cover _)
  obtain ⟨r,u,T,d,g⟩ := Prep.select_any (X := X) (a := w.point) (room_of_cof large) k
  refine ⟨⟨r,u.trans w.le,MarkSupport.embed (Prep.sites u) w.j,w.main,w.high,
    (Prep.up u).map ∘ w.point,T,d,?_,?_⟩⟩
  · rw [← Prep.up_apply]
    exact g
  rw [← Prep.up_apply]
  exact w.fresh.up ((Prep.arrow u).act.mark w.j) (Prep.up u)
    ((Prep.arrow u).act.main w.j w.main).comm

theorem HighMember.relabel {β γ : Ω} (w : HighMember X p v β) (l : γ ≤ β)
    (f : Label.{u} → I) (k : w.part ⊆ range f) :
    Nonempty (EscapeAt (X ∘ f) p v γ) := by
  choose g h using fun i : w.part => k i.property
  refine ⟨⟨w.next,w.le,w.j,w.main,l.trans_lt w.high,w.point,range g,
    ?_,?_,w.fresh⟩⟩
  · letI := w.count.to_subtype
    exact countable_range g
  apply le_trans w.member
  change (⨆ i : w.part, (X i.val).val _) ≤ ⨆ a : range g, (X (f a.val)).val _
  refine iSup_le fun i => le_iSup_of_le ⟨g i,mem_range_self i⟩ ?_
  dsimp only
  rw [h i]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
