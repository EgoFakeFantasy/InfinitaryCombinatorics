import Formalizations.UniversalNull.PetalRoutes
import Formalizations.UniversalNull.InsertionTags

/-! Match the two top maps on their entire common tag domain.
Then extend their union to a full book on the inserted algebra. -/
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

variable [WellFoundedLT Ω] [Nonempty Ω] [NoMaxOrder Ω]

variable {κ : Cardinal.{u}} (c : WideOrder Ω κ)

variable {p q : Prep s Ω} {β γ : Ω}

variable {Y : Label.{u} → RealFamily (Completion (Joint s Ω))} {v : p.Q}
    {L M : Layout.{u}} {A : Address Ω L.active} {C : Set Ω} {α : Ω}

variable {f : Label.{u} → Ω} {t : WitnessTable s L M} {δ : Ω}

variable (a : Cohort Y v A C M f t δ)
    (z : Exhibit Y v A C M β) {i : M.slots} (h : M.active.First i)

variable {a z h} (w : SamplerStage a z h) (j : q ≤ w.stage)

variable (y : Exhibit Y v A C M γ)

variable {y} (b : Petal a q y)

variable (m : DiagramMap (z.born h) ((w.view j).along ((w.frontMap j).stack
      (RouteMap.inl (M.active.wrap (ULift.{u} Empty)) (q.back δ).graph))))

variable (e : y.code f = z.code f)

abbrev SamplerStage.insertBA := ((w.view j).later.atTop.expanded (w.view j).later.focus.frame)

include b in
theorem Petal.coincide (o : m.out = Prep.up j)
    {k : Ω} (l : k ∈ q.tags.dom) (u : k ∈ y.w.next.tags.dom) :
    ∃ r : (z.diagram.later.cut i).X,
      (Exhibit.link e).out.map (y.w.next.tags.val k) =
        (z.diagram.later.firstBase h).start.map r ∧
      q.tags.val k = m.out.map ((z.diagram.commonBirth h z.good).map r) := by
  have g := b.overlap l u
  obtain ⟨d,r,n,p⟩ := w.shared k g
  refine ⟨r,(Exhibit.link_tag e a.covers g).trans n,?_⟩
  rw [o,← p]
  exact (Prep.tags_up j k d).2

theorem Petal.tags (room : Room Ω) (o : m.out = Prep.up j) :
    ∃ r : TagBook Ω (w.insertBA j),
      r.Full ∧ r.Sound (w.view j).completeInsert (b.target w j).loc ∧
      q.tags.Maps r (w.incl j) ∧ y.w.next.tags.Maps r (w.copyIn j m e) := by
  have v := (mk_le_of_injective (w.order j).index.injective).trans q.support.node_size
  obtain ⟨r,F,S,P,T⟩ := z.diagram.insertion_tags h z.good (w.frontMap j) m
    (w.view_good j) M.slot_size v room (w.view_sound j)
    (c := y.w.next.tags.up (Exhibit.link e).out) (x := y.addr.loc)
    (fun k l i p d => Exhibit.link_sound e k l (.inr i) p d)
    (fun i => b.right i)
    (fun _ l u r => b.new_tag w j l u r)
    (fun _ l u => b.coincide w j m e o l u)
  rw [b.position w j]
  exact ⟨r,F,S,P,(TagBook.Maps.up _ _).trans T⟩

def Petal.install (r : TagBook Ω (w.insertBA j)) (F : r.Full)
    (S : r.Sound (w.view j).completeInsert (b.target w j).loc) : Prep s Ω :=
  (b.target w j).install _ ((w.view j).complete_good (w.view_good j)) r F S

theorem Petal.extensions (r : TagBook Ω (w.insertBA j)) (F : r.Full)
    (S : r.Sound (w.view j).completeInsert (b.target w j).loc)
    (P : q.tags.Maps r (w.incl j)) (T : y.w.next.tags.Maps r (w.copyIn j m e)) :
    ∃ k : b.install w j r F S ≤ q, ∃ l : b.install w j r F S ≤ y.w.next,
      (Prep.up k).map = (w.incl j).map ∧ (Prep.up l).map = (w.copyIn j m e).map := by
  have g := (w.view j).complete_good (w.view_good j)
  obtain ⟨k,k'⟩ := Address.extension g F S (b.retain w j) (w.retain_map j) P
  obtain ⟨l,l'⟩ := Address.extension g F S (b.receive w j) (w.receive_map j m e) T
  exact ⟨k,l,k',l'⟩

theorem SamplerStage.copy_bits :
    (w.copyIn j m e).map ∘ y.w.point = (w.entrance j m).map ∘ z.w.point :=
  funext fun n => congrArg (w.entrance j m).map (Exhibit.link_point e n)

theorem SamplerStage.top (o : m.out = Prep.up j) :
    (w.view j).later.atTop.map.comp (m.mark (.inr none)).arrow.y = (Prep.up j).map := by
  rw [← o]
  apply CompleteLatticeHom.ext
  intro x
  exact ((m.main (.inr none) True.intro).comm x).symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
