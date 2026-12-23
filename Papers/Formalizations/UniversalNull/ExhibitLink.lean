import Formalizations.UniversalNull.Cohort

/-! Equal tables give actual isomorphisms. The resulting maps carry
every bit of the witness and every old tag, not just their marginals. -/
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

variable (z : Exhibit Y v A C M β) (y : Exhibit Y v A C M γ)

variable {z y} (e : z.code f = y.code f)

def Exhibit.link : DiagramMap z.diagram y.diagram :=
  DiagramInk.map (c := z.colours) (d := y.colours) (congrArg WitnessTable.diagram e) z.good

theorem Exhibit.link_point (n : ℕ) :
    (Exhibit.link e).out.map (z.w.point n) = y.w.point n :=
  DiagramInk.image (c := z.colours) (d := y.colours)
    (congrArg WitnessTable.diagram e) z.good (congrArg (fun h => h.point n) e)

theorem Exhibit.link_tag (k : C ⊆ range f) {i : Ω} (h : i ∈ C) :
    (Exhibit.link e).out.map (z.w.next.tags.val i) = y.w.next.tags.val i := by
  obtain ⟨j,rfl⟩ := k h
  exact DiagramInk.image (c := z.colours) (d := y.colours)
    (congrArg WitnessTable.diagram e) z.good (congrArg (fun h => h.common j) e)

include e in
theorem Exhibit.link_part : z.w.part = y.w.part := congrArg WitnessTable.part e

theorem Exhibit.link_sound : (z.w.next.tags.up (Exhibit.link e).out).Sound
    y.diagram (Sum.elim A.loc z.addr.loc) :=
  TagBook.Sound.up _ z.sound (Exhibit.link e)

variable (z) (a : Cohort Y v A C M f t δ)

include a in
theorem Exhibit.original :
    ∃ d : RouteMap p.support.graph L.active, p.support.address.Matches A d ∧
      ∃ m : DiagramMap p.diagram (z.diagram.earlier.along d),
        p.tags.Maps z.w.next.tags m.out := by
  obtain ⟨d,k,r⟩ := Address.index_map z.pair a.orig
  have w : p.diagram.Placed z.w.next.diagram
      ((d.thenMap (RouteMap.inl L.active M.active)).thenMap z.iso.go) (Prep.up z.w.le) := by
    rw [show z.iso = A.join z.addr z.pair from rfl,r]
    exact ⟨(Prep.arrow z.w.le).act,rfl⟩
  obtain ⟨m,u⟩ := w
  exact ⟨d,k,m,u.symm ▸ Prep.tags_up z.w.le⟩

include a in
theorem Exhibit.root_birth {i : M.slots} (h : M.active.First i) (room : Room Ω) :
    ∃ d : TagBook Ω (z.diagram.later.bud h (z.good.pull Sum.inr)).Y,
      d.Full ∧ d.Sound (z.diagram.birth h z.good) (Sum.elim A.loc (fun _ => δ)) ∧
      (∀ j ∈ C, j ∈ d.dom ∧ ∃ u, z.w.next.tags.val j =
        (z.diagram.later.firstBase h).start.map u ∧
          d.val j = (z.diagram.commonBirth h z.good).map u) ∧
      ∃ r : RouteMap p.support.graph L.active, p.support.address.Matches A r ∧
      ∃ m : DiagramMap p.diagram ((z.diagram.birth h z.good).earlier.along r),
        p.tags.Maps d m.out := by
  have b (j) (l : j ∈ C) : j < z.addr.loc i := (z.shared l).2.trans_le (z.high i)
  obtain ⟨d,u,w,k⟩ := z.diagram.birth_tags h z.good room M.slot_size L.slot_size
    z.sound C (fun _ hj => (z.shared hj).1) b δ
  obtain ⟨r,l,m,s⟩ := z.original a
  obtain ⟨n,o⟩ := z.diagram.keep_original h z.good m p.full z.sound s
    (fun j hj => b j (a.tags hj)) (d := d) (fun j hj => k j (a.tags hj))
  exact ⟨d,u,w,k,r,l,n,o⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
