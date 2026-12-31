import Formalizations.UniversalNull.TemplateSpace
import Formalizations.UniversalNull.UnboundedWitness
import Formalizations.UniversalNull.AddressPull

/-! Put an individual escape on a fixed prefix and an abstract
tail. The prefix uses fixed real addresses. Only the tail addresses
are allowed to vary. -/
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

structure Exhibit (Y : Label.{u} → RealFamily (Completion (Joint s Ω)))
    {p : Prep s Ω} (v : p.Q) {L : Layout.{u}} (A : Address Ω L.active)
    (C : Set Ω) (M : Layout.{u}) (β : Ω) where
  w : EscapeAt Y p v β
  base : Root w.next β A.support C
  tail : RouteIso M.active (w.next.support.after β).graph

variable (z : Exhibit Y v A C M β)

def Exhibit.addr : Address Ω M.active := ⟨_,z.tail⟩

theorem MarkSupport.ext (S T : MarkSupport Ω) (e : S.sites = T.sites) : S = T := by
  cases S; cases T; congr

theorem Exhibit.pair : A.support.Pair z.addr.support z.w.next.support := by
  have e := MarkSupport.ext _ _ z.base.support
  rw [← e]
  exact z.w.next.support.split β

def Exhibit.iso := A.join z.addr z.pair
def Exhibit.diagram := z.w.next.diagram.along z.iso.go
theorem Exhibit.good : z.diagram.Good := z.w.next.good.along z.iso.go

theorem Exhibit.sound : z.w.next.tags.Sound z.diagram (Sum.elim A.loc z.addr.loc) :=
  Address.join_sound z.pair

include z in
theorem Exhibit.low (i : L.slots) : A.loc i < β := by
  have e : (A.mark i).1 ∈ A.support.sites := (A.iso.index i).property.1
  rw [← z.base.support] at e
  exact e.2

theorem Exhibit.high (i : M.slots) : β ≤ z.addr.loc i :=
  (z.tail.index i).property.1.2

theorem Exhibit.shared {t} (h : t ∈ C) : t ∈ z.w.next.tags.dom ∧ t < β := by
  rw [← z.base.tags] at h
  exact h

theorem Exhibit.private_tag {t} (h : t ∈ z.w.next.tags.dom) (l : t ∉ C) : β ≤ t :=
  le_of_not_gt fun a => l (z.base.tags ▸ (show t ∈ z.w.next.lowTags β from ⟨h,a⟩))

include z in
theorem Exhibit.first : ∃ i, M.active.First i := by
  let t := z.w.next.support.after β
  have h : z.w.j.val.1 ∈ t.sites := ⟨z.w.j.property.1,z.w.high.le⟩
  obtain ⟨u,⟨x,m,rfl⟩,least⟩ := wellFounded_lt.has_min (Prod.fst '' t.sites)
    ⟨_,mem_image_of_mem _ h⟩
  let i : t.sites := ⟨x,m⟩
  have p := t.first i (fun j k => le_of_not_gt (least _ (mem_image_of_mem _ k)))
  obtain ⟨r,e⟩ := z.tail.index.surjective (t.head i)
  rw [← e] at p
  exact ⟨r,(z.tail.main r).mpr p.main,fun j n => (z.tail.prior r j).mpr
    (p.least _ (z.tail.index.injective.ne n))⟩

theorem Exhibit.fresh : ∃ i : M.slots, ∃ m : M.active.main i,
    z.diagram.later.Fresh i m z.w.point := by
  obtain ⟨i,h,m,t⟩ := z.iso.pull_new z.w.fresh
  cases i with
  | inl i =>
    have k : z.w.next.support.loc (z.iso.index (.inl i)) < β := z.low i
    rw [h] at k
    exact (z.w.high.not_ge k.le).elim
  | inr i => exact ⟨i,m,Diagram.fresh_of_new (D := z.diagram.later) (i := i) (k := m) t⟩

def Exhibit.colours : DiagramInk z.diagram := Diagram.ink z.good

def Exhibit.code (f : Label.{u} → Ω) : WitnessTable s L M where
  diagram := z.colours.code
  point n := z.colours.outer (z.w.point n)
  part := z.w.part
  common t := z.colours.outer (z.w.next.tags.val (f t))


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
