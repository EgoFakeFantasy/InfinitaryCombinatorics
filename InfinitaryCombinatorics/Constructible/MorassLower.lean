import InfinitaryCombinatorics.Constructible.MorassRepresentation
import MorassLowerDiagram

/-! # Native lower diagrams and completion from partial branches

The lower diagram has index type α.ToType and no terminal row.
All bounds, prescriptions and size comparisons refer to the same
model as the code. Only after completion do we use the successor
cardinal computed there.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square

universe u v
variable {M : Structure.{v}} {α θ : Ordinal.{u}} {D : M.Domain}
variable {E : Ordinals.{u,v} M}

/-- A native diagram with one internal code for all levels and maps below α. -/
def NativeLower (E : Ordinals.{u,v} M) (α : Ordinal.{u}) (D : M.Domain) : Prop :=
  ∃ N : MorassDiagram α.ToType α.ToType, ∃ C : Chart E D α α, C.Presents N ∧
    ∀ i, ∃ δ < α, C.width i = E.val δ

theorem lower_iff :
    NativeLower E α D ↔ Diagram_d D (E.val α) ∧ NarrowLevels_d D (E.val α) (E.val α) := by
  constructor
  · rintro ⟨N,C,p,b⟩
    refine ⟨C.native_iff.mpr ⟨N,p⟩,?_⟩
    intro x m w A c
    obtain ⟨i,rfl⟩ := E.points m
    obtain ⟨δ,l,e⟩ := b i
    rw [(C.table.eq m c (C.cell i)).1,e]
    exact E.into l
  rintro ⟨d,b⟩
  choose w B c using fun i : α.ToType => d.1.cell (E.point_mem i)
  have sub i : M.MemberSubset (w i) (E.val α) :=
    (E.ordinal α).transitive _ (b _ (E.point_mem i) _ _ (c i))
  let C : Chart E D α α :=
    ⟨w,B,d.1,c,fun i => (d.row (E.point_mem i) (c i)).1,sub,
      fun {i j _} ij r => ((d.row (E.point_mem j) (c j)).map (E.point_lt.mpr ij) (c i) r).fn⟩
  obtain ⟨N,p⟩ := C.native_iff.mp d
  exact ⟨N,C,p,fun i => (E.members α _).mp (b _ (E.point_mem i) _ _ (c i))⟩

namespace Universe

theorem native_lower (h : RegularInL α) (R S : L.{u}.Domain) :
    ∃ D, NativeLower inner α D ∧ Inclusions_d D (inner.val α) ∧
      Policy_d R D (inner.val α) ∧
      ∀ j, L.mem j (inner.val α) → Realized_d (inner.val α) R S D j := by
  obtain ⟨D,ctx,w,r⟩ := h.base.lower_diagram R S (inner.ordinal α) (fun _ m => m)
  exact ⟨D,lower_iff.mpr ⟨ctx.diag,w⟩,r⟩

theorem native_of_prescriptions (h : RegularInL α) (t : SuccessorInL α θ)
    {D U : L.{u}.Domain} (b : NativeLower inner α D)
    (r : Separated_d D (inner.val α) U)
    (large : ¬ L.CardinalLessOrEqual (pairs innerZF) U (inner.val α)) :
    NativeMorass inner α θ := by
  obtain ⟨d,w⟩ := lower_iff.mp b
  obtain ⟨B,_,_,a⟩ := r.complete h.base ((successor_iff _ _).mpr t) d w large
  exact native_iff_realized.mpr ((morass_iff h t).mpr ⟨B,a⟩)

end Universe

end InfinitaryCombinatorics.Constructible
