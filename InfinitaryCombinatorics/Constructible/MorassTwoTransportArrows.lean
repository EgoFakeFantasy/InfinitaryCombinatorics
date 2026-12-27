import InfinitaryCombinatorics.Constructible.MorassTwoTransportLift
import InfinitaryCombinatorics.Constructible.MorassTwoFlexibleTower
import InfinitaryCombinatorics.Constructible.MorassTwoEntranceGaps

/-! # The union of earlier gaps on a single drawing

The union is taken only over selected maps out of the same source.
The terminal graph and all comparison graphs are decoded on the
given drawing with their original internal codes.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.MorassTwo
open InfinitaryCombinatorics.MorassTwo

universe u v
variable {M : Structure.{v}} {D : M.Domain}
variable {E : Coordinates M} {H θ : E.Axis.{u}}


namespace Drawing
variable {F δ S R U : M.Domain} (C : Drawing E F H θ)

def markedGaps (S R : M.Domain) (i : H.ToType) : Set θ.ToType :=
  {x | ∃ g : Arrow C.native, g.src = i ∧ M.mem (E.point g.dst) S ∧
    Map_d R (E.point i) (E.point g.dst) (C.code g) ∧ x ∈ g.gaps}

theorem later_gap_iff (ctx : CompletedTransport E.zf D δ S R F (E.val H) U)
    {i : H.ToType} (is' : M.mem (E.point i) S) {x : M.Domain} :
    LaterGap_d S R (E.point i) x ↔ ∃ y ∈ C.markedGaps S R i, x = E.point y := by
  constructor
  · rintro ⟨j,js,g,r,a⟩
    obtain ⟨k,rfl⟩ := E.points (H := H) (ctx.front.down ctx.tj (ctx.sub _ js))
    obtain ⟨b,c,d,rfl⟩ := C.decode_leg (ctx.earlier_map is' js r)
    obtain ⟨y,h,e⟩ := (C.arrow_gap_iff b _).mp a
    exact ⟨y,⟨b,c,d.symm ▸ js,d.symm ▸ r,h⟩,e⟩
  rintro ⟨y,⟨g,_,s,m,h⟩,e⟩
  exact ⟨_,s,_,m,(C.arrow_gap_iff g _).mpr ⟨y,h,e⟩⟩

theorem terminal_gaps_iff (ctx : CompletedTransport E.zf D δ S R F (E.val H) U) :
    TerminalGaps_d S R U ↔
    ∀ e : Arrow C.native, E.point e.dst = δ → Rd_entry_d (E.point e.src) (C.code e) U →
      e.gaps = C.markedGaps S R e.src := by
  have eq {e : Arrow C.native} (r : Rd_entry_d (E.point e.src) (C.code e) U) :
      (∀ z, ArrowGap_d (C.code e) z ↔ LaterGap_d S R (E.point e.src) z) ↔
        e.gaps = C.markedGaps S R e.src := by
    have a := C.arrow_gap_iff e
    have b := fun z => C.later_gap_iff ctx (ctx.marked r) (x := z)
    constructor
    · intro h
      ext x
      have t := ((a (E.point x)).symm.trans (h _)).trans (b _)
      constructor
      · intro hx
        obtain ⟨_,l,y⟩ := t.mp ⟨x,hx,rfl⟩
        exact (E.point_inj y).symm ▸ l
      intro hx
      obtain ⟨_,l,y⟩ := t.mpr ⟨x,hx,rfl⟩
      exact (E.point_inj y).symm ▸ l
    intro g z
    rw [a,b,g]
  constructor
  · exact fun h _ _ r => (eq r).mp (h _ _ r)
  intro h i f r
  obtain ⟨x,rfl⟩ := E.points (H := H) (ctx.front.down ctx.tj (ctx.last r).1)
  obtain ⟨z,rfl⟩ := E.points (H := H) ctx.tj
  obtain ⟨e,ex,ez,rfl⟩ := C.decode_leg (ctx.last r)
  obtain rfl := ex
  exact (eq r).mpr (h e (congrArg E.point ez) r)

end Drawing
end InfinitaryCombinatorics.Constructible
