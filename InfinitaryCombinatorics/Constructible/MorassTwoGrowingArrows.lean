import InfinitaryCombinatorics.Constructible.MorassTwoGrowingLift
import InfinitaryCombinatorics.Constructible.MorassTwoTransportArrows

/-! # Reading all the old entrances on the completed drawing

Only arrows in the graph Q contribute gaps. Every recorded map must have
the prescribed source and end on the drawing. The equality also gives the
internal union law in the reverse direction.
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
variable {Q : M.Domain} (C : Drawing E D H θ)

def entranceUnion (Q : M.Domain) (i : H.ToType) : Set θ.ToType :=
  {x | ∃ s : Arrow C.native, s.src = i ∧ Rd_entry_d (E.point s.dst) (C.code s) Q ∧ x ∈ s.gaps}

theorem gap_union_iff (e : Arrow C.native)
    (rows : ∀ a s, Rd_entry_d a s Q → M.mem a (E.val H) ∧ Map_d D (E.point e.src) a s) :
    GapUnion_d Q (C.code e) ↔ e.gaps = C.entranceUnion Q e.src := by
  have read (z : M.Domain) :
      (∃ a s, Rd_entry_d a s Q ∧ ArrowGap_d s z) ↔
        ∃ x ∈ C.entranceUnion Q e.src, z = E.point x := by
    constructor
    · rintro ⟨a,s,p,g⟩
      obtain ⟨l,m⟩ := rows a s p
      obtain ⟨_,rfl⟩ := E.points (H := H) l
      obtain ⟨d,u,v,rfl⟩ := C.decode_leg m
      obtain ⟨x,h,t⟩ := (C.arrow_gap_iff d z).mp g
      exact ⟨x,⟨d,u,v.symm ▸ p,h⟩,t⟩
    rintro ⟨x,⟨s,_,p,h⟩,t⟩
    exact ⟨_,_,p,(C.arrow_gap_iff s z).mpr ⟨x,h,t⟩⟩
  constructor
  · intro h
    ext x
    have t := ((C.arrow_gap_iff e (E.point x)).symm.trans (h _)).trans (read _)
    constructor
    · intro hx
      obtain ⟨_,m,y⟩ := t.mp ⟨x,hx,rfl⟩
      exact (E.point_inj y).symm ▸ m
    intro hx
    obtain ⟨_,m,y⟩ := t.mpr ⟨x,hx,rfl⟩
    exact (E.point_inj y).symm ▸ m
  intro h z
  rw [C.arrow_gap_iff,read,h]

theorem growing_union {δ X : M.Domain} (e : Arrow C.native)
    (p : GrowingLimit_d D δ (E.point e.src) X Q (C.code e)) (dst : E.point e.dst = δ) :
    e.gaps = C.entranceUnion Q e.src := by
  apply (C.gap_union_iff (Q := Q) e ?_).mp p.2.2.1
  intro a s r
  obtain ⟨_,g⟩ := p.2.2.2 _ _ r
  have h := growingMap_iff.mp g
  exact ⟨C.rows.stage.down (dst ▸ E.point_mem e.dst) h.leg.1,h.src⟩

end Drawing
end InfinitaryCombinatorics.Constructible
