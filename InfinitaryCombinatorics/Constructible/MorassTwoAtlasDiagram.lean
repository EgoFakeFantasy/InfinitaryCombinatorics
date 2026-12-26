import MorassTwoAtlasLaw
import MorassTwoLastTable
import InfinitaryCombinatorics.Constructible.MorassTwoSuffix

/-! # From a covering family of pieces to a native lower diagram

The lower diagram is obtained from the atlas. Only the ordinal
rows and the function graphs are supplied on the target side.
The same codes read the upper family and all proper pieces.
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
variable {J : E.Axis.{u}} {N U V : M.Domain}

namespace Drawing.ReadsFamily
variable {C : Drawing E D H θ} {S : Stages C.native J.ToType}
variable (r : C.ReadsFamily U S.θ S.F)
include r

theorem proper_piece_iff (i : J.ToType) (x y : H.ToType) (m : M.Domain) :
    Piece_d D U V (E.val H) (E.point i) (E.point x) (E.point y) m ↔
      x < S.θ i ∧ Rd_entry_d (E.point i) m V ∧
        ∃ f : Embedding C.native x y, C.Reads m f := by
  constructor
  · rintro ⟨_,⟨_,_,c,l⟩,t,h⟩
    exact ⟨E.point_lt.mp (r.width c ▸ l),t,C.read_embedding h⟩
  rintro ⟨l,t,_,h⟩
  obtain ⟨_,c⟩ := r.cell i
  exact ⟨E.point_mem y,⟨_,_,c,E.point_lt.mpr l⟩,t,h.embedding⟩

end Drawing.ReadsFamily

namespace Coordinates
variable (E : Coordinates M)
variable {H J : E.Axis.{u}}

def DrawnAtlas (H J : E.Axis.{u}) (D U V : M.Domain) : Prop :=
  ∃ P : E.Axis.{u}, ∃ C : Drawing E D H P, ∃ S : Stages C.native J.ToType,
    C.ReadsFamily U S.θ S.F ∧ S.HasSuffixes ∧
    ∀ (i : J.ToType) (x y : H.ToType) (m : M.Domain),
      Piece_d D U V (E.val H) (E.point i) (E.point x) (E.point y) m ↔
        x < S.θ i ∧ Rd_entry_d (E.point i) m V ∧
          ∃ f : Embedding C.native x y, C.Reads m f

theorem atlas_drawing_iff (axes : ∀ a, M.IsOrdinal a → ∃ P : E.Axis.{u}, E.val P = a)
    (ctx : SourceAtlas E.zf D N U (E.val J) V (E.val H))
    (le : Le_d N (E.val H)) : GraphRows_d D (E.val H) ↔ E.DrawnAtlas H J D U V := by
  constructor
  · intro rows
    have st : Stage E.zf D (E.val H) := ⟨ctx.target,ctx.diagram rows⟩
    obtain ⟨Y,o,b⟩ := label_space st
    obtain ⟨P,rfl⟩ := axes _ o
    have domain : RowDomain E D H P := ⟨st,fun i => b _ (E.point_mem i)⟩
    have n : NarrowLevels_d U (E.val J) (E.val H) :=
      fun _ jh _ _ c => le.below ctx.target (ctx.bound _ jh _ _ c)
    obtain ⟨S,r⟩ := (domain.picture.stages_iff (J := J) n).mp ctx.data.1
    exact ⟨P,domain.picture,S,r,r.suffixes,r.proper_piece_iff⟩
  rintro ⟨_,C,_⟩
  exact graph_rows C.rows.stage.diag

end Coordinates

theorem Universe.atlas_drawing_in_L {α β : Ordinal.{u}} {D N U V : Universe.L.{u}.Domain}
    (ctx : SourceAtlas Universe.innerZF D N U (Universe.inner.val α) V (Universe.inner.val β))
    (le : Le_d N (Universe.inner.val β)) :
    GraphRows_d D (Universe.inner.val β) ↔ Universe.inner.coordinates.DrawnAtlas
      (Universe.inner.axis β) (Universe.inner.axis α) D U V :=
  Universe.inner.coordinates.atlas_drawing_iff
    (H := Universe.inner.axis β) (J := Universe.inner.axis α) (fun _ o => by
    obtain ⟨γ,rfl⟩ := Universe.inner_ordinals o
    exact ⟨Universe.inner.axis γ,rfl⟩) ctx le

end InfinitaryCombinatorics.Constructible
