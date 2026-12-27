import InfinitaryCombinatorics.Constructible.MorassTwoLinkedLift
import InfinitaryCombinatorics.Constructible.MorassTwoNativeExposure

/-! # The column graph in the final drawing

All values use the same drawing of the lifted diagram. The graph test
identifies the column map and the represented horizontal arrow in both
directions, including their exact domains.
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
variable (C : Drawing E D H θ)
variable {p J K T N S R : M.Domain}

def readsColumns (p J K T : M.Domain) : Prop :=
  ∀ i, M.mem i J → ∀ e : Arrow C.native, Rd_entry_d i (E.point e.src) p →
    Rd_entry_d (E.point e.src) (C.code e) K → ∀ u v, AtColumn_d T i u v ↔
      ∃ x ∈ C.native.L e.src, u = E.point x ∧ v = E.point (e.fn x)

theorem reads_columns_iff (nh : M.mem N (E.val H)) (arrows : LimitArrows_d D N S R K) :
    ReadsColumns_d p J K T ↔ C.readsColumns p J K T := by
  constructor
  · intro h i m e r t u v
    rw [← h i m _ _ r t]
    exact ⟨C.code_pair e,fun ⟨_,a,b,c⟩ => b.symm ▸ c.symm ▸ C.rep_code e _ a⟩
  intro h i m a f r t u v
  have l := (arrows.2.1 _ _ t).2
  obtain ⟨j,rfl⟩ := E.points nh
  obtain ⟨k,_,rfl⟩ := E.below l.1
  obtain ⟨e,d,_,rfl⟩ := C.decode_leg l
  obtain rfl := d
  rw [h i m e r t]
  refine ⟨C.code_pair e,?_⟩
  rintro ⟨x,a,rfl,rfl⟩
  exact C.rep_code e x a

theorem linked {κ F U B Q : M.Domain} (nh : M.mem N (E.val H))
    (h : LinkedRow_d κ F U p N J S R B D Q K) :
    ∃ w A T, Cell_d D N w A ∧ Cell_d Q N w T ∧ ColumnRank_d F U p T w ∧
      C.readsColumns p J K T := by
  obtain ⟨e,_,_,_,d,t,col,r⟩ := h
  exact ⟨_,_,_,d,t,col,(C.reads_columns_iff nh e.1.2.1).mp r⟩

end Drawing
end InfinitaryCombinatorics.Constructible
