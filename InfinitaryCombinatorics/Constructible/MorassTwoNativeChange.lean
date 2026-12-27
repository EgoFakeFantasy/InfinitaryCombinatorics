import InfinitaryCombinatorics.Constructible.MorassTwoFactorMarks
import InfinitaryCombinatorics.Constructible.MorassTwoLimitChange
import InfinitaryCombinatorics.Constructible.MorassTwoNativeShift
import MorassTwoMarkPullback

/-! # Exact comparison squares in native ordinal coordinates

The physical gap set is exactly the image of the abstract gap
set. The other equivalence expresses both commutation of the square
and the absence of unintended intersections.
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
open InfinitaryCombinatorics.Jensen.Thinning

namespace Ordinals
variable {M : Structure.{v}} {E : Ordinals.{u,v} M} {σ δ β ν α κ : Ordinal.{u}}
variable {om h a i D A N U H F K W R t m g f c : M.Domain}
variable {p : σ.ToType ↪o δ.ToType} {q : σ.ToType ↪o β.ToType}
  {r : δ.ToType ↪o ν.ToType} {s : β.ToType ↪o ν.ToType}

def ExactComparison (p : σ.ToType ↪o δ.ToType) (q : σ.ToType ↪o β.ToType)
    (r : δ.ToType ↪o ν.ToType) (s : β.ToType ↪o ν.ToType) : Prop :=
  (∀ x y, r x = s y ↔ ∃ i, p i = x ∧ q i = y) ∧ orderGaps r = p '' orderGaps q

theorem Represents.mark_pullback (a : E.Represents f p) (b : E.Represents t q)
    (d : E.Represents m r) (e : E.Represents g s) :
    MarkPullback_d t f g m ↔ ∀ x y, r x = s y ↔ ∃ i, p i = x ∧ q i = y := by
  constructor
  · intro h x y
    constructor
    · intro eq
      obtain ⟨_,ix,iy⟩ := h.2 _ _ _ (d.2 x)
        (show Rd_entry_d (E.point y) (E.point (r x)) g by rw [eq]; exact e.2 _)
      obtain ⟨i,rfl,u⟩ := a.pair ix
      exact ⟨i,E.point_inj u.symm,E.point_inj (b.arrow.eq (b.2 i) iy)⟩
    rintro ⟨i,rfl,rfl⟩
    exact E.point_inj (e.arrow.eq (h.1 _ _ _ _ (a.2 i) (b.2 i) (d.2 _)) (e.2 _))
  intro sq
  constructor
  · intro _ _ _ _ ix iz xy
    obtain ⟨i,rfl,rfl⟩ := a.pair ix
    rw [b.arrow.eq iz (b.2 _),d.arrow.eq xy (d.2 _),(sq _ _).mpr ⟨i,rfl,rfl⟩]
    exact e.2 _
  · intro _ _ _ xy zy
    obtain ⟨x,rfl,rfl⟩ := d.pair xy
    obtain ⟨z,rfl,l⟩ := e.pair zy
    obtain ⟨i,rfl,rfl⟩ := (sq _ _).mp (E.point_inj l)
    exact ⟨_,a.2 i,b.2 i⟩

theorem Represents.mark_change (a : E.Represents f p) (b : E.Represents t q)
    (d : E.Represents m r) (e : E.Represents g s) :
    MarkChange_d t f g m ↔ ExactComparison p q r s := by
  constructor
  · intro h
    refine ⟨(a.mark_pullback b d e).mp ⟨h.1,h.2.1⟩,?_⟩
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨_,ix,jump⟩ := h.2.2.2 _ ((d.order_gaps _).mpr hx)
      obtain ⟨i,rfl,u⟩ := a.pair ix
      exact ⟨i,(b.order_gaps _).mp jump,E.point_inj u.symm⟩
    rintro _ ⟨i,l,rfl⟩
    exact (a.fits_marks b d).mp h.2.2.1 _ l
  rintro ⟨sq,gaps⟩
  have k := (a.mark_pullback b d e).mpr sq
  refine ⟨k.1,k.2,(a.fits_marks b d).mpr (fun i l => gaps.symm ▸
    (show p i ∈ p '' orderGaps q from ⟨i,l,rfl⟩)),?_⟩
  intro _ jump
  obtain ⟨_,xy,_⟩ := id jump
  obtain ⟨x,rfl,_⟩ := d.pair xy
  have m₀ := (d.order_gaps _).mp jump
  rw [gaps] at m₀
  obtain ⟨i,l,rfl⟩ := m₀
  exact ⟨_,a.2 i,(b.order_gaps _).mpr l⟩

theorem change_iff {j x y B : M.Domain}
    (st : Stage E.zf D H) (yh : M.mem y H)
    (cx : Cell_d D x (E.val δ) A) (cy : Cell_d D y (E.val ν) B)
    (a : E.Represents f p) (b : E.Represents t q) (e : E.Represents g s) :
    Change_d D U i x f j y g t ↔ ∃ m, ∃ r : δ.ToType ↪o ν.ToType,
      ShiftAction_d D U i x j y m ∧ RangeBound_d D y m ∧
      E.Represents m r ∧ ExactComparison p q r s := by
  constructor
  · rintro ⟨m,v,h,k⟩
    obtain ⟨r,d⟩ := represents_iff.mpr (st.arrow yh cx cy v.2.1)
    exact ⟨m,r,v,h,d,(a.mark_change b d e).mp k⟩
  rintro ⟨m,_,v,h,d,k⟩
  exact ⟨m,v,h,(a.mark_change b d e).mpr k⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
