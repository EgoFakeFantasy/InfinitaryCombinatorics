import InfinitaryCombinatorics.Constructible.MorassTwoSparseLift
import InfinitaryCombinatorics.Constructible.MorassTwoTransportArrows

/-! # Reading the gap test on the original arrows

Use the same drawing for every incoming arrow. At a positive coordinate
the test asks whether every arrow reaching it has jump values arbitrarily
high below or at that coordinate.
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

def meetsEveryInterval (e : Arrow C.native) (z : θ.ToType) : Prop :=
  ∀ w < z, ∃ x ∈ e.gaps, w < e.fn x ∧ e.fn x ≤ z

def exposed (i : H.ToType) (z : θ.ToType) : Prop :=
  (∃ w, w < z) ∧ ∀ e : Arrow C.native, e.dst = i → ∀ x ∈ C.native.L e.src,
    e.fn x = z → C.meetsEveryInterval e z

theorem gap_limit_iff (e : Arrow C.native) (z : θ.ToType) :
    GapLimit_d (C.code e) (E.point z) ↔ C.meetsEveryInterval e z := by
  constructor
  · intro h w wz
    obtain ⟨_,_,a,b,c,l⟩ := h _ (E.point_lt.mpr wz)
    obtain ⟨x,_,rfl,rfl⟩ := C.code_pair e a
    obtain ⟨y,m,eq⟩ := (C.arrow_gap_iff e _).mp b
    obtain rfl := E.point_inj eq
    refine ⟨x,m,E.point_lt.mp c,?_⟩
    rcases l with p|p
    · exact le_of_eq (E.point_inj p)
    exact le_of_lt (E.point_lt.mp p)
  intro h w wz
  obtain ⟨v,l,rfl⟩ := E.below wz
  obtain ⟨x,m,r,q⟩ := h v l
  refine ⟨_,_,C.rep_code e x m.1,(C.arrow_gap_iff e _).mpr ⟨x,m,rfl⟩,E.point_lt.mpr r,?_⟩
  rcases q.eq_or_lt with t|t
  · exact .inl (congrArg E.point t)
  exact .inr (E.point_lt.mpr t)

theorem exposed_iff (i : H.ToType) (z : θ.ToType) :
    Exposed_d D (E.point i) (E.point z) ↔ C.exposed i z := by
  constructor
  · rintro ⟨⟨_,wz⟩,all⟩
    obtain ⟨w,l,_⟩ := E.below wz
    refine ⟨⟨w,l⟩,?_⟩
    rintro e rfl x m rfl
    exact (C.gap_limit_iff _ _).mp (all _ _ _ (C.leg_code e) (C.rep_code e x m))
  rintro ⟨⟨w,wz⟩,all⟩
  refine ⟨⟨_,E.point_lt.mpr wz⟩,?_⟩
  intro j f x m t
  obtain ⟨k,_,rfl⟩ := E.below m.1
  obtain ⟨e,_,d,rfl⟩ := C.decode_leg m
  obtain ⟨u,a,rfl,h⟩ := C.code_pair e t
  exact (C.gap_limit_iff e z).mpr (all e d u a (E.point_inj h).symm)

end Drawing
end InfinitaryCombinatorics.Constructible
