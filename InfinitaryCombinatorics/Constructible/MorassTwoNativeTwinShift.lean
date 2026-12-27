import InfinitaryCombinatorics.Constructible.MorassTwoNativeShift
import InfinitaryCombinatorics.Constructible.MorassTwoProjectedTwin

/-! # Two jumps on the same native ordinal arrow

Use the true domain of the coded arrow. Both the gap set and the two
specified images are read back from the very same terminal leg.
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

def shiftsTwo (e : Arrow C.native) (x y z w : θ.ToType) : Prop :=
  x < z ∧ y < w ∧ x ∈ C.native.L e.src ∧ z ∈ C.native.L e.src ∧
    e.fn x = y ∧ e.fn z = w ∧ (∀ t < x, t ∈ C.native.L e.src ∧ e.fn t = t) ∧
    ∀ t, t ∈ e.gaps ↔ t = x ∨ t = z

theorem shiftsTwo_iff (e : Arrow C.native) (x y z w : θ.ToType) :
    TwinGap_d (C.code e) (E.point x) (E.point y) (E.point z) (E.point w) ↔
      C.shiftsTwo e x y z w := by
  constructor
  · rintro ⟨a,b,fix,xy,zw,g⟩
    obtain ⟨_,l,r,_⟩ := C.code_pair e xy
    obtain ⟨_,m,s,_⟩ := C.code_pair e zw
    obtain rfl := E.point_inj r
    obtain rfl := E.point_inj s
    refine ⟨E.point_lt.mp a,E.point_lt.mp b,l,m,C.code_value e xy,C.code_value e zw,?_,?_⟩
    · intro t tx
      have d := fix _ (E.point_lt.mpr tx)
      obtain ⟨_,p,h,_⟩ := C.code_pair e d
      obtain rfl := E.point_inj h
      exact ⟨p,C.code_value e d⟩
    intro t
    constructor
    · intro h
      rcases (g _).mp ((C.arrow_gap_iff e _).mpr ⟨t,h,rfl⟩) with p|p
      · exact .inl (E.point_inj p)
      exact .inr (E.point_inj p)
    intro p
    obtain ⟨u,h,r⟩ := (C.arrow_gap_iff e _).mp ((g (E.point t)).mpr
      (p.imp (congrArg E.point) (congrArg E.point)))
    obtain rfl := E.point_inj r
    exact h
  rintro ⟨a,b,l,m,rfl,rfl,fix,g⟩
  refine ⟨E.point_lt.mpr a,E.point_lt.mpr b,?_,C.rep_code e x l,C.rep_code e z m,?_⟩
  · intro u ux
    obtain ⟨t,tx,rfl⟩ := E.below ux
    obtain ⟨p,r⟩ := fix t tx
    simpa only [r] using C.rep_code e t p
  intro u
  constructor
  · intro gap
    obtain ⟨t,h,rfl⟩ := (C.arrow_gap_iff e _).mp gap
    exact ((g t).mp h).imp (congrArg E.point) (congrArg E.point)
  rintro (rfl|rfl)
  · exact (C.arrow_gap_iff e _).mpr ⟨x,(g x).mpr (.inl rfl),rfl⟩
  exact (C.arrow_gap_iff e _).mpr ⟨z,(g z).mpr (.inr rfl),rfl⟩

theorem terminal_two {J P Q K w' p q S U : M.Domain} {i j : H.ToType} {x y z w : θ.ToType}
    (a : LimitArrows_d D (E.point j) J S K)
    (m : TwinEnd_d D (E.point j) (E.point y) P Q K w' (E.point w) p q)
    (motion : TwinShift_d U (E.point j) (E.point y) J P Q)
    (ix : Rd_entry_d (E.point i) (E.point x) P) (iz : Rd_entry_d (E.point i) (E.point z) Q) :
    ∃ e : Arrow C.native, e.src = i ∧ e.dst = j ∧ Rd_entry_d (E.point i) (C.code e) K ∧
      C.shiftsTwo e x y z w := by
  obtain ⟨_,r⟩ := a.1 _ (motion.1.1.fn.bound_l ix).1
  obtain ⟨e,s,t,rfl⟩ := C.decode_leg (a.2.1 _ _ r).2
  obtain ⟨_,_,u,v,g⟩ := m.2.2.2.2.2.2.2 _ _ r
  obtain rfl := motion.1.1.eq ix u
  obtain rfl := motion.2.1.eq iz v
  exact ⟨e,s,t,r,(C.shiftsTwo_iff e _ _ _ _).mp g⟩

end Drawing
end InfinitaryCombinatorics.Constructible
