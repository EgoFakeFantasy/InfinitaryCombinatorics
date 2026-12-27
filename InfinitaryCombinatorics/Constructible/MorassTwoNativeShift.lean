import InfinitaryCombinatorics.Constructible.MorassTwoLinkedDrawing
import InfinitaryCombinatorics.Constructible.MorassTwoProjectedShift

/-! # Reading a single shift on native ordinal arrows

The source belongs to the true domain of the arrow. The clause on
smaller points and the restriction on gaps both use that domain, so
the test is independent of the total function chosen off it.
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

def shifts (e : Arrow C.native) (x y : θ.ToType) : Prop :=
  x ∈ C.native.L e.src ∧ e.fn x = y ∧
    (∀ t < x, t ∈ C.native.L e.src ∧ e.fn t = t) ∧ ∀ t ∈ e.gaps, t = x

theorem shifts_iff (e : Arrow C.native) (x y : θ.ToType) :
    SingleGap_d (C.code e) (E.point x) (E.point y) ↔ C.shifts e x y := by
  constructor
  · rintro ⟨fix,xy,all⟩
    obtain ⟨u,a,b,_⟩ := C.code_pair e xy
    obtain rfl := E.point_inj b
    refine ⟨a,C.code_value e xy,?_,fun t m => E.point_inj
      (all _ ((C.arrow_gap_iff e _).mpr ⟨t,m,rfl⟩))⟩
    intro t tx
    have d := fix _ (E.point_lt.mpr tx)
    obtain ⟨_,l,p,_⟩ := C.code_pair e d
    obtain rfl := E.point_inj p
    exact ⟨l,C.code_value e d⟩
  rintro ⟨a,rfl,fix,all⟩
  refine ⟨?_,C.rep_code e x a,?_⟩
  · intro z zx
    obtain ⟨t,tx,rfl⟩ := E.below zx
    obtain ⟨l,r⟩ := fix t tx
    simpa only [r] using C.rep_code e t l
  intro z gap
  obtain ⟨t,m,rfl⟩ := (C.arrow_gap_iff e _).mp gap
  exact congrArg E.point (all t m)

theorem terminal_shift {J P K w p S : M.Domain} {i j : H.ToType} {x y : θ.ToType}
    (a : LimitArrows_d D (E.point j) J S K)
    (m : MotionEnd_d D (E.point j) (E.point y) J P K w p)
    (b : M.mem (E.point i) J) (ix : Rd_entry_d (E.point i) (E.point x) P) :
    ∃ e : Arrow C.native, e.src = i ∧ e.dst = j ∧ Rd_entry_d (E.point i) (C.code e) K ∧
      C.shifts e x y := by
  obtain ⟨_,r⟩ := a.1 _ b
  obtain ⟨e,s,t,rfl⟩ := C.decode_leg (a.2.1 _ _ r).2
  exact ⟨e,s,t,r,(C.shifts_iff e _ _).mp (m.2.2.2.2.2 _ b _ _ r ix)⟩

end Drawing
end InfinitaryCombinatorics.Constructible
