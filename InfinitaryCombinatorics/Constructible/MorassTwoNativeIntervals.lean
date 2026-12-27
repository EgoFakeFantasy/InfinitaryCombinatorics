import InfinitaryCombinatorics.Constructible.MorassTwoNativeExposure
import InfinitaryCombinatorics.Constructible.MorassTwoPanels
import InfinitaryCombinatorics.Constructible.MorassTwoIntervalLaw

/-! # Reading the interval test on the original diagrams

Use the actual arrows of the lower drawing. The two preimages
in one test have to belong to the domain of the same arrow.
The graph of the projected rectangles is retained, so that the
test still refers to the given upper diagram.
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
variable {U V L₀ p J G r t : M.Domain} {I B : E.Axis.{u}}

def joint (a b : H.ToType) (u w : θ.ToType) : Prop :=
  ∃ e : Arrow C.native, e.src = a ∧ e.dst = b ∧
    (∃ s ∈ C.native.L e.src, e.fn s = u) ∧ ∃ z ∈ C.native.L e.src, e.fn z = w

theorem joint_iff (a b : H.ToType) (u w : θ.ToType) :
    JointAt_d D (E.point a) (E.point b) (E.point u) (E.point w) ↔ C.joint a b u w := by
  constructor
  · rintro ⟨_,_,_,leg,s,v⟩
    obtain ⟨e,h,k,rfl⟩ := C.decode_leg leg
    obtain ⟨x,m,_,l⟩ := C.code_pair e s
    obtain ⟨y,n,_,o⟩ := C.code_pair e v
    exact ⟨e,h,k,⟨x,m,(E.point_inj l).symm⟩,y,n,(E.point_inj o).symm⟩
  rintro ⟨e,rfl,rfl,⟨x,m,rfl⟩,y,n,rfl⟩
  exact ⟨_,_,_,C.leg_code e,C.rep_code e x m,C.rep_code e y n⟩

def readsInterval (V G : M.Domain) (x y : B.ToType) (i : I.ToType) (w : θ.ToType) : Prop :=
  ∃ a b : H.ToType, Rect_d V (E.point i) (E.point a) (E.point b) (E.val I) (E.point x) (E.point y) ∧
    ∀ u < w, (∀ v < w, (∃ l, Cell_d G (E.point i) l (E.point v)) → v < u) → C.joint a b u w

theorem interval_source_iff
    (ctx : LimitProjection E.zf D (E.val H) U V (E.val I) L₀ (E.val B))
    (x y : B.ToType) (i : I.ToType) (w : θ.ToType) :
    IntervalSource_d D V (E.val I) G (E.point x) (E.point y) (E.point i) (E.point w) ↔
      C.readsInterval V G x y i w := by
  constructor
  · rintro ⟨_,_,sq,cover⟩
    obtain ⟨a,rfl⟩ := E.points (ctx.original sq.left)
    obtain ⟨b,rfl⟩ := E.points (ctx.original sq.right)
    refine ⟨a,b,sq,?_⟩
    intro u uw free
    apply (C.joint_iff a b u w).mp
    apply cover _ (E.point_lt.mpr uw)
    intro l v c vw
    obtain ⟨v',o,rfl⟩ := E.below vw
    exact E.point_lt.mpr (free _ o ⟨l,c⟩)
  rintro ⟨a,b,sq,cover⟩
  refine ⟨_,_,sq,?_⟩
  intro u uw free
  obtain ⟨u',l,rfl⟩ := E.below uw
  apply (C.joint_iff a b u' w).mpr
  exact cover _ l fun _ o ⟨_,c⟩ => E.point_lt.mp (free _ _ c (E.point_lt.mpr o))

def visits (V J G t : M.Domain) (I : E.Axis.{u}) (y : B.ToType) : Prop :=
  ∃ x < y, ∀ i : I.ToType, ∃ j > i, M.mem (E.point j) J ∧
    ∃ w : θ.ToType, Rd_entry_d (E.point j) (E.point w) t ∧ C.readsInterval V G x y j w

theorem visit_iff
    (ctx : LimitProjection E.zf D (E.val H) U V (E.val I) L₀ (E.val B))
    (y : B.ToType) (sub : M.MemberSubset J (E.val I))
    (ap : Ancestors_d V (E.val I) (E.point y) p) (ct : Column_d D U p t) :
    IntervalVisit_d D V (E.val I) (E.point y) J G t ↔ C.visits V J G t I y := by
  constructor
  · rintro ⟨_,xy,visit⟩
    obtain ⟨x,l,rfl⟩ := E.below xy
    refine ⟨x,l,?_⟩
    intro i
    obtain ⟨_,m,n,w,jw,h⟩ := visit _ (E.point_mem i)
    obtain ⟨j,rfl⟩ := E.points (sub _ m)
    obtain ⟨_,jq,c⟩ := ct.site jw
    obtain ⟨_,rfl⟩ := E.points (ctx.inside ap jq)
    obtain ⟨w',_,rfl⟩ := C.label_of_code c
    exact ⟨j,E.point_lt.mp n,m,w',jw,(C.interval_source_iff ctx x y j w').mp h⟩
  rintro ⟨x,l,visit⟩
  refine ⟨_,E.point_lt.mpr l,?_⟩
  intro i ih
  obtain ⟨i',rfl⟩ := E.points ih
  obtain ⟨j,ij,jJ,w,jw,h⟩ := visit i'
  exact ⟨_,jJ,E.point_lt.mpr ij,_,jw,(C.interval_source_iff ctx x y j w).mpr h⟩

end Drawing
end InfinitaryCombinatorics.Constructible
