import MorassTwoFiniteTowers
import InfinitaryCombinatorics.Constructible.MorassModel
import InfinitaryCombinatorics.Constructible.MorassTwoInternal
import InfinitaryCombinatorics.Constructible.MorassTwoStages

/-! # Reading the simultaneous successor construction

The lower and upper graphs are the original internal sets. An upper
arrow is read on the same drawing as the entrance and the rest of
the family. The smallness conditions are internal cardinal bounds,
even when the axes are externally ill-founded.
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
variable {J : E.Axis.{u}} {U κ N L j a m t : M.Domain}

namespace Drawing
variable {C : Drawing E D H θ} {S : Stages C.native J.ToType}

/-- The reverse direction uses the given representations of m and t.
It does not choose a different code for an equivalent embedding. -/
theorem ReadsFamily.prescribed_iff (family : C.ReadsFamily U S.θ S.F)
    {p q : J.ToType} {i : H.ToType} (leg : Leg_d U (E.point p) (E.point q) m)
    (entry : Leg_d D (E.point i) (E.point (S.θ p)) t) :
    (Right_d D (E.point (S.θ p)) (E.point (S.θ q)) (E.point i) m ∧
      Jensen.MorassTwo.First_d D (E.point i) t m) ↔
    ∃ f ∈ S.F p q, C.Reads m f ∧ f.RightAt i ∧
      ∃ e : Arrow C.native, e.src = i ∧ e.dst = S.θ p ∧ t = C.code e ∧
        ∀ x : Point C.native, x.level = i → e.Takes x (f.point x) := by
  constructor
  · rintro ⟨rt,fst⟩
    obtain ⟨f,mem,r⟩ := family.get leg
    have right := r.right_iff.mp rt
    obtain ⟨e,s,d,rfl⟩ := C.decode_leg entry
    exact ⟨f,mem,r,right,e,s,d,rfl,(r.first_iff right.lt.le s (d.trans right.jump.symm)).mp fst⟩
  rintro ⟨f,_,r,right,e,s,d,rfl,prescribed⟩
  exact ⟨r.right_iff.mpr right,(r.first_iff right.lt.le s (d.trans right.jump.symm)).mpr prescribed⟩

end Drawing

namespace Coordinates
variable (E : Coordinates M)

/-- A presentation of the two tables including the last upper row.
Only the internal width and arrow-count bounds are kept separately. -/
def NativeTower (κ D N U L j a : M.Domain) : Prop :=
  M.mem a κ ∧ M.SuccessorOf N a ∧ M.SuccessorOf L j ∧ NarrowLevels_d D N κ ∧
  (∀ k, M.mem k L → Light_d (pairs E.zf) κ U k) ∧
    ∃ A B P : E.Axis.{v}, E.val A = N ∧ E.val B = L ∧ E.val P = κ ∧
      ∃ C : Drawing E D A P, ∃ S : Stages C.native B.ToType,
        C.ReadsFamily U S.θ S.F ∧ ∃ z : B.ToType, E.point z = j ∧ E.point (S.θ z) = a

theorem tower_iff (ok : M.IsOrdinal κ) :
    Tower_d (pairs E.zf) κ D N U L j a ↔ E.NativeTower κ D N U L j a := by
  constructor
  · rintro ⟨ak,na,d,low,ol,lj,s,⟨F,c⟩,hi,small⟩
    have on' := KP.successor_isOrdinal (ZF.modelsKP E.zf) (ok.mem ak) na
    obtain ⟨A,rfl⟩ := E.axis_of_ordinal on'
    obtain ⟨B,rfl⟩ := E.axis_of_ordinal ol
    obtain ⟨P,rfl⟩ := E.axis_of_ordinal ok
    have row : RowDomain E D A P := by
      refine ⟨⟨on',d⟩,?_⟩
      rintro i x ⟨w,G,l,xw⟩
      exact ok.transitive _ (low _ (E.point_mem i) _ _ l) _ xw
    obtain ⟨S,r⟩ := (row.picture.stages_iff (J := B) hi).mp s
    obtain ⟨z,rfl⟩ := E.points (H := B) lj.predecessor_mem
    exact ⟨ak,na,lj,low,small,A,B,P,rfl,rfl,rfl,row.picture,S,r,z,rfl,(r.width c).symm⟩
  rintro ⟨ak,na,lj,low,small,A,B,P,rfl,rfl,rfl,C,S,r,z,rfl,rfl⟩
  refine ⟨ak,na,C.rows.stage.diag,low,E.ordinal B,lj,r.write,r.cell z,?_,small⟩
  intro k kB x F c
  obtain ⟨y,rfl⟩ := E.points (H := B) kB
  exact (r.width c).symm ▸ E.point_mem (S.θ y)

/-- A prescribed old arrow suffices, with no prior choice of a right
embedding. Keep both old tables in the conclusion. -/
theorem NativeTower.step {w i : M.Domain}
    (base : Base E.zf w κ) (tower : E.NativeTower κ D N U L j a) (entry : Map_d D i a t) :
    ∃ D' K U' L' b m, E.NativeTower κ D' K U' L' L b ∧
      Copies_d N D D' ∧ Copies_d L U U' ∧ Leg_d U' j L m ∧
      Right_d D' a b i m ∧ Jensen.MorassTwo.First_d D' i t m := by
  obtain ⟨D',K,U',L',b,m,ext,_,⟨F,up⟩,new⟩ := ((E.tower_iff base.ord).mpr tower).step base entry
  obtain ⟨_,_,_,_,_,copy,_,_,_,rt,fst⟩ := ext
  exact ⟨D',K,U',L',b,m,(E.tower_iff base.ord).mp new,copy,up.1.1,up.2.2.1,rt,fst⟩

theorem finite_tower {w : M.Domain} (base : Base E.zf w κ) (h : M.mem j w) :
    ∃ D N U L a, E.NativeTower κ D N U L j a := by
  obtain ⟨D,N,U,L,a,s⟩ := finite_towers base h
  exact ⟨D,N,U,L,a,(E.tower_iff base.ord).mp s⟩

end Coordinates

namespace Universe

theorem finite_tower_in_L {α n : Ordinal.{u}} (h : RegularInL α) (hn : n < omega0) :
    ∃ D N U L' a, inner.coordinates.NativeTower (inner.val α) D N U L' (inner.val n) a :=
  inner.coordinates.finite_tower h.base (inner.into hn)

end Universe
end InfinitaryCombinatorics.Constructible
