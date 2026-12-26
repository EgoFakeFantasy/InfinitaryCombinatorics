import InfinitaryCombinatorics.Constructible.MorassTwoDecoding

/-! # Recovering the object embedding on the same code -/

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
variable {a b c i j k : H.ToType} {m n r x y z : M.Domain}

namespace Reads
variable {C} {f : Embedding (C.native) a b}
variable (R : C.Reads m f)
include R

theorem order : Order_d D (E.point a) (E.point b) m := by
  refine ⟨?_,?_,?_,?_⟩
  · have t := R.level a le_rfl
    rw [f.top] at t
    exact t
  · intro u v x y l n p q
    obtain ⟨j,ja,rfl⟩ := E.at_most n
    obtain ⟨i,ij,rfl⟩ := E.below l
    have ia := ij.le.trans ja
    rw [R.level_eq ia p,R.level_eq ja q]
    exact E.point_lt.mpr (f.strict ia ja ij)
  · intro u x y z w l m n e p q
    obtain ⟨i,ia,rfl⟩ := E.at_most l
    obtain ⟨v,hv,rfl⟩ := C.label_of_code m
    obtain ⟨t,ht,rfl⟩ := C.label_of_code n
    let r : Point (C.native) := ⟨i,v,hv⟩
    let s : Point (C.native) := ⟨i,t,ht⟩
    rw [R.point_eq (p := r) ia p,R.point_eq (p := s) ia q]
    exact E.point_lt.mpr (f.point_strict r s ia rfl (E.point_lt.mp e))
  intro u v x y l c p q
  obtain ⟨i,ia,rfl⟩ := E.below l
  have t : Label_d D (E.point i) x := by
    obtain ⟨_,_,_,_,_,_,d,m,_⟩ := c
    exact ⟨_,_,d,m⟩
  obtain ⟨w,hw,rfl⟩ := C.label_of_code t
  let r : Point (C.native) := ⟨i,w,hw⟩
  have e := f.split r ia ((C.critical_code r ia).mp c)
  have lt := (f.point_level r ia.le).trans_lt (f.lt ia)
  have U : (f.point r).level = f.level i := f.point_level r ia.le
  rw [R.level_eq ia.le p, R.point_eq (p := r) ia.le q,← U]
  exact (C.critical_code (f.point r) lt).mpr e

theorem natural : Natural_d D (E.point a) m := by
  intro u v g x y t p q va leg xy img pt qt
  obtain ⟨j,ja,rfl⟩ := E.at_most va
  obtain ⟨i,_,rfl⟩ := E.below leg.1
  obtain ⟨e,rfl,rfl,rfl⟩ := C.decode_leg leg
  obtain ⟨w,hw,rfl,rfl⟩ := C.code_pair e xy
  let r : Point (C.native) := ⟨e.src,w,hw⟩
  let s := e.act r rfl
  have l := e.lt.le.trans ja
  have t := f.natural e r s ja (e.takes_act _ rfl)
  rw [R.image_eq ja img,R.point_eq (p := r) l pt,R.point_eq (p := s) ja qt]
  have m := C.rep_code (f.arrow e) (f.point r).val (t.1 ▸ (f.point r).mem)
  rw [t.2.2] at m
  exact m

theorem horizontal : Horizontal_d D (E.point a) m := by
  intro u v w p q r x y z wa up vq ur prod mx my mz
  obtain ⟨k,ka,rfl⟩ := E.at_most wa
  obtain ⟨j,_,rfl⟩ := E.below vq.1
  obtain ⟨i,_,rfl⟩ := E.below up.1
  obtain ⟨e,rfl,rfl,rfl⟩ := C.decode_leg up
  obtain ⟨d,l,rfl,rfl⟩ := C.decode_leg vq
  obtain ⟨t,s,w,rfl⟩ := C.decode_leg ur
  have eq := (C.code_product l.symm s w).mp prod
  have ea := l.symm.trans_le (d.lt.le.trans ka)
  have ta := w.trans_le ka
  rw [← l] at my
  rw [← s,← w] at mz
  rw [R.image_eq ea mx,R.image_eq ka my,R.image_eq ta mz,eq]
  obtain ⟨v,p⟩ := f.horizontal e d l.symm ka
  rw [p]
  exact (C.code_product (t := (f.arrow e).thenMap (f.arrow d) v) v rfl rfl).mpr rfl

theorem embedding : Embedding_d D (E.point a) (E.point b) m :=
  ⟨R.functions,R.order,R.horizontal,R.natural⟩

end Reads

theorem embedding_iff :
    Embedding_d D (E.point a) (E.point b) m ↔
      ∃ f : Embedding (C.native) a b, C.Reads m f :=
  ⟨C.read_embedding,fun ⟨_,R⟩ => R.embedding⟩

end Drawing
end InfinitaryCombinatorics.Constructible
