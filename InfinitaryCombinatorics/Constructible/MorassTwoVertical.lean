import InfinitaryCombinatorics.Constructible.MorassTwoEncoding

/-! # Vertical products are transported as whole embeddings -/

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
variable {C} {f : Embedding (C.native) a b} {g : Embedding (C.native) b c}
variable {t : Embedding (C.native) a c}
variable (R : C.Reads m f) (Q : C.Reads n g)
include R Q

theorem compose (p : Functions_d D (E.point a) (E.point c) r)
    (v : Vertical_d D (E.point a) m n r) : C.Reads r (f.thenMap g) := by
  refine ⟨p,?_,?_,?_⟩
  · intro i ia
    rw [Embedding.then_level _ _ ia]
    exact v.1 _ _ _ (E.le_d.mpr ia) (R.level _ ia) (Q.level _ (f.le ia))
  · intro x hx
    rw [Embedding.then_point _ _ hx]
    have q := Q.point _ (f.point_le hx)
    rw [f.point_level _ hx] at q
    exact v.2.1 _ _ _ _ _ (E.le_d.mpr hx) (C.label_d.mpr x.mem)
      (R.level _ hx) (R.point _ hx) q
  intro e he
  rw [Embedding.then_arrow _ _ he]
  have q := Q.arrow _ (f.arrow_le he)
  rw [f.source _ he,f.target _ he] at q
  exact v.2.2 _ _ _ _ _ _ _ (E.le_d.mpr he) (C.leg_code e)
    (R.level _ (e.lt.le.trans he)) (R.level _ he) (R.arrow _ he) q

theorem vertical_iff (P : C.Reads r t) : Vertical_d D (E.point a) m n r ↔
    t = f.thenMap g := by
  refine ⟨fun v => P.unique (R.compose Q P.functions v),?_⟩
  rintro rfl
  refine ⟨?_,?_,?_⟩
  · intro x y z l u v
    obtain ⟨i,ia,rfl⟩ := E.at_most l
    obtain rfl := R.level_eq ia u
    obtain rfl := Q.level_eq (f.le ia) v
    have e := P.level _ ia
    rw [Embedding.then_level _ _ ia] at e
    exact e
  · intro x y u v w l t p q z
    obtain ⟨i,ia,rfl⟩ := E.at_most l
    obtain ⟨j,hj,rfl⟩ := C.label_of_code t
    let a' : Point (C.native) := ⟨i,j,hj⟩
    obtain rfl := R.level_eq ia p
    obtain rfl := R.point_eq (p := a') ia q
    have e := P.point a' ia
    have l' := f.point_level a' ia
    change (f.point a').level = f.level i at l'
    rw [← l'] at z
    rw [Q.point_eq (p := f.point a') (f.point_le ia) z]
    rw [Embedding.then_point _ _ (show a'.level ≤ a from ia)] at e
    exact e
  intro x y u v e d w l t p q z r
  obtain ⟨j,ja,rfl⟩ := E.at_most l
  obtain ⟨i,_,rfl⟩ := E.below t.1
  obtain ⟨a',rfl,rfl,rfl⟩ := C.decode_leg t
  obtain rfl := R.level_eq (a'.lt.le.trans ja) p
  obtain rfl := R.level_eq ja q
  obtain rfl := R.image_eq ja z
  rw [← f.source _ ja,← f.target _ ja] at r
  rw [Q.image_eq (f.arrow_le ja) r]
  have m' := P.arrow a' ja
  rw [Embedding.then_arrow _ _ ja] at m'
  exact m'

end Reads
end Drawing
end InfinitaryCombinatorics.Constructible
