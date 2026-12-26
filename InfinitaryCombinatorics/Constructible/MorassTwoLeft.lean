import InfinitaryCombinatorics.Constructible.MorassTwoEncoding
import InfinitaryCombinatorics.Principles.MorassTwo.Left
import MorassTwoAmalgamation

/-! # Fixed initial segments and the left branches -/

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

theorem fixed_iff (ia : i ≤ a) :
    FixedBelow_d D (E.point i) m ↔ f.FixedBelow i := by
  constructor
  · rintro ⟨l,p,t⟩
    have eq (x : H.ToType) (xi : x < i) : f.level x = x :=
      (E.point_inj (R.level_eq (xi.le.trans ia) (l _ (E.point_lt.mpr xi)))).symm
    refine ⟨eq,?_,?_⟩
    · intro q v
      have z := v.le.trans ia
      exact Point.ext ((f.point_level _ z).trans (eq _ v))
        (E.point_inj (R.point_eq z (p _ (E.point_lt.mpr v) _ (C.label_d.mpr q.mem)))).symm
    intro e v
    have z := v.le.trans ia
    exact C.code_inj ((f.source _ z).trans (eq _ (e.lt.trans v)))
      ((f.target _ z).trans (eq _ v))
      (R.image_eq z (t _ (E.point_lt.mpr v) _ _ (C.leg_code e))).symm
  intro w
  refine ⟨?_,?_,?_⟩
  · intro x z
    obtain ⟨j,ji,rfl⟩ := E.below z
    have e := R.level j (ji.le.trans ia)
    rw [w.level _ ji] at e
    exact e
  · intro x z y t
    obtain ⟨j,ji,rfl⟩ := E.below z
    obtain ⟨v,hv,rfl⟩ := C.label_of_code t
    let q : Point (C.native) := ⟨j,v,hv⟩
    have e := R.point q (ji.le.trans ia)
    rw [w.point q ji] at e
    exact e
  intro x z y r t
  obtain ⟨j,ji,rfl⟩ := E.below z
  obtain ⟨k,_,rfl⟩ := E.below t.1
  obtain ⟨d,rfl,rfl,rfl⟩ := C.decode_leg t
  have e := R.arrow d (ji.le.trans ia)
  rw [w.arrow d ji] at e
  exact e

theorem first_iff (ia : i ≤ a) {e : Arrow (C.native)} (s : e.src = i)
    (d : e.dst = f.level i) :
    Jensen.MorassTwo.First_d D (E.point i) (C.code e) m ↔
      ∀ p : Point (C.native), p.level = i → e.Takes p (f.point p) := by
  constructor
  · intro u p z
    have q := z.trans_le ia
    have m := z.trans s.symm
    refine ⟨m,(f.point_level _ q).trans ((congrArg f.level z).trans d.symm),?_⟩
    have t := C.rep_code e _ (m ▸ p.mem)
    have r := C.label_d.mpr p.mem
    rw [z] at r
    have w := u _ _ r t
    rw [← z] at w
    exact E.point_inj (R.point_eq (p := p) q w)
  intro t x y l m
  obtain ⟨v,hv,rfl⟩ := C.label_of_code l
  let p : Point (C.native) := ⟨i,v,hv⟩
  have z := C.rep_code e v (s.symm ▸ hv)
  have eq : e.fn v = (f.point p).val := (t p rfl).2.2
  rw [C.single e m z,eq]
  exact R.point p ia

theorem left_iff {e : Arrow (C.native)} (s : e.src = a) (d : e.dst = b) :
    Left_d D (E.point a) (E.point b) (C.code e) m ↔ f = Embedding.left e s d := by
  have l := C.leg_code e
  rw [s,d] at l
  have v := R.first_iff le_rfl s (d.trans f.top.symm)
  constructor
  · rintro ⟨_,fix,t⟩
    exact Embedding.eq_left ((R.fixed_iff le_rfl).mp fix) e s d (v.mp t)
  intro eq
  refine ⟨l,(R.fixed_iff le_rfl).mpr ?_,v.mpr ?_⟩
  · rw [eq]
    exact Embedding.left_fixed _ _ _
  intro p hp
  rw [eq,Embedding.left_point _ _ _ hp]
  exact e.takes_act _ _

end Reads
end Drawing
end InfinitaryCombinatorics.Constructible
