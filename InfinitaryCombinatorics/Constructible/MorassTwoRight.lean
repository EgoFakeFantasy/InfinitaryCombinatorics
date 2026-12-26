import InfinitaryCombinatorics.Constructible.MorassTwoLeft
import InfinitaryCombinatorics.Principles.MorassTwo.Amalgamation

/-! # Right branches, including surjectivity on every tail family -/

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

theorem tail_iff (ia : i ≤ a) :
    Tail_d (E.point i) (E.point a) (E.point b) m ↔
      f.level i = a ∧ SurjOn f.level (Icc i a) (Icc a b) := by
  constructor
  · rintro ⟨t,s⟩
    refine ⟨(E.point_inj (R.level_eq ia t)).symm,?_⟩
    intro y hy
    obtain ⟨x,l,u,r⟩ := s _ (E.le_d.mpr hy.1) (E.le_d.mpr hy.2)
    obtain ⟨j,ja,rfl⟩ := E.at_most u
    exact ⟨j,⟨E.le_d.mp l,ja⟩,(E.point_inj (R.level_eq ja r)).symm⟩
  rintro ⟨e,p⟩
  refine ⟨?_,?_⟩
  · have w := R.level i ia
    rw [e] at w
    exact w
  intro y l u
  obtain ⟨j,jb,rfl⟩ := E.at_most u
  obtain ⟨k,⟨ik,ka⟩,rfl⟩ := p (show j ∈ Icc a b from ⟨E.le_d.mp l,jb⟩)
  exact ⟨_,E.le_d.mpr ik,E.le_d.mpr ka,R.level _ ka⟩

theorem full_iff :
    Full_d D (E.point i) (E.point a) m ↔
      ∀ x y, i ≤ x → x < y → y ≤ a →
        SurjOn f.arrow (Arrow.fibre (C.native) x y)
          (Arrow.fibre (C.native) (f.level x) (f.level y)) := by
  constructor
  · intro u x y ix xy ya t ht
    have p := C.leg_code t
    rw [ht.1,ht.2] at p
    obtain ⟨g,m,z⟩ := u _ _ _ _ _ (E.le_d.mpr ix) (E.point_lt.mpr xy)
      (E.le_d.mpr ya) (R.level _ (xy.le.trans ya)) (R.level _ ya) p
    obtain ⟨e,s,d,rfl⟩ := C.decode_leg m
    have ea := d.trans_le ya
    rw [← s,← d] at z
    exact ⟨e,⟨s,d⟩,C.code_inj
      ((f.source e ea).trans ((congrArg f.level s).trans ht.1.symm))
      ((f.target e ea).trans ((congrArg f.level d).trans ht.2.symm))
      (R.image_eq ea z).symm⟩
  intro q x y u v t l r w s p z
  obtain ⟨j,ja,rfl⟩ := E.at_most w
  obtain ⟨k,kj,rfl⟩ := E.below r
  obtain rfl := R.level_eq (kj.le.trans ja) s
  obtain rfl := R.level_eq ja p
  obtain ⟨d,ds,dt,rfl⟩ := C.decode_leg z
  obtain ⟨e,⟨es,et⟩,rfl⟩ := q _ _ (E.le_d.mp l) kj ja
    (show d ∈ Arrow.fibre _ (f.level k) (f.level j) from ⟨ds,dt⟩)
  have ce := C.leg_code e
  have se := R.arrow e (et.trans_le ja)
  rw [es,et] at ce se
  exact ⟨_,ce,se⟩

theorem right_iff :
    Right_d D (E.point a) (E.point b) (E.point i) m ↔ f.RightAt i := by
  constructor
  · rintro ⟨ia,s,t,⟨z,d,q⟩,u⟩
    have l := E.point_lt.mp ia
    obtain ⟨v,w⟩ := (R.tail_iff l.le).mp t
    obtain ⟨e,es,ed,rfl⟩ := C.decode_leg d
    exact ⟨l,(R.fixed_iff l.le).mp s,v,w,⟨e,⟨es,ed⟩,
      (R.first_iff l.le es (ed.trans v.symm)).mp q⟩,R.full_iff.mp u⟩
  intro p
  obtain ⟨e,⟨es,ed⟩,t⟩ := p.first
  have m := C.leg_code e
  rw [es,ed] at m
  exact ⟨E.point_lt.mpr p.lt,(R.fixed_iff p.lt.le).mpr p.fixed,
    (R.tail_iff p.lt.le).mpr ⟨p.jump,p.onto⟩,
    ⟨C.code e,m,(R.first_iff p.lt.le es (ed.trans p.jump.symm)).mpr t⟩,
    R.full_iff.mpr p.full⟩

end Reads
end Drawing
end InfinitaryCombinatorics.Constructible
