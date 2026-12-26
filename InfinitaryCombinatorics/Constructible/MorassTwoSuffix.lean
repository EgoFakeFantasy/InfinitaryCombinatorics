import MorassTwoSuffixLaw
import InfinitaryCombinatorics.Constructible.MorassTwoPivot
import InfinitaryCombinatorics.Principles.MorassTwo.Suffix

/-! # Reading the common suffix on the same diagram

The quantified lower arrow, the labels and the incoming maps
retain their original representatives in both directions.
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
variable {C : Drawing E D H θ}
namespace Reads
variable {a b x r : H.ToType} {f : Embedding C.native a b} {m n : M.Domain}
variable (R : C.Reads m f)
include R

theorem skips_iff (xa : x ≤ a) :
    Skips_d m (E.point x) (E.point r) (E.point (f.level x)) ↔ f.Skips x r := by
  constructor
  · intro h
    exact ⟨E.point_lt.mp h.2.1,fun _ l => E.point_lt.mp
      (h.2.2 _ (E.point_lt.mpr l) _ (R.level _ (l.le.trans xa)))⟩
  intro h
  refine ⟨R.level x xa,E.point_lt.mpr h.1,?_⟩
  intro z zx v zv
  obtain ⟨u,l,rfl⟩ := E.below zx
  rw [R.level_eq (l.le.trans xa) zv]
  exact E.point_lt.mpr (h.2 _ l)

theorem read_suffix (xa : x ≤ a)
    (p : Suffix_d D m (E.point x) (E.point r) (E.point (f.level x)) n) :
    ∃ d : Arrow C.native, f.Suffix x r d ∧ n = C.code d := by
  obtain ⟨d,s,t,rfl⟩ := C.decode_leg p.1
  refine ⟨d,⟨s,t,?_,?_⟩,rfl⟩
  · rintro q rfl
    obtain ⟨_,h⟩ := p.2.1 _ _ (C.label_d.mpr q.mem) (R.point q xa)
    obtain ⟨u,l,_,eq⟩ := C.code_pair d h
    exact ⟨u,l,E.point_inj eq.symm⟩
  rintro e rfl
  obtain ⟨_,l,h⟩ := p.2.2 _ _ _ _ (C.leg_code e) (R.level _ (e.lt.le.trans xa)) (R.arrow e xa)
  obtain ⟨g,u,v,rfl⟩ := C.decode_leg l
  have j := v.trans s.symm
  exact ⟨g,j,(C.code_product j ((f.source e xa).trans u.symm)
    ((f.target e xa).trans t.symm)).mp h⟩

theorem write_suffix (xa : x ≤ a) {d : Arrow C.native} (p : f.Suffix x r d) :
    Suffix_d D m (E.point x) (E.point r) (E.point (f.level x)) (C.code d) := by
  have l := C.leg_code d
  rw [p.src,p.dst] at l
  refine ⟨l,?_,?_⟩
  · intro u v lab t
    obtain ⟨w,h,rfl⟩ := C.label_of_code lab
    let q : Point C.native := ⟨x,w,h⟩
    obtain rfl := R.point_eq (p := q) xa t
    obtain ⟨z,n,e⟩ := p.point q rfl
    exact ⟨_,e ▸ C.rep_code d z n⟩
  intro u v e t leg uv h
  obtain ⟨i,_,rfl⟩ := E.below leg.1
  obtain ⟨z,rfl,rfl,rfl⟩ := C.decode_leg leg
  obtain rfl := R.level_eq (z.lt.le.trans xa) uv
  obtain rfl := R.image_eq (e := z) xa h
  obtain ⟨g,w,a'⟩ := p.arrow z rfl
  have src : (f.arrow z).src = g.src := by rw [a']; rfl
  have dst : (f.arrow z).dst = d.dst := by rw [a']; rfl
  have b' := C.leg_code g
  rw [← src,f.source z xa,w,p.src] at b'
  exact ⟨_,b',(C.code_product w src dst).mpr a'⟩

theorem common_iff : CommonAt_d D (E.point a) m ↔ f.HasSuffixes := by
  constructor
  · intro h x xa r s
    obtain ⟨_,v⟩ := h _ _ _ (E.le_d.mpr xa) ((R.skips_iff xa).mpr s)
    obtain ⟨d,h',_⟩ := R.read_suffix xa v
    exact ⟨d,h'⟩
  intro h u v y l p
  obtain ⟨x,xa,rfl⟩ := E.at_most l
  obtain rfl := R.level_eq xa p.1
  obtain ⟨r,_,rfl⟩ := E.below p.2.1
  obtain ⟨d,q⟩ := h x xa r ((R.skips_iff xa).mp p)
  exact ⟨_,R.write_suffix xa q⟩

end Reads

namespace ReadsFamily
variable {J : E.Axis.{u}} {U : M.Domain} {S : Stages C.native J.ToType}
variable (r : C.ReadsFamily U S.θ S.F)
include r

theorem suffixes_iff : (∀ k, M.mem k (E.val J) → SuffixesAt_d D U k) ↔ S.HasSuffixes := by
  constructor
  · intro h i j ij g p
    obtain ⟨_,l,w⟩ := r.put ij p
    obtain ⟨_,ci⟩ := r.cell i
    exact w.common_iff.mp (h _ (E.point_mem j) _ l.1 _ _ _ ci l)
  intro h j jh i ij a A m ci l
  obtain ⟨k,rfl⟩ := E.points jh
  obtain ⟨v,vk,rfl⟩ := E.below ij
  obtain rfl := r.width ci
  obtain ⟨g,p,w⟩ := r.get l
  exact w.common_iff.mpr (h vk g p)

theorem suffixes : S.HasSuffixes :=
  r.suffixes_iff.mp fun _ m => r.upper.suffixes m

end ReadsFamily
end Drawing
end InfinitaryCombinatorics.Constructible
