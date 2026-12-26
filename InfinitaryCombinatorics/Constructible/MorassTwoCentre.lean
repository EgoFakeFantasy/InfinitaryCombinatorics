import MorassTwoSpineLaw
import InfinitaryCombinatorics.Constructible.MorassTwoPivot
import InfinitaryCombinatorics.Principles.MorassTwo.Spine

/-! # Reading jumps and distinguished arrows

There is a canonical copy of each upper index in the lower order,
even if either order is externally ill-founded. The two readings
below keep the original representatives on both axes.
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
namespace Drawing.ReadsFamily
variable {C : Drawing E D H θ}
variable {J : E.Axis.{u}} {U : M.Domain} {S : Stages C.native J.ToType}
variable {i j k : J.ToType} {ρ : J.ToType → H.ToType}
variable (r : C.ReadsFamily U S.θ S.F)
include r

theorem diagonal : ∃ ρ : J.ToType → H.ToType, ∀ i, E.point (ρ i) = E.point i := by
  have h (i : J.ToType) : ∃ x : H.ToType, E.point (H := H) x = E.point i := by
    obtain ⟨_,c⟩ := r.cell i
    have l := r.upper.spans.dominates E.zf (E.ordinal J) r.write (E.point_mem i) c
    obtain ⟨x,w⟩ := E.points (l.inside (E.ordinal H) (E.point_mem (S.θ i)))
    exact ⟨x,w.symm⟩
  choose ρ p using h
  exact ⟨ρ,p⟩

variable (d : ∀ i, E.point (ρ i) = E.point i)
include d

theorem jump_iff :
    JumpAt_d U (E.point k) (E.point i) ↔ S.JumpAt ρ k i := by
  obtain ⟨A,ci⟩ := r.cell i
  constructor
  · rintro ⟨ik,lim,⟨bounds,cof⟩,high⟩
    obtain ⟨_,m⟩ := lim.2.1
    obtain ⟨t,ti,_⟩ := E.below m
    refine ⟨E.point_lt.mp ik,⟨t,ti⟩,E.no_last lim,?_,?_,E.point_lt.mp ?_⟩
    · intro j ji
      obtain ⟨_,cj⟩ := r.cell j
      exact E.point_lt.mp ((d i).symm ▸ (bounds _ (E.point_lt.mpr ji) _ _ cj :
        M.mem (E.point (S.θ j)) (E.point i)))
    · intro y yi
      obtain ⟨_,m,_,_,c,w⟩ := cof _ (show M.mem (E.point y) (E.point i) from
        (d i) ▸ E.point_lt.mpr yi)
      obtain ⟨j,ji,rfl⟩ := E.below m
      exact ⟨j,ji,E.point_lt.mp (r.width c ▸ w)⟩
    rw [d]
    exact high _ _ ci
  intro p
  obtain ⟨j,ji⟩ := p.nonempty
  refine ⟨E.point_lt.mpr p.lt,E.point_limit ji p.limit,⟨?_,?_⟩,?_⟩
  · intro t ti a B c
    obtain ⟨z,zi,rfl⟩ := E.below ti
    rw [r.width c,← d i]
    exact E.point_lt.mpr (p.below _ zi)
  · intro y yi
    rw [← d i] at yi
    obtain ⟨x,l,rfl⟩ := E.below yi
    obtain ⟨t,ti,h⟩ := p.cofinal x l
    obtain ⟨_,c⟩ := r.cell t
    exact ⟨_,E.point_lt.mpr ti,_,_,c,E.point_lt.mpr h⟩
  intro a B c
  rw [r.width c,← d i]
  exact E.point_lt.mpr p.high

theorem read_centre {m : M.Domain}
    (p : Centre_d D U (E.point j) (E.point i) m) :
    ∃ e : Arrow C.native, S.Centre ρ i j e ∧ m = C.code e := by
  obtain ⟨a,A,f,ci,l,ia,h,w⟩ := p
  obtain rfl := r.width ci
  obtain ⟨g,u,R⟩ := r.get l
  have v : Pivot_d D (E.point (S.θ i)) f (E.point i) (E.point j) m := ⟨.inr ia,h,w⟩
  obtain ⟨e,s,t,rfl,b⟩ := R.read_pivot v
  have src : e.src = ρ i := E.point_inj (s.symm.trans (d i).symm)
  have dst : e.dst = ρ j := E.point_inj (t.symm.trans (d j).symm)
  exact ⟨e,⟨E.point_lt.mp l.1,src,dst,E.point_lt.mp (by rw [d]; exact ia),g,u,b⟩,rfl⟩

theorem write_centre {e : Arrow C.native} (p : S.Centre ρ i j e) :
    Centre_d D U (E.point j) (E.point i) (C.code e) := by
  obtain ⟨g,u,b⟩ := p.hit
  obtain ⟨f,l,R⟩ := r.put p.lt u
  obtain ⟨_,ci⟩ := r.cell i
  have q := (R.pivot_iff e).mpr b
  rw [p.src,p.dst,d,d] at q
  exact ⟨_,_,_,ci,l,by rw [← d i]; exact E.point_lt.mpr p.interior,q.2⟩

end Drawing.ReadsFamily
end InfinitaryCombinatorics.Constructible
