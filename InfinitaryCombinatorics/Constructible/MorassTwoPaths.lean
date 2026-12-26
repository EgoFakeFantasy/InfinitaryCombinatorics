import InfinitaryCombinatorics.Constructible.MorassTwoArrows
import InfinitaryCombinatorics.Principles.MorassTwo.Paths
import MorassTwoAncestorChain

/-! # Reading ancestor paths at their actual coordinates

A native path comes with a graph in the model. Each comparison
requires a single arrow realizing both evaluations in a rectangle.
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
variable {m n : M.Domain} {C : Drawing E D H θ}
variable {p q : C.native.Path}

structure ReadsPath (C : Drawing E D H θ) (m : M.Domain) (p : C.native.Path) : Prop where
  fn : ∃ W, Fn0_d (E.val H) W m
  at_point : ∀ i, Rd_entry_d (E.point i) (E.point (p.val i)) m

theorem read_path (C : Drawing E D H θ) (h : Path_d D (E.val H) m) :
    ∃ p, C.ReadsPath m p := by
  have get (i : H.ToType) :
      ∃ x ∈ C.native.L i, Rd_entry_d (E.point i) (E.point x) m := by
    obtain ⟨_,t⟩ := h.get (E.point_mem i)
    obtain ⟨x,u,rfl⟩ := C.label_of_code (h.point t)
    exact ⟨x,u,t⟩
  choose v inside r using get
  refine ⟨⟨v,inside,?_⟩,h.1,r⟩
  intro i j ij
  obtain ⟨g,t,a⟩ := h.edge (E.point_lt.mpr ij) (r i) (r j)
  obtain ⟨f,b⟩ := C.rows.decode t
  exact ⟨ij,inside i,f,(C.family i j f).mpr ⟨g,t,b⟩,C.rows.value t b a⟩

namespace ReadsPath
variable (r : C.ReadsPath m p)
include r

theorem decode {i x : M.Domain} (t : Rd_entry_d i x m) :
    ∃ j : H.ToType, i = E.point j ∧ x = E.point (p.val j) := by
  obtain ⟨_,g⟩ := r.fn
  obtain ⟨j,rfl⟩ := E.points (g.bound_l t).1
  exact ⟨j,rfl,Transitions.value_unique g t (r.at_point j)⟩

theorem write : Path_d D (E.val H) m := by
  refine ⟨r.fn,?_,?_⟩
  · intro i x t
    obtain ⟨j,rfl,rfl⟩ := r.decode t
    exact C.label_d.mpr (p.mem j)
  intro i j x y ij ix jy
  obtain ⟨a,rfl,rfl⟩ := r.decode ix
  obtain ⟨b,rfl,rfl⟩ := r.decode jy
  obtain ⟨_,_,f,h,e⟩ := p.edge (E.point_lt.mp ij)
  obtain ⟨g,l,v⟩ := (C.family _ _ _).mp h
  exact ⟨g,l,e ▸ v _ (C.label_d.mpr (p.mem a))⟩

theorem eq_iff (s : C.ReadsPath n q) : m = n ↔ p = q := by
  constructor
  · rintro rfl
    apply MorassDiagram.Path.ext
    exact funext fun i => E.point_inj (r.write.eq (r.at_point i) (s.at_point i))
  rintro rfl
  apply r.write.ext E.zf s.write
  intro i x y u v
  obtain ⟨j,rfl,rfl⟩ := r.decode u
  exact s.write.eq (s.at_point j) v

theorem below_iff (s : C.ReadsPath n q) : Below_d D m n ↔ p.Below q := by
  constructor
  · rintro ⟨a,x,y,u,v,l,w⟩
    obtain ⟨i,rfl,rfl⟩ := r.decode u
    obtain rfl := s.write.eq v (s.at_point i)
    refine ⟨i,E.point_lt.mp l,?_⟩
    intro j ij
    obtain ⟨g,t,b,d⟩ := w _ _ _ (E.point_lt.mpr ij) (r.at_point j) (s.at_point j)
    obtain ⟨f,e⟩ := C.rows.decode t
    exact ⟨f,(C.family _ _ _).mpr ⟨g,t,e⟩,C.rows.value t e b,C.rows.value t e d⟩
  rintro ⟨i,l,h⟩
  refine ⟨_,_,_,r.at_point i,s.at_point i,E.point_lt.mpr l,?_⟩
  intro j y b ij jy jb
  obtain ⟨k,rfl,rfl⟩ := r.decode jy
  obtain rfl := s.write.eq jb (s.at_point k)
  obtain ⟨f,v,t,w⟩ := h k (E.point_lt.mp ij)
  obtain ⟨g,a,e⟩ := (C.family _ _ _).mp v
  exact ⟨g,a,t ▸ e _ (C.label_d.mpr (p.mem i)),w ▸ e _ (C.label_d.mpr (q.mem i))⟩

end ReadsPath
end Drawing
end InfinitaryCombinatorics.Constructible
