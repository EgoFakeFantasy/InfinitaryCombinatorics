import InfinitaryCombinatorics.Constructible.MorassIndex

/-! # A pointwise translation of the internal diagram

A native diagram on the same levels recovers the internal table laws.
The splitting clause uses equality only on the indicated source.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square

universe u v
variable {M : Structure.{v}} {H θ : Ordinal.{u}} {D : M.Domain}
variable {E : Ordinals.{u,v} M}

namespace Chart
variable (C : Chart E D H θ)
variable {i j k : H.ToType} {x y z : θ.ToType} {g t r : M.Domain}
variable {f l m : θ.ToType → θ.ToType}

structure Laws : Prop where
  inhabited : ∀ i, (C.L i).Nonempty
  root : ∀ i, (¬ ∃ j, j < i) → ∃ x, C.L i = {x}
  strict : ∀ {i j f}, f ∈ C.F i j → StrictMonoOn f (C.L i)
  triangle : ∀ {i j k}, i < j → j < k → C.Triangle i j k
  split : ∀ {i j}, LastBefore i j → C.Split i j
  joint : ∀ {i k f l}, i < k → (¬ ∃ j, LastBefore j k) →
    f ∈ C.F i k → l ∈ C.F i k → C.Joint i k f l
  cover : ∀ {i j}, i < j → C.Covered j

theorem read (d : Diagram_d D (E.val H)) : C.Laws := by
  have row (i : H.ToType) := d.row (E.point_mem i) (C.cell i)
  constructor
  · intro i
    obtain ⟨_,a⟩ := (row i).2.1
    obtain ⟨x,b,_⟩ := C.labels a
    exact ⟨x,b⟩
  · exact fun i h => C.root_iff.mp ((row i).2.2.1 ((E.at_zero i).mpr h))
  · rintro i j f ⟨g,a,p⟩
    exact (C.arrow_iff a p).mp ((row j).map (E.point_lt.mpr a.1) (C.cell i) a.2)
  · exact fun {_ j k} ij jk => (C.triangle_iff ij jk).mp
      ((row k).triangle (E.point_lt.mpr ij) (E.point_lt.mpr jk) (C.cell j))
  · exact fun {i j} a => (C.split_iff a.1).mp ((row j).fork (E.last.mpr a) (C.cell i))
  · rintro i k f l ik h ⟨g,a,p⟩ ⟨t,b,q⟩
    exact (C.joint_iff a b p q).mp ((row k).directed (E.point_limit ik h)
      (E.point_lt.mpr ik) a.2 b.2)
  exact fun {_ j} ij => C.covered_iff.mp fun _ y =>
    (row j).cover (E.point_lt.mpr ij) y

theorem write (h : C.Laws) : Diagram_d D (E.val H) := by
  refine ⟨C.table,?_⟩
  intro a ah w A c
  obtain ⟨j,rfl⟩ := E.points ah
  obtain ⟨rfl,rfl⟩ := C.table.eq ah c (C.cell j)
  obtain ⟨y,hy⟩ := h.inhabited j
  refine ⟨C.ord j,⟨E.point y,hy⟩,fun e => C.root_iff.mpr (h.root j ((E.at_zero j).mp e)),
    ?_,?_,?_,?_,?_⟩
  · intro b bj _ _ z g e
    obtain ⟨i,ij,rfl⟩ := E.below bj
    obtain ⟨rfl,rfl⟩ := C.table.eq (E.point_mem i) z (C.cell i)
    have a : C.Member i j g := ⟨ij,e⟩
    obtain ⟨f,p⟩ := C.decode a
    exact (C.arrow_iff a p).mpr (h.strict (f := f) ⟨_,a,p⟩)
  · intro b bj _ _ z u ub
    obtain ⟨k,kj,rfl⟩ := E.below bj
    obtain ⟨i,ik,rfl⟩ := E.below ub
    obtain ⟨rfl,rfl⟩ := C.table.eq (E.point_mem k) z (C.cell k)
    exact (C.triangle_iff ik kj).mpr (h.triangle ik kj)
  · intro b bj _ _ z s
    obtain ⟨i,ij,rfl⟩ := E.below bj
    obtain ⟨rfl,rfl⟩ := C.table.eq (E.point_mem i) z (C.cell i)
    exact (C.split_iff ij).mpr (h.split (E.last.mp s))
  · intro lim b bj g t m n
    obtain ⟨i,ij,rfl⟩ := E.below bj
    have a : C.Member i j g := ⟨ij,m⟩
    have b : C.Member i j t := ⟨ij,n⟩
    obtain ⟨f,p⟩ := C.decode a
    obtain ⟨l,q⟩ := C.decode b
    exact (C.joint_iff a b p q).mpr (h.joint ij (E.no_last lim) ⟨_,a,p⟩ ⟨_,b,q⟩)
  intro b bj
  obtain ⟨i,ij,rfl⟩ := E.below bj
  exact C.covered_iff.mpr (h.cover ij)

theorem diagram_iff : Diagram_d D (E.val H) ↔ C.Laws := ⟨C.read,C.write⟩

def native (h : C.Laws) : MorassDiagram H.ToType θ.ToType where
  L := C.L
  F := C.F
  maps := fun a => C.maps a
  strict := h.strict
  compose := fun ij jk a b => (h.triangle ij jk).1 _ a _ b
  factor := fun ij jk m => (h.triangle ij jk).2 _ m
  successor := by
    intro i j l
    obtain ⟨_,f,a,⟨x,b,d,e⟩,all⟩ := h.split l
    exact ⟨f,a,fun _ y => C.outside (h.strict a) b d e y,all⟩
  directed := fun ij n a b => h.joint ij n a b
  cover := fun ij y => h.cover ij _ y

end Chart

end InfinitaryCombinatorics.Constructible
