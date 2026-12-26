import InfinitaryCombinatorics.Constructible.MorassTwoVertical
import InfinitaryCombinatorics.Constructible.MorassTwoRight
import InfinitaryCombinatorics.Principles.MorassTwo.Stages
import MorassTwoStages

/-! # Reading a whole family of upper embeddings

All rows and embeddings use one upper table `U` over one lower code
`D`. The presentation asserts exactly the two membership directions,
with no hypothesis about composites, common factors or amalgamation.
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
variable {J : E.Axis.{u}} {U : M.Domain}

structure ReadsFamily (U : M.Domain) (T : J.ToType → H.ToType)
    (F : ∀ i j, Set (Embedding (C.native) (T i) (T j))) : Prop where
  table : Morass.Table_d U (E.val J)
  cell : ∀ i, ∃ A, Cell_d U (E.point i) (E.point (T i)) A
  positive : ∀ i, (Iio (T i)).Nonempty
  get : ∀ {i j : J.ToType} {m}, Leg_d U (E.point i) (E.point j) m →
    ∃ f ∈ F i j, C.Reads m f
  put : ∀ {i j f}, i < j → f ∈ F i j → ∃ m, Leg_d U (E.point i) (E.point j) m ∧ C.Reads m f

theorem read_family (s : Stages_d D U (E.val J))
    (bound : ∀ i, M.mem i (E.val J) → ∀ w A, Cell_d U i w A → M.mem w (E.val H)) :
    ∃ T : J.ToType → H.ToType, ∃ F, C.ReadsFamily U T F := by
  have rows (i : J.ToType) : ∃ x : H.ToType, ∃ A, Cell_d U (E.point i) (E.point x) A := by
    obtain ⟨w,A,a⟩ := s.1.cell (E.point_mem i)
    obtain ⟨x,rfl⟩ := E.points (bound _ (E.point_mem i) _ _ a)
    exact ⟨x,A,a⟩
  choose T A c using rows
  let F (i j : J.ToType) : Set (Embedding (C.native) (T i) (T j)) :=
    {f | ∃ m, Leg_d U (E.point i) (E.point j) m ∧ C.Reads m f}
  refine ⟨T,F,s.1,fun _ => ⟨_,c _⟩,?_,?_,fun _ r => r⟩
  · intro i
    obtain ⟨_,m⟩ := (s.2 _ (E.point_mem i) _ _ (c i)).2.1
    obtain ⟨x,l,_⟩ := E.below m
    exact ⟨x,l⟩
  intro i j m g
  obtain ⟨f,t⟩ := C.read_embedding ((s.row (E.point_mem j) (c j)).map (c i) g)
  exact ⟨f,⟨m,g,t⟩,t⟩

end Drawing

namespace Drawing
variable {C : Drawing E D H θ}
variable {J : E.Axis.{u}} {U : M.Domain}
variable {T : J.ToType → H.ToType}
variable {F : ∀ i j, Set (Embedding (C.native) (T i) (T j))}
variable {i j k : J.ToType} {m n r : M.Domain}

namespace ReadsFamily
variable (B : C.ReadsFamily U T F)
include B

theorem width {x A : M.Domain} (c : Cell_d U (E.point i) x A) : x = E.point (T i) := by
  obtain ⟨_,u⟩ := B.cell i
  exact (B.table.eq (E.point_mem i) c u).1

theorem triple_iff (ij : i < j) (jk : j < k) :
    Triple_d D U (E.point i) (E.point j) (E.point k) (E.point (T i)) ↔
      (∀ f ∈ F i j, ∀ g ∈ F j k, Embedding.thenMap f g ∈ F i k) ∧
      (∀ t ∈ F i k, ∃ f ∈ F i j, ∃ g ∈ F j k, t = Embedding.thenMap f g) := by
  constructor
  · rintro ⟨product,factor⟩
    constructor
    · intro f hf g hg
      obtain ⟨m,u,R⟩ := B.put ij hf
      obtain ⟨n,v,Q⟩ := B.put jk hg
      obtain ⟨_,w,z⟩ := product _ _ u v
      obtain ⟨t,ht,P⟩ := B.get w
      exact (R.vertical_iff Q P).mp z ▸ ht
    intro t ht
    obtain ⟨m,u,P⟩ := B.put (ij.trans jk) ht
    obtain ⟨_,_,v,w,z⟩ := factor _ u
    obtain ⟨f,hf,R⟩ := B.get v
    obtain ⟨g,hg,Q⟩ := B.get w
    exact ⟨f,hf,g,hg,(R.vertical_iff Q P).mp z⟩
  rintro ⟨product,factor⟩
  constructor
  · intro m n u v
    obtain ⟨f,hf,R⟩ := B.get u
    obtain ⟨g,hg,Q⟩ := B.get v
    obtain ⟨t,w,P⟩ := B.put (ij.trans jk) (product _ hf _ hg)
    exact ⟨t,w,(R.vertical_iff Q P).mpr rfl⟩
  intro m u
  obtain ⟨t,ht,P⟩ := B.get u
  obtain ⟨f,hf,g,hg,rfl⟩ := factor t ht
  obtain ⟨n,v,R⟩ := B.put ij hf
  obtain ⟨r,w,Q⟩ := B.put jk hg
  exact ⟨n,r,v,w,(R.vertical_iff Q P).mpr rfl⟩

theorem join_iff {f g : Embedding (C.native) (T i) (T k)}
    (R : C.Reads m f) (Q : C.Reads n g) :
    Jensen.MorassTwo.Join_d D U (E.point i) (E.point k) (E.point (T i)) m n ↔
      ∃ j, i < j ∧ j < k ∧ ∃ t ∈ F j k, ∃ p ∈ F i j, ∃ q ∈ F i j,
        f = Embedding.thenMap p t ∧ g = Embedding.thenMap q t := by
  constructor
  · rintro ⟨j,jk,ij,_,_,_,u,v,w,d,e⟩
    obtain ⟨z,zk,rfl⟩ := E.below jk
    obtain ⟨t,ht,L⟩ := B.get u
    obtain ⟨p,hp,P⟩ := B.get v
    obtain ⟨q,hq,N⟩ := B.get w
    exact ⟨z,E.point_lt.mp ij,zk,t,ht,p,hp,q,hq,
      (P.vertical_iff L R).mp d,(N.vertical_iff L Q).mp e⟩
  rintro ⟨j,ij,jk,t,ht,p,hp,q,hq,rfl,rfl⟩
  obtain ⟨a,u,L⟩ := B.put jk ht
  obtain ⟨b,v,P⟩ := B.put ij hp
  obtain ⟨c,w,N⟩ := B.put ij hq
  exact ⟨_,E.point_lt.mpr jk,E.point_lt.mpr ij,a,b,c,u,v,w,
    (P.vertical_iff L R).mpr rfl,(N.vertical_iff L Q).mpr rfl⟩

end ReadsFamily
end Drawing
end InfinitaryCombinatorics.Constructible
