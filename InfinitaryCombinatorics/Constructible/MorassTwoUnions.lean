import InfinitaryCombinatorics.Constructible.MorassTwoFamily

/-! # The three limit coverings on the given table

The level union excludes the top. The point and arrow unions include
it. Source and target equalities for a lifted arrow are established
separately before identifying the arrow by its graph.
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
variable {J : E.Axis.{u}} {U : M.Domain}
variable {T : J.ToType → H.ToType}
variable {F : ∀ i j, Set (Embedding (C.native) (T i) (T j))}
variable {i j k : J.ToType} {m n r : M.Domain}

namespace ReadsFamily
variable (B : C.ReadsFamily U T F)
include B

theorem level_union_iff :
    LevelUnion_d U (E.point k) (E.point (T k)) ↔
      ∀ x < T k, ∃ j, j < k ∧ ∃ f ∈ F j k, ∃ y < T j, Embedding.level f y = x := by
  constructor
  · intro s x hx
    obtain ⟨z,zk,a,A,m,t,w,y,v,p⟩ := s _ (E.point_lt.mpr hx)
    obtain ⟨j,jk,rfl⟩ := E.below zk
    obtain rfl := B.width t
    obtain ⟨q,l,rfl⟩ := E.below v
    obtain ⟨f,hf,R⟩ := B.get w
    exact ⟨j,jk,f,hf,q,l,(E.point_inj (R.level_eq l.le p)).symm⟩
  intro s y hy
  obtain ⟨x,hx,rfl⟩ := E.below hy
  obtain ⟨j,jk,f,hf,v,l,rfl⟩ := s x hx
  obtain ⟨_,c⟩ := B.cell j
  obtain ⟨_,u,R⟩ := B.put jk hf
  exact ⟨_,E.point_lt.mpr jk,_,_,_,c,u,_,E.point_lt.mpr l,R.level _ l.le⟩

theorem point_union_iff :
    PointUnion_d D U (E.point k) (E.point (T k)) ↔
      ∀ x : Point (C.native), x.level ≤ T k →
        ∃ j, j < k ∧ ∃ f ∈ F j k, ∃ y : Point (C.native),
          y.level ≤ T j ∧ Embedding.point f y = x := by
  constructor
  · intro s x hx
    obtain ⟨z,zk,a,_,_,_,_,c,w,r,t,u,v⟩ :=
      s _ _ (E.le_d.mpr hx) (C.label_d.mpr x.mem)
    obtain ⟨j,jk,rfl⟩ := E.below zk
    obtain rfl := B.width c
    obtain ⟨i,l,rfl⟩ := E.at_most r
    obtain ⟨y,hy,rfl⟩ := C.label_of_code t
    obtain ⟨f,hf,R⟩ := B.get w
    let q : Point (C.native) := ⟨i,y,hy⟩
    exact ⟨j,jk,f,hf,q,l,Point.ext
      ((f.point_level q l).trans (E.point_inj (R.level_eq l u)).symm)
      (E.point_inj (R.point_eq (p := q) l v)).symm⟩
  intro s u v l t
  obtain ⟨i,ik,rfl⟩ := E.at_most l
  obtain ⟨y,hy,rfl⟩ := C.label_of_code t
  let q : Point (C.native) := ⟨i,y,hy⟩
  obtain ⟨j,jk,f,hf,x,hx,e⟩ := s q ik
  obtain ⟨_,c⟩ := B.cell j
  obtain ⟨_,w,R⟩ := B.put jk hf
  have z := R.level _ hx
  have r := R.point x hx
  rw [← f.point_level _ hx,e] at z
  rw [e] at r
  exact ⟨_,E.point_lt.mpr jk,_,_,_,_,_,c,w,E.le_d.mpr hx,C.label_d.mpr x.mem,z,r⟩

theorem arrow_union_iff :
    ArrowUnion_d D U (E.point k) (E.point (T k)) ↔
      ∀ t : Arrow (C.native), t.dst ≤ T k →
        ∃ j, j < k ∧ ∃ f ∈ F j k, ∃ e : Arrow (C.native),
          e.dst ≤ T j ∧ Embedding.arrow f e = t := by
  constructor
  · intro s t ht
    obtain ⟨z,zk,a,_,_,_,_,_,c,m,r,p,u,v,w⟩ :=
      s _ _ _ (E.le_d.mpr ht) (C.leg_code t)
    obtain ⟨j,jk,rfl⟩ := E.below zk
    obtain rfl := B.width c
    obtain ⟨i,l,rfl⟩ := E.at_most r
    obtain ⟨b,_,rfl⟩ := E.below p.1
    obtain ⟨e,rfl,rfl,rfl⟩ := C.decode_leg p
    obtain ⟨f,hf,R⟩ := B.get m
    exact ⟨j,jk,f,hf,e,l,C.code_inj
      ((f.source e l).trans (E.point_inj (R.level_eq (e.lt.le.trans l) u)).symm)
      ((f.target e l).trans (E.point_inj (R.level_eq l v)).symm) (R.image_eq l w).symm⟩
  intro s u v t l p
  obtain ⟨i,ik,rfl⟩ := E.at_most l
  obtain ⟨b,_,rfl⟩ := E.below p.1
  obtain ⟨d,rfl,rfl,rfl⟩ := C.decode_leg p
  obtain ⟨j,jk,f,hf,e,he,rfl⟩ := s d ik
  obtain ⟨_,c⟩ := B.cell j
  obtain ⟨_,w,R⟩ := B.put jk hf
  rw [f.source e he,f.target e he]
  exact ⟨_,E.point_lt.mpr jk,_,_,_,_,_,_,c,w,E.le_d.mpr he,C.leg_code e,
    R.level _ (e.lt.le.trans he),R.level _ he,R.arrow _ he⟩

end ReadsFamily
end Drawing
end InfinitaryCombinatorics.Constructible
