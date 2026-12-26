import InfinitaryCombinatorics.Constructible.MorassTwoFamily

/-! # Reading a complete successor family

Both directions treat *all* lower choices at the top row and a
single right branch modulo equality on the truncation. In particular
this is not a translation of a selected pair of left and right maps.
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

theorem amalgamation_iff (ij : i < j) :
    Amalgamation_d D U (E.point i) (E.point j) (E.point (T i)) (E.point (T j)) ↔
      Amalgamation (F i j) := by
  constructor
  · rintro ⟨all,m,z,u,p,q⟩
    obtain ⟨d,_,rfl⟩ := E.below p.1
    obtain ⟨f,hf,R⟩ := B.get u
    refine ⟨f,d,R.right_iff.mp p,Set.ext fun t => ?_⟩
    constructor
    · intro ht
      obtain ⟨n,v,Q⟩ := B.put ij ht
      rcases q n v with y|⟨g,a⟩
      · exact .inl ((Q.equal_iff R).mp y)
      obtain ⟨e,s,d,rfl⟩ := C.decode_leg a.1
      exact .inr ⟨⟨e,s,d⟩,((Q.left_iff s d).mp a).symm⟩
    rintro (rfl|⟨e,rfl⟩)
    · exact hf
    have l := C.leg_code e.val
    rw [e.property.1,e.property.2] at l
    obtain ⟨n,v,w⟩ := all _ l
    obtain ⟨g,hg,Q⟩ := B.get v
    rw [(Q.left_iff e.property.1 e.property.2).mp w] at hg
    exact hg
  rintro ⟨f,d,p,z⟩
  constructor
  · intro g t
    obtain ⟨e,s,b,rfl⟩ := C.decode_leg t
    have r : Embedding.left e s b ∈ F i j := by
      rw [z]
      exact .inr ⟨⟨e,s,b⟩,rfl⟩
    obtain ⟨m,u,R⟩ := B.put ij r
    exact ⟨m,u,(R.left_iff s b).mpr rfl⟩
  have r : f ∈ F i j := by rw [z]; exact .inl rfl
  obtain ⟨m,u,R⟩ := B.put ij r
  refine ⟨m,E.point d,u,R.right_iff.mpr p,?_⟩
  intro n v
  obtain ⟨t,ht,Q⟩ := B.get v
  rw [z] at ht
  rcases ht with e | ⟨e,rfl⟩
  · exact .inl ((Q.equal_iff R).mpr e)
  exact .inr ⟨_,(Q.left_iff e.property.1 e.property.2).mpr rfl⟩

end ReadsFamily
end Drawing
end InfinitaryCombinatorics.Constructible
