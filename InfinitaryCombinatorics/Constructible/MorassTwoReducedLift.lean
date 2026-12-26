import InfinitaryCombinatorics.Constructible.MorassTwoSmallLift
import InfinitaryCombinatorics.Constructible.MorassTwoTowers

/-! # Unique representatives for native terminal embeddings

Uniqueness concerns membership in the selected registry. No
canonical representative is asserted among all off-domain codes.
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


variable {I : E.Axis.{u}} {U T P b : M.Domain}
namespace Drawing.ReadsFamily
variable {C : Drawing E D H θ} {S : Stages C.native I.ToType}

theorem reduced_iff (r : C.ReadsFamily T S.θ S.F) (j : I.ToType)
    (add : Append_d U (E.point j) T b P) :
    ReducedEnd_d D U (E.point j) T ↔
    ∀ i, i < j → ∀ f ∈ S.F i j, ∃! m, Leg_d T (E.point i) (E.point j) m ∧ C.Reads m f := by
  constructor
  · intro h i ij f m
    obtain ⟨_,c⟩ := r.cell i
    have a := E.point_lt.mpr ij
    obtain ⟨t,q,v⟩ := r.put ij m
    refine ⟨t,⟨q,v⟩,?_⟩
    rintro g ⟨l,w⟩
    exact h _ a _ _ ((add.1 _ a _ _).mp c) _ _ l q ((w.equal_iff v).mpr rfl)
  intro h i ij a B c m n s t e
  obtain ⟨i,l,rfl⟩ := E.below ij
  obtain rfl := r.width ((add.1 _ ij _ _).mpr c)
  obtain ⟨f,hf,p⟩ := r.get s
  obtain ⟨g,_,q⟩ := r.get t
  obtain rfl := (p.equal_iff q).mp e
  exact (h i l f hf).unique ⟨s,p⟩ ⟨t,q⟩

end Drawing.ReadsFamily

namespace Universe
variable {α β γ δ κ : Ordinal.{u}} {D U V L₀ J G R Q A F T : L.{u}.Domain}
variable {C : Drawing inner.coordinates D (inner.axis α) (inner.axis β)}
variable {S : Stages C.native γ.ToType}

theorem small_lift_in_L_iff (r : C.ReadsFamily (J := inner.axis γ) U S.θ S.F)
    (ctx : LimitProjection innerZF D (inner.val α) U V (inner.val γ) L₀ (inner.val δ))
    (jt : L.SuccessorOf J (inner.val δ)) (gh : L.SuccessorOf G (inner.val γ)) :
    SmallLift_d (pairs innerZF) (inner.val κ) D U V (inner.val γ) (inner.val δ) J G R Q A F T ↔
      C.Induced (J := inner.axis γ) S (inner.axis δ) U V R Q A ∧
      DirectLower_d Q (inner.val δ) F ∧
      inner.coordinates.EndAt (inner.axis γ) (inner.axis δ) jt gh F U V A T ∧
      ReducedEnd_d F U (inner.val γ) T ∧
      inner.coordinates.NativeTower (inner.val κ) F J T G (inner.val γ) (inner.val δ) := by
  have e := reset_lift_in_L_iff (R := R) (Q := Q) (A := A) (F := F) (T := T) r ctx jt gh
  have t := inner.coordinates.tower_iff (D := F) (N := J) (U := T) (L := G)
    (j := inner.val γ) (a := inner.val δ) (inner.coordinates.ordinal (inner.axis κ))
  constructor
  · rintro ⟨u,l,v,m,h⟩
    obtain ⟨x,y,z⟩ := e.mp ⟨u,l,h.2.2.1,v⟩
    exact ⟨x,y,z,m,t.mp h⟩
  rintro ⟨x,y,z,m,h⟩
  obtain ⟨u,l,_,v⟩ := e.mpr ⟨x,y,z⟩
  exact ⟨u,l,v,m,t.mpr h⟩

theorem small_lift_in_L (r : C.ReadsFamily (J := inner.axis γ) U S.θ S.F)
    (h : RegularInL κ) (p : SmallStart_d (pairs innerZF) (inner.val κ)
      D (inner.val α) U V (inner.val γ) L₀ (inner.val δ))
    (jt : L.SuccessorOf J (inner.val δ)) (gh : L.SuccessorOf G (inner.val γ))
    (bound : BoundedOmega_d (inner.val omega0) (inner.val γ)) :
    ∃ R Q A F T, C.Induced (J := inner.axis γ) S (inner.axis δ) U V R Q A ∧
      DirectLower_d Q (inner.val δ) F ∧
      inner.coordinates.EndAt (inner.axis γ) (inner.axis δ) jt gh F U V A T ∧
      ReducedEnd_d F U (inner.val γ) T ∧
      inner.coordinates.NativeTower (inner.val κ) F J T G (inner.val γ) (inner.val δ) := by
  obtain ⟨_,_,_,_,_,t⟩ := p.lift_bounded h.base jt gh bound
  exact ⟨_,_,_,_,_,(small_lift_in_L_iff r ((projectionAt_iff innerZF).mp p.1) jt gh).mp t⟩

end Universe
end InfinitaryCombinatorics.Constructible
