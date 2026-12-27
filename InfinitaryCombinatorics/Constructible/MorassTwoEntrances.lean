import InfinitaryCombinatorics.Principles.MorassTwo.Entrances
import InfinitaryCombinatorics.Constructible.MorassTwoRouted
import InfinitaryCombinatorics.Constructible.MorassTwoDirectSystem
import InfinitaryCombinatorics.Constructible.MorassTwoPanels

/-! # Native entrance actions and induced limits

The upper actions and the projection are read from the same codes.
The limit result is valid even when the outer limit has countable
cofinality and the projected widths jump there.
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
variable {C : Drawing E D H θ} {a b c : H.ToType} {m U V P R : M.Domain}
variable {J : E.Axis.{u}} {S : Stages C.native J.ToType}

theorem Reads.fixedEntrance_iff {f : Embedding C.native a b} (r : C.Reads m f) (l : c ≤ a) :
    FixedEntrance_d D (E.point c) m ↔ f.FixedEntrance c := by
  constructor
  · intro fix x xc p eq
    subst c
    exact E.point_inj (r.point_eq (p := p) l
      (fix _ (E.point_lt.mpr xc) _ (C.label_d.mpr p.mem))).symm
  intro fix z zc t lab
  obtain ⟨x,xc,rfl⟩ := E.below zc
  obtain ⟨y,hy,rfl⟩ := C.label_of_code lab
  let p : Point C.native := ⟨c,y,hy⟩
  have q := r.point p l
  rw [fix x xc p rfl] at q
  exact q

theorem ReadsFamily.goodEntrance_iff (r : C.ReadsFamily U S.θ S.F)
    {i k : J.ToType} (ik : i < k) :
    GoodEntrance_d D U (E.point i) (E.point k) (E.point (S.θ i)) (E.point (S.θ k)) ↔
      ∃ f ∈ S.F i k, ∃ c, f.RightAt c ∧ f.FixedEntrance c := by
  constructor
  · rintro ⟨m,_,l,right,fix⟩
    obtain ⟨c,ca,rfl⟩ := E.below right.1
    obtain ⟨f,hf,a⟩ := r.get l
    exact ⟨f,hf,c,a.right_iff.mp right,(a.fixedEntrance_iff ca.le).mp fix⟩
  rintro ⟨f,hf,c,right,fix⟩
  obtain ⟨m,l,a⟩ := r.put ik hf
  exact ⟨m,_,l,a.right_iff.mpr right,(a.fixedEntrance_iff right.lt.le).mpr fix⟩

theorem ReadsFamily.goodEntrances_iff (r : C.ReadsFamily U S.θ S.F) :
    GoodEntrances_d D U (E.val J) ↔ S.FixedEntrances := by
  constructor
  · intro h i k last
    obtain ⟨_,ci⟩ := r.cell i
    obtain ⟨_,ck⟩ := r.cell k
    exact (r.goodEntrance_iff last.1).mp
      (h _ (E.point_mem k) _ (E.point_lt.mpr last.1) (E.last.mpr last) _ _ _ _ ci ck)
  intro h y yj x xy step a A b B ci ck
  obtain ⟨k,rfl⟩ := E.points (H := J) yj
  obtain ⟨i,l,rfl⟩ := E.below xy
  obtain rfl := r.width ci
  obtain rfl := r.width ck
  exact (r.goodEntrance_iff l).mpr (h i k (E.last.mp step))

end Drawing

namespace Coordinates
variable (E : Coordinates M) (K : E.Axis.{u}) {P R U V : M.Domain}

def FreeRoute (V R P D U : M.Domain) : Prop :=
  ZeroPlan_d (E.val K) V R P ∧
  NarrowLevels_d D (E.val K) (E.val K) ∧
  (∀ i, M.mem i (E.val K) → Light_d (pairs E.zf) (E.val K) U i) ∧
  ∃ C : Drawing E D K K, ∃ S : Stages C.native K.ToType,
    C.ReadsFamily U S.θ S.F ∧ S.Spans ∧ (∀ x, ∃ i, x < S.θ i) ∧
    (∀ j i, LastBefore i j → C.Entrance S P i j) ∧ S.FixedEntrances ∧
    ∃ W : RowDomain E V K K, S.IsProjection W.diagram

theorem freeRoute_iff :
    (FreeRoute_d (pairs E.zf) (E.val K) V R P D U ∧ Diagram_d V (E.val K)) ↔
      E.FreeRoute K V R P D U := by
  constructor
  · rintro ⟨⟨q,t,f⟩,d⟩
    obtain ⟨n,w,C,S,r,sp,c,b,v⟩ := (E.routed_iff K).mp ⟨t,d⟩
    exact ⟨q,n,w,C,S,r,sp,c,b,r.goodEntrances_iff.mp f,v⟩
  rintro ⟨q,n,w,C,S,r,sp,c,b,f,v⟩
  obtain ⟨t,d⟩ := (E.routed_iff K).mpr ⟨n,w,C,S,r,sp,c,b,v⟩
  exact ⟨⟨q,t,r.goodEntrances_iff.mpr f⟩,d⟩

end Coordinates

namespace Universe
variable {α β γ δ : Ordinal.{u}} {D U V L₁ : L.{u}.Domain}
variable {C : Drawing inner.coordinates D (inner.axis α) (inner.axis β)}
variable {S : Stages C.native γ.ToType}

theorem fixed_limit_in_L (r : C.ReadsFamily (J := inner.axis γ) U S.θ S.F)
    (ctx : LimitProjection innerZF D (inner.val α) U V (inner.val γ) L₁ (inner.val δ))
    (ln : L.IsLimitOrdinal (inner.val α)) (good : S.FixedEntrances) :
    ∃ R F A, C.Induced (J := inner.axis γ) S (inner.axis δ) U V R F A := by
  obtain ⟨_,_,_,p⟩ := ctx.induce_iff.mpr (ctx.good_min ln (r.goodEntrances_iff.mpr good))
  exact ⟨_,_,_,(induced_in_L_iff r ctx).mp p⟩

theorem free_route_in_L (h : RegularInL α) (d : Diagram_d V (inner.val α))
    (n : NarrowLevels_d V (inner.val α) (inner.val α)) (r : ResetsThrough_d V (inner.val α))
    (R : L.{u}.Domain) :
    ∃ P D U, inner.coordinates.FreeRoute (inner.axis α) V R P D U := by
  obtain ⟨P,D,U,p⟩ := free_route h.base ⟨h.base.ord,d⟩ n r R
  exact ⟨P,D,U,(inner.coordinates.freeRoute_iff (inner.axis α)).mp ⟨p,d⟩⟩

end Universe
end InfinitaryCombinatorics.Constructible
