import InfinitaryCombinatorics.Constructible.MorassTwoProjectedTowers
import InfinitaryCombinatorics.Constructible.MorassTwoRoute
import MorassTwoRequestPlan

/-! # Prescribed projections and successor requests in native coordinates

The same witness reads the chosen entrances and the strict projection.
At a limit the lower height can jump. No continuity at all such stages
is built into the native predicate.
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


variable {U V P j κ N L a : M.Domain}

theorem Drawing.ReadsFamily.follows_iff {J : E.Axis.{u}} {C : Drawing E D H θ}
    {S : Stages C.native J.ToType} (r : C.ReadsFamily U S.θ S.F) (k : J.ToType) :
    Follows_d P D U (E.point k) ↔ ∀ i, LastBefore i k → C.Entrance S P i k := by
  constructor
  · intro h i p
    exact (r.row_rule_iff.mp (h (succ_nonlimit E.zf (E.last.mpr p)))).1 i p
  intro h nl
  apply r.row_rule_iff.mpr
  refine ⟨h,?_⟩
  rintro ⟨i,m⟩ n
  exact (nl (E.point_limit m n)).elim

namespace Coordinates
variable (E : Coordinates M) (K : E.Axis.{u})

def Routed (P D U V : M.Domain) : Prop :=
  NarrowLevels_d D (E.val K) (E.val K) ∧
  (∀ i, M.mem i (E.val K) → Light_d (pairs E.zf) (E.val K) U i) ∧
  ∃ C : Drawing E D K K, ∃ S : Stages C.native K.ToType,
    C.ReadsFamily U S.θ S.F ∧ S.Spans ∧ (∀ x, ∃ i, x < S.θ i) ∧
    (∀ j i, LastBefore i j → C.Entrance S P i j) ∧
    ∃ W : RowDomain E V K K, S.IsProjection W.diagram

theorem routed_iff :
    (Routed_d (pairs E.zf) (E.val K) V P D U ∧ Diagram_d V (E.val K)) ↔
      E.Routed K P D U V := by
  constructor
  · rintro ⟨⟨p,v,f⟩,d⟩
    obtain ⟨n,w,C,S,r,sp,c⟩ := (E.proper_pair_iff K).mp p
    exact ⟨n,w,C,S,r,sp,c,fun j => (r.follows_iff j).mp (f _ (E.point_mem j)),
      r.projection_iff.mp ⟨v,d⟩⟩
  rintro ⟨n,w,C,S,r,sp,c,f,v⟩
  obtain ⟨p,d⟩ := r.projection_iff.mpr v
  refine ⟨⟨(E.proper_pair_iff K).mpr ⟨n,w,C,S,r,sp,c⟩,p,?_⟩,d⟩
  intro j jk
  obtain ⟨i,rfl⟩ := E.points (H := K) jk
  exact (r.follows_iff i).mpr (f i)

theorem NativeTower.match_step {w J c t G b B : M.Domain}
    (base : Base E.zf w κ) (tower : E.NativeTower κ D N U L j a)
    (view : Projects_d U V L) (st : Stage E.zf V J) (lj : M.mem L J)
    (last : Cell_d V L b B) (idx : SplitIndex_d V j L a c)
    (entry : Map_d D c a t) (next : M.SuccessorOf G L) :
    ∃ F Q T m, E.NativeTower κ F Q T G L b ∧ Projects_d T V G ∧
      Copies_d N D F ∧ Copies_d L U T ∧ Leg_d T j L m ∧
      Right_d F a b c m ∧ Jensen.MorassTwo.First_d F c t m := by
  obtain ⟨F,Q,T,m,⟨ext,_,⟨_,up⟩,s⟩,v⟩ :=
    MatchedTower_d.advance ⟨(E.tower_iff base.ord).mpr tower,view⟩ base st lj last idx entry next
  obtain ⟨_,_,_,_,_,copy,_,_,_,rt,fst⟩ := ext
  exact ⟨F,Q,T,m,(E.tower_iff base.ord).mp s,v,copy,up.1.1,up.2.2.1,rt,fst⟩

end Coordinates

theorem Universe.routed_in_L {α : Ordinal.{u}} (h : Universe.RegularInL α)
    {V P : Universe.L.{u}.Domain} (d : Diagram_d V (Universe.inner.val α))
    (n : NarrowLevels_d V (Universe.inner.val α) (Universe.inner.val α))
    (r : ResetsThrough_d V (Universe.inner.val α)) (p : SplitPlan_d (Universe.inner.val α) V P)
    (c : ContinuousAtOmega_d (Universe.inner.val omega0) (Universe.inner.val α) V) :
    ∃ D U, Universe.inner.coordinates.Routed (Universe.inner.axis α) P D U V := by
  obtain ⟨D,U,t⟩ := route_continuous h.base ⟨h.base.ord,d⟩ n r p c
  exact ⟨D,U,(Universe.inner.coordinates.routed_iff (Universe.inner.axis α)).mp ⟨t,d⟩⟩


theorem Universe.routed_requests_in_L {α : Ordinal.{u}} (h : Universe.RegularInL α)
    {V : Universe.L.{u}.Domain} (d : Diagram_d V (Universe.inner.val α))
    (n : NarrowLevels_d V (Universe.inner.val α) (Universe.inner.val α))
    (r : ResetsThrough_d V (Universe.inner.val α))
    (c : ContinuousAtOmega_d (Universe.inner.val omega0) (Universe.inner.val α) V)
    (R : Universe.L.{u}.Domain) :
    ∃ P D U, RequestPlan_d (Universe.inner.val α) V R P ∧
      Universe.inner.coordinates.Routed (Universe.inner.axis α) P D U V := by
  obtain ⟨P,p⟩ := request_plan (show Stage Universe.innerZF V (Universe.inner.val α) from
    ⟨h.base.ord,d⟩) ⟨_,h.base.wk⟩ n R
  obtain ⟨D,U,t⟩ := Universe.routed_in_L h d n r p.1 c
  exact ⟨P,D,U,p,t⟩

end InfinitaryCombinatorics.Constructible
