import InfinitaryCombinatorics.Constructible.MorassTwoFreeFront
import InfinitaryCombinatorics.Constructible.MorassTwoContinuous
import InfinitaryCombinatorics.Constructible.MorassTwoReducedLift

/-! # Native completion for a chosen lower row

The drawing fixes the lower diagram, including its incoming arrows
at the limit. Every one of those arrows can be used as the next
entrance, without changing the upper table constructed so far.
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


namespace Coordinates
variable (E : Coordinates M) (I B : E.Axis.{v})
variable {κ U F J T G V R Q A : M.Domain}
variable (jt : M.SuccessorOf J (E.val B)) (gh : M.SuccessorOf G (E.val I))
variable {P : E.Axis.{v}} (C : Drawing E F (E.extend B jt) P)

def NativeFront (κ D U T V A : M.Domain) : Prop :=
  E.EndAt I B jt gh F U V A T ∧ ReducedEnd_d F U (E.val I) T ∧
  E.NativeTower κ F J T G (E.val I) (E.val B) ∧
  (∀ W L, ProjectionAt_d D (E.val B) U W (E.val I) L (E.val B) → Projects_d T W G) ∧
  ∀ e : Arrow C.native, E.point e.dst = E.val B →
    ∃ X K S Y b m, AfterFront_d (pairs E.zf) κ D (E.val B) U (E.val I) F J T G
      (E.point e.src) (C.code e) X K S Y b m

theorem front_iff (ok : M.IsOrdinal κ) (view : Diagram_d V G) :
    FrontCompletion_d (pairs E.zf) κ D (E.val B) U (E.val I) F J T G V A ↔
      E.NativeFront I B jt gh C κ D U T V A := by
  have eq := E.end_at_iff I B jt gh (fun _ h => E.axis_of_ordinal h)
    (F := F) (U := U) (A := A) (T := T) view
  constructor
  · rintro ⟨⟨s,r,t⟩,all,after⟩
    refine ⟨eq.mp ⟨C.rows.stage.diag,s⟩,r,(E.tower_iff ok).mp t,all,?_⟩
    intro e endpt
    have l := C.leg_code e
    rw [endpt] at l
    exact after _ _ l
  rintro ⟨s,r,t,all,after⟩
  refine ⟨⟨(eq.mpr s).2,r,(E.tower_iff ok).mpr t⟩,all,?_⟩
  intro i f m
  obtain ⟨x,rfl⟩ := E.points (H := E.extend B jt) ((jt _).mpr (.inl m.1))
  obtain ⟨z,ez⟩ := E.points (H := E.extend B jt) jt.predecessor_mem
  obtain ⟨e,ex,ey,rfl⟩ := C.decode_leg (j := z) (ez ▸ m)
  rw [← ex]
  exact after e (by rw [ey,ez])

theorem NativeOpenTower.free_front {w : M.Domain} (base : Base E.zf w κ)
    (p : E.NativeOpenTower κ D (E.val B) U (E.val I))
    (root : Rooted_d U (E.val I)) (moves : BottomMoves_d U (E.val I))
    (next : M.SuccessorOf G (E.val I)) :
    ∃ V R Q A, CommonPanels_d D (E.val B) U (E.val I) G V R Q A ∧
      ∀ F J (jt : M.SuccessorOf J (E.val B)) (P : E.Axis.{v})
        (C : Drawing E F (E.extend B jt) P), Copies_d (E.val B) D F → NarrowLevels_d F J κ →
        ∃ T, E.NativeFront I B jt next C κ D U T V A := by
  obtain ⟨V,R,Q,A,c,h⟩ := ((E.openTower_iff base.ord).mpr p).free_front base root moves next
  refine ⟨V,R,Q,A,c,?_⟩
  intro F J jt P C cp n
  obtain ⟨T,v⟩ := h _ _ ⟨jt,C.rows.stage.diag,cp,n⟩
  have view := ((projectionAt_iff E.zf).mp c.1).top.diag
  exact ⟨T,(E.front_iff I B jt next C base.ord view).mp v⟩

end Coordinates
end InfinitaryCombinatorics.Constructible
