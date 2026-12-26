import InfinitaryCombinatorics.Constructible.MorassTwoCoordinates

/-! # Internal ordinal segments and the final endpoint

A model ordinal gives a small linear order even when the model's
membership relation is externally ill-founded. Adjoining one endpoint
then agrees literally with the model's successor operation.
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
variable (E : Coordinates M)

theorem axis_of_ordinal {a : M.Domain} (o : M.IsOrdinal a) :
    ∃ A : E.Axis.{v}, E.val A = a := by
  classical
  let X := {x // M.mem x a}
  let r : X → X → Prop := fun x y => M.mem x.val y.val
  let _ : IsStrictTotalOrder X r := {
    toTrichotomous := Std.trichotomous_of_rel_or_eq_or_rel_swap fun {x y} => by
      rcases o.compare_eq_l E.zf.1 x.property y.property with e|e|e
      · exact .inr (.inl (Subtype.ext e))
      · exact .inl e
      exact .inr (.inr e)
    irrefl := fun _ => KP.mem_irrefl_d (ZF.modelsKP E.zf) _
    trans := fun x y z m n => (o.mem z.property).transitive _ n _ m }
  exact ⟨⟨X,linearOrderOfSTO r,a,o,Subtype.val,fun x => x.property,
    fun x hx => ⟨⟨x,hx⟩,rfl⟩,fun _ _ => Iff.rfl⟩,rfl⟩

def endpoint (H : E.Axis.{u}) : WithTop H.ToType → M.Domain :=
  WithTop.recTopCoe (E.val H) E.point

theorem endpoint_lt (H : E.Axis.{u}) (x y : WithTop H.ToType) :
    M.mem (E.endpoint H x) (E.endpoint H y) ↔ x < y := by
  cases x using WithTop.recTopCoe with
  | top =>
    cases y using WithTop.recTopCoe with
    | top => exact iff_of_false (KP.mem_irrefl_d (ZF.modelsKP E.zf) _) (lt_irrefl _)
    | coe y =>
      refine iff_of_false (fun m => ?_) (not_lt_of_ge le_top)
      exact KP.mem_irrefl_d (ZF.modelsKP E.zf) _ ((E.ordinal H).transitive _ (E.point_mem y) _ m)
  | coe x =>
    cases y using WithTop.recTopCoe with
    | top => exact iff_of_true (E.point_mem x) (WithTop.coe_lt_top _)
    | coe y => exact E.point_lt.trans WithTop.coe_lt_coe.symm

def extend (H : E.Axis.{u}) {w : M.Domain} (s : M.SuccessorOf w (E.val H)) : E.Axis.{u} where
  ToType := WithTop H.ToType
  order := inferInstance
  set := w
  ord := KP.successor_isOrdinal (ZF.modelsKP E.zf) (E.ordinal H) s
  entry := E.endpoint H
  inside := by
    intro x
    cases x using WithTop.recTopCoe with
    | top => exact s.predecessor_mem
    | coe x => exact (s _).mpr (.inl (E.point_mem x))
  exact := by
    intro z zw
    rcases pred_cases E.zf s zw with eq|h
    · exact ⟨⊤,eq⟩
    obtain ⟨x,rfl⟩ := E.points h
    exact ⟨↑x,rfl⟩
  lt := E.endpoint_lt H

@[instance_reducible] def addTop (H : E.Axis.{u}) {w : M.Domain} (s : M.SuccessorOf w (E.val H)) :
    OrderTop (E.extend H s).ToType :=
  inferInstanceAs (OrderTop (WithTop H.ToType))

theorem unbounded {H : E.Axis.{u}} (lim : M.IsLimitOrdinal (E.val H)) :
    NoMaxOrder H.ToType := by
  constructor
  intro i
  obtain ⟨_,m,n⟩ := lim.2.2 _ (E.point_mem i)
  obtain ⟨j,rfl⟩ := E.points m
  exact ⟨j,E.point_lt.mp n⟩

end Coordinates
end InfinitaryCombinatorics.Constructible
