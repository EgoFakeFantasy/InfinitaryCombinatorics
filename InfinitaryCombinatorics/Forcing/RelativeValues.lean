import InfinitaryCombinatorics.Forcing.RelativeBounding
import InfinitaryCombinatorics.Forcing.NameGT

/-! Transport the two bounds of each characteristic through intermediate
names. The actual reals of the intermediate model can be new over the
initial universe. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {A B : Type} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
  {e : CompleteLatticeHom A B} {κ : Cardinal}
  {X Y : Type} {D : X → Prop} {E : Y → Prop} {R : X → Y → A}

theorem BoundingValue.map (e : CompleteLatticeHom A B) (v : BoundingValue D E R κ) :
    BoundingValue D E (fun x y => e (R x y)) κ := by
  obtain ⟨⟨F,size,ok,unb⟩,small⟩ := v
  constructor
  · refine ⟨F,size,ok,fun y hy => ?_⟩
    simpa only [map_iInf,map_bot] using congrArg e (unb y hy)
  intro J lt f h
  obtain ⟨y,hy,test⟩ := small J lt f h
  exact ⟨y,hy,fun j => (congrArg e (test j)).trans (map_top _)⟩

theorem DominatingValue.map (e : CompleteLatticeHom A B) (v : DominatingValue D E R κ) :
    DominatingValue D E (fun x y => e (R x y)) κ := by
  obtain ⟨⟨F,size,ok,dom⟩,small⟩ := v
  constructor
  · refine ⟨F,size,ok,fun x hx => ?_⟩
    simpa only [map_iSup,map_top] using congrArg e (dom x hx)
  intro J lt f h
  obtain ⟨x,hx,test⟩ := small J lt f h
  exact ⟨x,hx,fun j => (congrArg e (test j)).trans (map_bot _)⟩

theorem RelativeBounding.connections (h : RelativeBounding e) (cc : ChainCondition ℵ₁ B) :
    NameGT PartitionName PartitionName (fun x y => e (leStar x y))
      PartitionName PartitionName (leStar (B := B)) ∧
    NameGT PartitionName PartitionName (leStar (B := B))
      PartitionName PartitionName (fun x y => e (leStar x y)) := by
  classical
  have ex (v : ℕ → ℕ → B) : ∃ w, PartitionName v →
      PartitionName w ∧ leStar v (liftName e w) = ⊤ := by
    by_cases hv : PartitionName v
    · obtain ⟨w,hw,u⟩ := h.global_bound cc hv
      exact ⟨w,fun _ => ⟨hw,u⟩⟩
    exact ⟨⊥,fun p => (hv p).elim⟩
  choose bound test using ex
  constructor
  · refine ⟨liftName e,bound,fun _ hx => hx.liftName _,fun _ hy => (test _ hy).1,
      fun x _ v hv => ?_⟩
    have m := leStar_comp (x := liftName e x) (z := liftName e (bound v)) hv
    rw [(test v hv).2,inf_top_eq,lift_leStar] at m
    exact m
  refine ⟨bound,liftName e,fun _ hx => (test _ hx).1,fun _ hy => hy.liftName _,
    fun v hv y _ => ?_⟩
  have m := leStar_comp (x := v) (z := liftName e y) ((test _ hv).1.liftName e)
  rw [(test v hv).2,top_inf_eq,lift_leStar] at m
  exact m

theorem RelativeBounding.bounding_value (h : RelativeBounding e) (cc : ChainCondition ℵ₁ B)
    (v : BoundingValue PartitionName PartitionName (leStar (B := A)) κ) :
    BoundingValue PartitionName PartitionName (leStar (B := B)) κ :=
  (h.connections cc).1.bounding (h.connections cc).2 (v.map e)

theorem RelativeBounding.dominating_value (h : RelativeBounding e) (cc : ChainCondition ℵ₁ B)
    (v : DominatingValue PartitionName PartitionName (leStar (B := A)) κ) :
    DominatingValue PartitionName PartitionName (leStar (B := B)) κ :=
  (h.connections cc).1.dominating (h.connections cc).2 (v.map e)


end InfinitaryCombinatorics.Forcing
