import InfinitaryCombinatorics.Constructible.MorassTwoClockFaces

/-! # Recovering the schedule and all its original graphs

A single choice of native row embeddings suffices. In the reverse
direction the square equations recover the internal table by
uniqueness of the lifts, including at limit rows.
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
open InfinitaryCombinatorics.Jensen.Thinning

namespace Ordinals

variable {M : Structure.{v}} {E : Ordinals.{u,v} M} {σ τ δ β ν α κ θ γ ξ η μ : Ordinal.{u}}
variable {D U i j k x y z w f g p q t s m n e d a b r u' v' l : M.Domain}

variable {Γ C F V N R : M.Domain} {B : OrdinalDiagram κ κ} {Q : OrdinalCone B γ}
  {P : κ.ToType ↪o ξ.ToType} {T : γ.ToType ↪o η.ToType}
  {W : κ.ToType → Ordinal.{u}} {U₀ : ∀ i, (B.width i).ToType ↪o (W i).ToType}
variable {p₀ : γ.ToType ↪o ν.ToType} {s₀ : γ.ToType ↪o η.ToType} {d₀ : ν.ToType ↪o η.ToType}

theorem ReadsClock.book (read : E.ReadsClock F p t R B P T W U₀)
    (cone : E.ReadsCone Γ C B Q)
    (w₀ : ClockDiagram E.zf (E.val κ) (E.val θ) (E.val γ) Γ C F N (E.val ξ) d q p t)
    (sq : ClockSquares_d C (E.val κ) F (E.val ξ) d p t R) :
    ClockBook_d C (E.val κ) F (E.val ξ) d p t R := by
  obtain ⟨X,fn⟩ := read.table
  have row i r (e : Rd_entry_d i r R) :
      ClockRow_d C (E.val κ) F (E.val ξ) d p t i r := by
    obtain ⟨j,rfl⟩ := E.points (fn.bound_l e).1
    obtain ⟨_,c⟩ := cone.chain.width j
    obtain ⟨_,m,_⟩ := cone.leg j
    obtain ⟨_,_,_,ca,_⟩ := read.rows j
    have v := read.levels.2 j
    obtain ⟨_,_,_,n,_⟩ := (Stem_d.last w₀.leg).factor w₀.ctx.st w₀.ctx.ξn
      (w₀.clock.2.1 _ _ v) (E.point_mem (P j))
    exact ⟨_,_,_,_,_,v,c,m,n,⟨_,_,ca,(read.row e).arrow⟩,sq.1 _ _ _ _ _ v e m n⟩
  refine ⟨⟨X,fn⟩,fun i r => ⟨row i r,?_⟩⟩
  intro b
  obtain ⟨_,_,_,_,_,_,_,m,_⟩ := id b
  obtain ⟨_,_,e⟩ := fn.2.1 i m.1
  exact w₀.unique (row _ _ e) b ▸ e

def ClockPlan (E : Ordinals.{u,v} M) (C F d q p t R : M.Domain)
    (θ ξ η : Ordinal.{u}) {B : OrdinalDiagram κ κ} (Q : OrdinalCone B γ) : Prop :=
  SlotClock_d C (E.val κ) F (E.val ξ) q p ∧
    TimedMark_d C (E.val κ) F (E.val ξ) q p t ∧
    ∃ P : κ.ToType ↪o ξ.ToType, ∃ T : γ.ToType ↪o η.ToType,
      ∃ W : κ.ToType → Ordinal.{u}, ∃ U₀ : ∀ i, (B.width i).ToType ↪o (W i).ToType,
        IsLevelSequence P ∧ (∀ i, W i < θ) ∧ E.ReadsClock F p t R B P T W U₀ ∧
          E.ClockFaces F d Q P T W U₀

theorem LateAnchor.plan_iff (h : E.LateAnchor κ θ ξ F V g q d p₀ s₀ d₀)
    (cone : E.ReadsCone Γ C B Q) (gt : γ < θ) :
    TimedPlan_d C (E.val κ) (E.val γ) F (E.val ξ) d q p t R ↔
      E.ClockPlan C F d q p t R θ ξ η Q := by
  have top := (late_anchor_iff (E := E) (κ := κ) (θ := θ) (γ := γ)).mpr
    ⟨ξ,_,_,_,_,_,rfl,h⟩
  obtain ⟨⟨_,ctx⟩,hits⟩ := top.timing (E.ordinal _)
  constructor
  · intro a
    obtain ⟨_,_,_,_,l,b,read⟩ := h.read_clock cone a
    exact ⟨a.1,a.2.2.1,_,_,_,_,l,b,read,(read.faces_iff cone ctx.st ctx.ξn).mp a.2.2.2.2.1⟩
  rintro ⟨clock,timed,_,_,_,_,_,_,read,faces⟩
  have squares := (read.faces_iff cone ctx.st ctx.ξn).mpr faces
  obtain ⟨_,c⟩ := read.target
  have last : RowMark_d F (E.val ξ) (E.val γ) t := ⟨_,_,c,read.last.arrow⟩
  have kθ := h.1.1.2.1.trans h.1.1.2.2.1
  have w₀ : ClockDiagram E.zf (E.val κ) (E.val θ) (E.val γ) Γ C F _ (E.val ξ) d q p t :=
    ⟨ctx,E.ordinal _,cone.plan kθ gt,h.1.2.1,hits,clock,last,timed⟩
  exact ⟨clock,last,timed,read.book cone w₀ squares,squares,
    clock.coverage (E.ordinal _) h.1.2.1 (stem_family ctx.st ctx.ξn h.1.2.1)⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
