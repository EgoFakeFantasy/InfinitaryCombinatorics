import InfinitaryCombinatorics.Constructible.MorassTwoClockRead

/-! # Reading every lifted row of a scheduled plan

The intermediate widths are obtained from the cells of the same
tower. No new diagram is chosen when passing to native ordinals.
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

theorem LateAnchor.read_clock (h : E.LateAnchor κ θ ξ F V g q d p₀ s₀ d₀)
    (cone : E.ReadsCone Γ C B Q)
    (tm : TimedPlan_d C (E.val κ) (E.val γ) F (E.val ξ) d q p t R) :
    ∃ P : κ.ToType ↪o ξ.ToType, ∃ T : γ.ToType ↪o η.ToType,
      ∃ W : κ.ToType → Ordinal.{u}, ∃ U₀ : ∀ i, (B.width i).ToType ↪o (W i).ToType,
        IsLevelSequence P ∧ (∀ i, W i < θ) ∧ E.ReadsClock F p t R B P T W U₀ := by
  obtain ⟨mark,_,_,_,⟨_,_,ck,xa⟩,⟨_,cx⟩,_⟩ := h.1.1
  obtain ⟨_,_,tower,_⟩ := mark.2.1.top ck
  have st := (tower.upper (E.ordinal θ)).low
  have xn := st.down tower.2.1.predecessor_mem xa
  obtain ⟨clock,⟨_,_,ct,at₀⟩,_,book,_⟩ := tm
  obtain ⟨rfl,_⟩ := st.diag.1.eq xn ct cx
  obtain ⟨P,pp⟩ := represents_iff.mpr clock.1
  obtain ⟨T,tt⟩ := represents_iff.mpr at₀
  obtain ⟨_,fn⟩ := book.1
  have row (i : κ.ToType) : ∃ w : Ordinal.{u}, ∃ u : (B.width i).ToType ↪o w.ToType,
      w < θ ∧ ∃ r A, Rd_entry_d (E.point i) r R ∧
        Cell_d F (E.point (P i)) (E.val w) A ∧ E.Represents r u := by
    obtain ⟨_,_,ir⟩ := fn.2.1 _ (E.point_mem i)
    obtain ⟨_,_,_,_,_,e,c,_,_,⟨_,_,ca,ar⟩,_⟩ := (book.2 _ _).mp ir
    obtain rfl := clock.1.eq e (pp.2 i)
    obtain ⟨_,ci⟩ := cone.chain.width i
    obtain ⟨rfl,_⟩ := cone.chain.rows.eq (E.point_mem i) c ci
    have an' := st.down xn (E.point_mem (P i))
    obtain ⟨w,wt,rfl⟩ := (E.members _ _).mp (tower.2.2.2.1 _ an' _ _ ca)
    obtain ⟨_,u⟩ := represents_iff.mpr ar
    exact ⟨_,_,wt,_,_,ir,ca,u⟩
  choose W U₀ lt rows using row
  exact ⟨P,T,W,U₀,pp.level_sequence clock,lt,pp,tt,⟨_,cx⟩,⟨_,fn⟩,rows⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
