import InfinitaryCombinatorics.Constructible.MorassTwoClockCutRead

/-! # Both witnesses for every coded plan in L

Keep the tower fixed as the plan varies. The two witnesses use
one common native level sequence and the same physical rows.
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
variable {M : Structure.{v}} {E : Ordinals.{u,v} M} {κ θ γ : Ordinal.{u}}
variable {F V x g q d : M.Domain}

def PairedClocks (E : Ordinals.{u,v} M) (κ θ γ : Ordinal.{u}) (F V x g q d : M.Domain) : Prop :=
  ∃ ξ ν η : Ordinal.{u}, ∃ p₀ : γ.ToType ↪o ν.ToType, ∃ s₀ : γ.ToType ↪o η.ToType,
    ∃ d₀ : ν.ToType ↪o η.ToType, x = E.val ξ ∧ E.LateAnchor κ θ ξ F V g q d p₀ s₀ d₀ ∧
      ∀ Γ C, ∀ B : OrdinalDiagram κ κ, ∀ Q : OrdinalCone B γ, E.ReadsCone Γ C B Q →
        ∃ p t R S, ∃ P : κ.ToType ↪o ξ.ToType, ∃ T : γ.ToType ↪o η.ToType,
          ∃ W : κ.ToType → Ordinal.{u}, ∃ U₀ H₀ : ∀ i, (B.width i).ToType ↪o (W i).ToType,
            SlotClock_d C (E.val κ) F (E.val ξ) q p ∧ TimedMark_d C (E.val κ) F (E.val ξ) q p t ∧
            IsLevelSequence P ∧ (∀ i, W i < θ) ∧
            E.ReadsClock F p t R B P T W U₀ ∧ E.ClockFaces F d Q P T W U₀ ∧
            E.ReadsClock F p q S B P s₀ W H₀ ∧ E.EndpointFaces F d Q P s₀ W H₀ ∧
            E.ReflectedLimits F B P W H₀ ∧ ClockTraces_d C (E.val κ) F (E.val ξ) q p

theorem ClockTower.paired (h : E.ClockTower κ θ γ F V x g q d) (gt : γ < θ) :
    E.PairedClocks κ θ γ F V x g q d := by
  obtain ⟨ξ,_,_,_,_,_,rfl,anchor,_,plans⟩ := h
  refine ⟨ξ,_,_,_,_,_,rfl,anchor,?_⟩
  intro Γ C B Q cone
  obtain ⟨_,_,_,clock,timed,_,_,_,_,inc,height,read,faces⟩ := plans Γ C B Q cone
  have top := (late_anchor_iff (E := E) (κ := κ) (θ := θ) (γ := γ)).mpr
    ⟨ξ,_,_,_,_,_,rfl,anchor⟩
  have kt := anchor.1.1.2.1.trans anchor.1.1.2.2.1
  obtain ⟨traces,_,profile⟩ := top.refine_clock (E.ordinal _) (cone.plan kt gt) clock
  obtain ⟨_,other,comm,limits⟩ := (read.profiles_iff anchor cone gt clock).mp profile
  exact ⟨_,_,_,_,_,_,_,_,_,clock,timed,inc,height,read,faces,other,comm,limits,traces⟩

theorem PairedClocks.tower (h : E.PairedClocks κ θ γ F V x g q d) :
    E.ClockTower κ θ γ F V x g q d := by
  obtain ⟨ξ,_,_,_,_,_,rfl,anchor,plans⟩ := h
  have top := (late_anchor_iff (E := E) (κ := κ) (θ := θ) (γ := γ)).mpr
    ⟨ξ,_,_,_,_,_,rfl,anchor⟩
  obtain ⟨⟨_,ctx⟩,_⟩ := top.timing (E.ordinal _)
  refine ⟨ξ,_,_,_,_,_,rfl,anchor,stem_family ctx.st ctx.ξn top.1.2.1,?_⟩
  intro Γ C B Q cone
  obtain ⟨_,_,_,_,_,_,_,_,_,clock,timed,inc,height,read,faces,_⟩ := plans Γ C B Q cone
  exact ⟨_,_,_,clock,timed,_,_,_,_,inc,height,read,faces⟩

theorem paired_spectrum (base : Base E.zf (E.val omega0) (E.val κ))
    (ht : M.IsHartogsNumber (pairs E.zf) (E.val θ) (E.val κ)) :
    γ < θ ↔ ∃ F V x g q d, E.PairedClocks κ θ γ F V x g q d := by
  constructor
  · intro gt
    obtain ⟨_,_,_,_,_,_,h⟩ := (clock_spectrum base ht).mp gt
    exact ⟨_,_,_,_,_,_,h.paired gt⟩
  rintro ⟨_,_,_,_,_,_,h⟩
  exact (clock_spectrum base ht).mpr ⟨_,_,_,_,_,_,h.tower⟩

end Ordinals

namespace Universe

variable {κ θ γ : Ordinal.{u}}

theorem paired_clocks_in_L_iff (base : RegularInL κ) (ht : SuccessorInL κ θ) :
    γ < θ ↔ ∃ F V x g q d, inner.PairedClocks κ θ γ F V x g q d :=
  Ordinals.paired_spectrum base.base ((successor_iff _ _).mpr ht)

end Universe
end InfinitaryCombinatorics.Constructible
