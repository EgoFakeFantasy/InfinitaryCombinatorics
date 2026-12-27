import InfinitaryCombinatorics.Constructible.MorassTwoClockHeadFaces

/-! # Reading the reflected endpoints in both directions

For every coded table S compare the native equations on the
two original end maps with the internal profiles. The reverse
direction obtains S itself from the native squares.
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
variable {S A : M.Domain} {H₀ : ∀ i, (B.width i).ToType ↪o (W i).ToType}
  {p₀ : γ.ToType ↪o ν.ToType} {s₀ : γ.ToType ↪o η.ToType} {d₀ : ν.ToType ↪o η.ToType}

def ReflectedLimits (E : Ordinals.{u,v} M) (F : M.Domain) (B : OrdinalDiagram κ κ)
    (P : κ.ToType ↪o ξ.ToType) (W : κ.ToType → Ordinal.{u})
    (H₀ : ∀ i, (B.width i).ToType ↪o (W i).ToType) : Prop :=
  ∀ j, (∃ i, i < j) → (¬ ∃ k, LastBefore k j) →
    E.Skipped F (typein (α := ξ.ToType) (· < ·) (P j)) (H₀ j) ∧
    (typein (α := ξ.ToType) (· < ·) (P j)).cof =
      (typein (α := κ.ToType) (· < ·) j).cof ∧
    ∀ x, (typein (α := (W j).ToType) (· < ·) (H₀ j x)).cof =
      (typein (α := κ.ToType) (· < ·) j).cof

theorem ReadsClock.reflected (read : E.ReadsClock F p q S B P s₀ W H₀)
    (h : E.LateAnchor κ θ ξ F V g q d p₀ s₀ d₀)
    (profile : EndpointProfiles_d (pairs E.zf) C (E.val κ) F (E.val ξ) d q p S) :
    E.ReflectedLimits F B P W H₀ := by
  obtain ⟨mark,_,_,_,⟨_,_,ck,xa⟩,_⟩ := h.1.1
  obtain ⟨_,_,tower,_⟩ := mark.2.1.top ck
  have st := (tower.upper (E.ordinal θ)).low
  have xn := st.down tower.2.1.predecessor_mem xa
  rintro j ⟨i,ij⟩ no
  obtain ⟨_,_,js,cj,ss⟩ := read.rows j
  exact ss.limit_marks st tower.2.2.2.1 (st.down xn (E.point_mem (P j))) cj (E.point_limit ij no)
    (fun _ => profile.2.2.2 _ _ _ _ (read.levels.2 j) js (E.point_limit ij no))

theorem ReadsClock.profiles_iff (read : E.ReadsClock F p t R B P T W U₀)
    (h : E.LateAnchor κ θ ξ F V g q d p₀ s₀ d₀)
    (cone : E.ReadsCone Γ C B Q) (gt : γ < θ)
    (clock : SlotClock_d C (E.val κ) F (E.val ξ) q p) :
    EndpointProfiles_d (pairs E.zf) C (E.val κ) F (E.val ξ) d q p S ↔
      ∃ H₀ : ∀ i, (B.width i).ToType ↪o (W i).ToType,
        E.ReadsClock F p q S B P s₀ W H₀ ∧ E.EndpointFaces F d Q P s₀ W H₀ ∧
        E.ReflectedLimits F B P W H₀ := by
  have top := (late_anchor_iff (E := E) (κ := κ) (θ := θ) (γ := γ)).mpr
    ⟨ξ,_,_,_,_,_,rfl,h⟩
  obtain ⟨⟨_,ctx⟩,hits⟩ := top.timing (E.ordinal _)
  have kt := h.1.1.2.1.trans h.1.1.2.2.1
  have w₀ : ClockEndpoints E.zf (E.val κ) (E.val θ) (E.val γ) Γ C F _ (E.val ξ) d g q p :=
    ⟨ctx,cone.plan kt gt,top.1.2.1,top.1.1.1.2.2,top.1.2.2.1,clock⟩
  constructor
  · intro profile
    obtain ⟨_,r⟩ := read.endpoints cone ctx.st ctx.ξn h.1.1.2.2.2.2.2.2 profile.1
    exact ⟨_,r,r.endpoint_faces cone w₀ hits profile,r.reflected h profile⟩
  rintro ⟨_,r,faces,_⟩
  exact w₀.profiles (r.endpoint_table cone w₀ faces) hits

end Ordinals
end InfinitaryCombinatorics.Constructible
