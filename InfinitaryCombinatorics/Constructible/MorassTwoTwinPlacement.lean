import InfinitaryCombinatorics.Constructible.MorassTwoTwinRead

/-! # Joint extension of two marked native orders

The target widths and target markings are produced by the construction.
Only the four input embeddings need codes in the model.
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

variable {f₀ : σ.ToType ↪o δ.ToType} {s₀ : σ.ToType ↪o β.ToType}
  {g₀ : β.ToType ↪o ν.ToType} {p₀ : τ.ToType ↪o ξ.ToType}
  {t₀ : τ.ToType ↪o γ.ToType} {q₀ : γ.ToType ↪o η.ToType}

theorem joint_extension {A C H N : M.Domain}
    (base : Base E.zf (E.val omega0) (E.val κ))
    (src : Tower_d (pairs E.zf) (E.val κ) D N U H i a) (root : Rooted_d U H)
    (xz : M.mem x z) (za : M.mem z a) (bk : β < κ) (gk : γ < κ)
    (cx : Cell_d D x (E.val δ) A) (cz : Cell_d D z (E.val ξ) C)
    (ff : E.Represents f f₀) (pp : E.Represents p p₀)
    (ss : E.Represents s s₀) (tt : E.Represents t t₀) :
    ∃ F W k y w g q,
      TwinBridge_d (pairs E.zf) (E.val κ) D U i a x z f p (E.val β) (E.val γ) s t F W k y w g q ∧
      ∃ ν < κ, ∃ η < κ, ∃ g₀ : β.ToType ↪o ν.ToType, ∃ q₀ : γ.ToType ↪o η.ToType,
        E.Represents g g₀ ∧ E.Represents q q₀ ∧
        E.JointComparison κ F W i k x y z w f₀ g₀ p₀ q₀ s₀ t₀ := by
  obtain ⟨F,W,k,y,w,g,q,b⟩ := src.twin base root xz za (E.ordinal σ) (E.ordinal τ)
    (E.into bk) (E.into gk) ⟨_,_,cx,ff.arrow⟩ ⟨_,_,cz,pp.arrow⟩ ss.arrow tt.arrow
  obtain ⟨_,ay,yw,top,keep,⟨_,_,ck,wr⟩,_,⟨_,_,cy,ag⟩,⟨_,_,cw,aq⟩,step⟩ := id b
  obtain ⟨_,_,dst,_⟩ := top.top ck
  have st := (dst.upper base.ord).low
  have wn := st.down dst.2.1.predecessor_mem wr
  have yn := st.down wn yw
  have zn := st.down (st.down yn ay) za
  have small := dst.2.2.2.1
  obtain ⟨ν,l,rfl⟩ := (E.members κ _).mp (small _ yn _ _ cy)
  obtain ⟨η,h,rfl⟩ := (E.members κ _).mp (small _ wn _ _ cw)
  obtain ⟨g₀,gg⟩ := represents_iff.mpr ag
  obtain ⟨q₀,qq⟩ := represents_iff.mpr aq
  have cp := (keep.copies src).1
  have old := (src.upper base.ord).low
  have z₀ := old.down src.2.1.predecessor_mem za
  exact ⟨F,W,k,y,w,g,q,b,ν,l,η,h,g₀,q₀,gg,qq,
    (jointComparison_iff st small zn wn ((cp _ (old.down z₀ xz) _ _).mpr cx) cy
      ((cp _ z₀ _ _).mpr cz) cw ff gg pp qq ss tt).mp step⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
