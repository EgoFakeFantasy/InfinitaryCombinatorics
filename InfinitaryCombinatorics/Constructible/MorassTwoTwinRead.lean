import InfinitaryCombinatorics.Constructible.MorassTwoTwinNative

/-! # Reading both marked comparisons in native coordinates

Every component refers to the same internal witnesses, including the first
transport at the second coordinate and the composite upper embedding.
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

def JointComparison (E : Ordinals.{u,v} M) (κ : Ordinal.{u}) (D U i k x y z w : M.Domain)
    (f₀ : σ.ToType ↪o δ.ToType) (g₀ : β.ToType ↪o ν.ToType)
    (p₀ : τ.ToType ↪o ξ.ToType) (q₀ : γ.ToType ↪o η.ToType)
    (s₀ : σ.ToType ↪o β.ToType) (t₀ : τ.ToType ↪o γ.ToType) : Prop :=
  ∃ j r m n e d u' v' l, M.mem y r ∧ SingleWitness_d D U i j x y m d ∧
    PointGraph_d D z r m u' ∧ SingleWitness_d D U j k r w n l ∧
    TwinLeg_d D U i k x y z w m n e d ∧ PointGraph_d D z w e v' ∧ Product_d u' l v' ∧
    RangeBound_d D y d ∧ RangeBound_d D w v' ∧
    ∃ μ < κ, ∃ h : δ.ToType ↪o ν.ToType, ∃ r₀ : ξ.ToType ↪o μ.ToType,
    ∃ v₀ : ξ.ToType ↪o η.ToType, E.Represents d h ∧ E.Represents u' r₀ ∧ E.Represents v' v₀ ∧
      ExactComparison f₀ s₀ h g₀ ∧ TransportedComparison p₀ t₀ v₀ q₀ r₀

variable {f₀ : σ.ToType ↪o δ.ToType} {s₀ : σ.ToType ↪o β.ToType}
  {g₀ : β.ToType ↪o ν.ToType} {p₀ : τ.ToType ↪o ξ.ToType}
  {t₀ : τ.ToType ↪o γ.ToType} {q₀ : γ.ToType ↪o η.ToType}

theorem jointComparison_iff {N A B C G : M.Domain} (st : Stage E.zf D N)
    (small : NarrowLevels_d D N (E.val κ)) (zn : M.mem z N) (wn : M.mem w N)
    (cx : Cell_d D x (E.val δ) A) (cy : Cell_d D y (E.val ν) B)
    (cz : Cell_d D z (E.val ξ) C) (cw : Cell_d D w (E.val η) G)
    (ff : E.Represents f f₀) (gg : E.Represents g g₀)
    (pp : E.Represents p p₀) (qq : E.Represents q q₀)
    (ss : E.Represents s s₀) (tt : E.Represents t t₀) :
    TwinChange_d D U i k x y z w f g p q s t ↔
      E.JointComparison κ D U i k x y z w f₀ g₀ p₀ q₀ s₀ t₀ := by
  constructor
  · rintro ⟨j,r,m,n,e,d,u',v',l,yr,a,b,c,h,o,mul,bd,bv,first,last⟩
    have rn := st.down wn c.2.1.1
    obtain ⟨_,_,cr⟩ := st.cell rn
    obtain ⟨μ,mk,rfl⟩ := (E.members κ _).mp (small _ rn _ _ cr)
    obtain ⟨_,dd⟩ := represents_iff.mpr (st.arrow (st.down rn yr) cx cy a.2.1)
    obtain ⟨_,uu⟩ := represents_iff.mpr (b.arrow st zn rn cz cr)
    obtain ⟨_,vv⟩ := represents_iff.mpr (o.arrow st zn wn cz cw)
    exact ⟨j,r,m,n,e,d,u',v',l,yr,a,b,c,h,o,mul,bd,bv,μ,mk,_,_,_,dd,uu,vv,
      (ff.mark_change ss dd gg).mp first,(pp.transported_change tt vv qq uu).mp last⟩
  rintro ⟨j,r,m,n,e,d,u',v',l,yr,a,b,c,h,o,mul,bd,bv,_,_,_,_,_,dd,uu,vv,first,last⟩
  exact ⟨j,r,m,n,e,d,u',v',l,yr,a,b,c,h,o,mul,bd,bv,
    (ff.mark_change ss dd gg).mpr first,(pp.transported_change tt vv qq uu).mpr last⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
