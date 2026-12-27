import InfinitaryCombinatorics.Constructible.MorassTwoNativeAnchor
import InfinitaryCombinatorics.Constructible.MorassTwoLateLaw

/-! # A gap at every preimage of the final mark

Quantify over the increasing maps represented by actual incoming
arrows to the indicated level. The representation uses the complete
function graph and its actual source width.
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

variable {F V N A : M.Domain} {s₀ : γ.ToType ↪o η.ToType}

def Skipped (E : Ordinals.{u,v} M) (F : M.Domain) (ξ : Ordinal.{u})
    (s₀ : γ.ToType ↪o η.ToType) : Prop :=
  ∀ α δ : Ordinal.{u}, ∀ m, (∃ B, Cell_d F (E.val α) (E.val δ) B) →
    Leg_d F (E.val α) (E.val ξ) m → ∀ a : δ.ToType ↪o η.ToType,
    E.Represents m a → ∀ x, a x ∈ Set.range s₀ → x ∈ orderGaps a

theorem Represents.skipped_iff (ss : E.Represents q s₀)
    (st : Stage E.zf F N) (bound : NarrowLevels_d F N (E.val θ))
    (xn : M.mem (E.val ξ) N) (cx : Cell_d F (E.val ξ) (E.val η) A) :
    PermanentMarks_d F (E.val ξ) q ↔ E.Skipped F ξ s₀ := by
  constructor
  · rintro all α δ m _ leg a aa x ⟨i,e⟩
    apply (aa.order_gaps x).mp
    apply all _ _ (ss.2 i) _ _ _ leg
    exact e.symm ▸ aa.2 x
  intro skipped i y iy j m u leg uy
  obtain ⟨v,rfl,rfl⟩ := ss.pair iy
  obtain ⟨α,_,rfl⟩ := (E.members _ _).mp leg.1
  have jn := st.down xn leg.1
  obtain ⟨_,_,c⟩ := st.cell jn
  obtain ⟨δ,_,rfl⟩ := (E.members _ _).mp (bound _ jn _ _ c)
  obtain ⟨a,aa⟩ := represents_iff.mpr (st.arrow xn c cx leg)
  obtain ⟨x,rfl,eq⟩ := aa.pair uy
  exact (aa.order_gaps x).mpr (skipped α δ m ⟨_,c⟩ leg a aa x ⟨v,E.point_inj eq⟩)

theorem Anchor.skipped_iff {p₀ : γ.ToType ↪o ν.ToType} {d₀ : ν.ToType ↪o η.ToType}
    (h : E.Anchor κ θ ξ F V g q d p₀ s₀ d₀) :
    PermanentMarks_d F (E.val ξ) q ↔ E.Skipped F ξ s₀ := by
  obtain ⟨mark,_,_,_,⟨_,_,ck,xa⟩,⟨_,cx⟩,ss⟩ := h.1
  obtain ⟨_,_,tower,_⟩ := mark.2.1.top ck
  have low := (tower.upper (E.ordinal θ)).low
  exact ss.skipped_iff low tower.2.2.2.1 (low.down tower.2.1.predecessor_mem xa) cx

end Ordinals
end InfinitaryCombinatorics.Constructible
