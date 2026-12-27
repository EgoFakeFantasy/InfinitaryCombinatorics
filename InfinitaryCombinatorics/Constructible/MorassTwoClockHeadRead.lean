import InfinitaryCombinatorics.Constructible.MorassTwoClockLimitMark

/-! # Two lists over the same physical rows

Fix the native reading of the first table. The endpoint lists
use exactly those physical levels and exactly the same row widths.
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

theorem ReadsClock.endpoints (read : E.ReadsClock F p t R B P T W U₀)
    (cone : E.ReadsCone Γ C B Q)
    (st : Stage E.zf F N) (xn : M.mem (E.val ξ) N) (qq : E.Represents q s₀)
    (tab : EndpointTable_d C (E.val κ) F (E.val ξ) q p S) :
    ∃ H₀ : ∀ i, (B.width i).ToType ↪o (W i).ToType,
      E.ReadsClock F p q S B P s₀ W H₀ := by
  obtain ⟨_,fn⟩ := tab.1
  have row (i : κ.ToType) : ∃ u : (B.width i).ToType ↪o (W i).ToType,
      ∃ s A, Rd_entry_d (E.point i) s S ∧
        Cell_d F (E.point (P i)) (E.val (W i)) A ∧ E.Represents s u := by
    obtain ⟨_,_,is'⟩ := fn.2.1 _ (E.point_mem i)
    obtain ⟨_,_,_,_,e,c,_,⟨_,_,ca,ar⟩,_⟩ := (tab.2 _ _).mp is'
    obtain rfl := Transitions.value_unique read.levels.1 e (read.levels.2 i)
    obtain ⟨_,ci⟩ := cone.chain.width i
    obtain ⟨rfl,_⟩ := cone.chain.rows.eq (E.point_mem i) c ci
    obtain ⟨_,_,_,cw,_⟩ := read.rows i
    obtain ⟨rfl,_⟩ := st.diag.1.eq (st.down xn (E.point_mem (P i))) ca cw
    obtain ⟨_,u⟩ := represents_iff.mpr ar
    exact ⟨_,_,_,is',cw,u⟩
  choose H₀ rows using row
  exact ⟨H₀,read.levels,qq,read.target,tab.1,rows⟩

def EndpointFaces (E : Ordinals.{u,v} M) (F d : M.Domain) {B : OrdinalDiagram κ κ}
    (Q : OrdinalCone B γ) (P : κ.ToType ↪o ξ.ToType) (s₀ : γ.ToType ↪o η.ToType)
    (W : κ.ToType → Ordinal.{u}) (H₀ : ∀ i, (B.width i).ToType ↪o (W i).ToType) : Prop :=
  (∀ i n, StemLeg_d F (E.val κ) (E.val ξ) d (E.point (P i)) (E.val ξ) n →
    ∃ v : (W i).ToType ↪o η.ToType, E.Represents n v ∧
      ∀ x, v (H₀ i x) = s₀ (Q.leg i x)) ∧
  ∀ i j (ij : i < j) n, StemLeg_d F (E.val κ) (E.val ξ) d (E.point (P i)) (E.point (P j)) n →
    ∃ v : (W i).ToType ↪o (W j).ToType, E.Represents n v ∧
      ∀ x, v (H₀ i x) = H₀ j (B.leg i j ij x)

end Ordinals
end InfinitaryCombinatorics.Constructible
