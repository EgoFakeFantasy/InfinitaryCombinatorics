import InfinitaryCombinatorics.Constructible.MorassTwoUniversalLaw
import InfinitaryCombinatorics.Constructible.MorassTwoNativeAnchor

/-! # Reading a displayed suborder in either direction

All data refer to the same ordinal presentation. The intersection
test recovers the graph of the input embedding, including the negative
information at every index outside the range.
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

variable {h : M.Domain}
variable {m₀ : δ.ToType ↪o γ.ToType} {g₀ : γ.ToType ↪o ν.ToType}
  {q₀ h₀ t₀ : γ.ToType ↪o η.ToType} {d₀ : ν.ToType ↪o η.ToType}
  {p₀ : δ.ToType ↪o ν.ToType}

def Switched (m₀ : δ.ToType ↪o γ.ToType) (q₀ h₀ t₀ : γ.ToType ↪o η.ToType) : Prop :=
  ∀ j, (j ∈ Set.range m₀ → t₀ j = q₀ j) ∧ (j ∉ Set.range m₀ → t₀ j = h₀ j)

theorem Represents.switched (mm : E.Represents m m₀) (qq : E.Represents q q₀)
    (hh : E.Represents h h₀) (tt : E.Represents t t₀) :
    SwitchMark_d m q h t ↔ Switched m₀ q₀ h₀ t₀ := by
  constructor
  · intro sw j
    constructor
    · intro r
      have e := (sw _ _).mpr (.inl ⟨(mm.range_iff j).mp r,qq.2 j⟩)
      exact E.point_inj (tt.arrow.eq (tt.2 j) e)
    intro r
    have e := (sw _ _).mpr (.inr ⟨mt (mm.range_iff j).mpr r,hh.2 j⟩)
    exact E.point_inj (tt.arrow.eq (tt.2 j) e)
  intro sw i y
  constructor
  · intro e
    obtain ⟨j,rfl,rfl⟩ := tt.pair e
    by_cases r : j ∈ Set.range m₀
    · rw [(sw j).1 r]
      exact .inl ⟨(mm.range_iff _).mp r,qq.2 _⟩
    rw [(sw j).2 r]
    exact .inr ⟨mt (mm.range_iff _).mpr r,hh.2 _⟩
  rintro (⟨r,e⟩|⟨r,e⟩)
  · obtain ⟨j,rfl,rfl⟩ := qq.pair e
    rw [← (sw j).1 ((mm.range_iff j).mpr r)]
    exact tt.2 _
  obtain ⟨j,rfl,rfl⟩ := hh.pair e
  rw [← (sw j).2 (mt (mm.range_iff j).mp r)]
  exact tt.2 _

def Displays (m₀ : δ.ToType ↪o γ.ToType) (g₀ : γ.ToType ↪o ν.ToType)
    (q₀ : γ.ToType ↪o η.ToType) (d₀ : ν.ToType ↪o η.ToType)
    (h₀ : γ.ToType ↪o η.ToType) (p₀ : δ.ToType ↪o ν.ToType)
    (t₀ : γ.ToType ↪o η.ToType) : Prop :=
  (∀ i, g₀ (m₀ i) = p₀ i) ∧ Switched m₀ q₀ h₀ t₀ ∧
    ∀ x j, d₀ x = t₀ j ↔ ∃ i, p₀ i = x ∧ m₀ i = j

theorem Represents.display_iff (mm : E.Represents m m₀) (gg : E.Represents g g₀)
    (qq : E.Represents q q₀) (dd : E.Represents d d₀) (hh : E.Represents h h₀)
    (pp : E.Represents p p₀) (tt : E.Represents t t₀) :
    Display_d (E.val δ) (E.val γ) (E.val ν) (E.val η) m g q d h p t ↔
      Displays m₀ g₀ q₀ d₀ h₀ p₀ t₀ := by
  constructor
  · rintro ⟨_,c,_,sw,pb⟩
    exact ⟨(mm.product_iff gg pp).mp c,(mm.switched qq hh tt).mp sw,
      (pp.mark_pullback mm dd tt).mp pb⟩
  rintro ⟨c,sw,pb⟩
  exact ⟨pp.arrow,(mm.product_iff gg pp).mpr c,tt.arrow,
    (mm.switched qq hh tt).mpr sw,(pp.mark_pullback mm dd tt).mpr pb⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
