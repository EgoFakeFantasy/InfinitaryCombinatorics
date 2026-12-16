import InfinitaryCombinatorics.Filters.Basic
import InfinitaryCombinatorics.PCF.StationaryIdeal

/-! Completeness, normality and products. The public entry keeps the
stationary ideal API available. Use Filters.Basic for duality alone. -/
namespace InfinitaryCombinatorics
open Set Cardinal
universe u

namespace SetIdeal
variable {X Y : Type u} (J : SetIdeal X)

/-- Closure under unions indexed by fewer than κ many sets, including κ singular. -/
def CompleteBelow (κ : Cardinal.{u}) : Prop :=
  ∀ ⦃ι : Type u⦄, #ι < κ → ∀ f : ι → Set X, (∀ i, J.Small (· ∈ f i)) → J.Small (· ∈ ⋃ i, f i)

theorem complete_dual_iff (κ : Cardinal.{u}) : CompleteBelow J κ ↔
    ∀ ⦃ι : Type u⦄, #ι < κ → ∀ f : ι → Set X, (∀ i, f i ∈ dual J) → (⋂ i, f i) ∈ dual J := by
  constructor
  · intro h ι hi f hf
    rw [mem_dual, compl_iInter]
    exact h hi (fun i => (f i)ᶜ) hf
  · intro h ι hi f hf
    have ht := h hi (fun i => (f i)ᶜ) (fun i => by simpa using hf i)
    simpa only [mem_dual, compl_iInter, compl_compl] using ht

theorem positive_fiber {κ : Cardinal.{u}} (h : CompleteBelow J κ)
    {s : Set X} (hs : Positive J s) (c : X → Y) (hc : #Y < κ) :
    ∃ y, Positive J {x | x ∈ s ∧ c x = y} := by
  by_contra hn
  apply hs
  have hf (y : Y) : J.Small (fun x => x ∈ s ∧ c x = y) :=
    Classical.byContradiction (fun he => hn ⟨y, he⟩)
  exact J.subset_small (h hc (fun y => {x | x ∈ s ∧ c x = y}) hf) (fun x hx => mem_iUnion.mpr ⟨c x, hx, rfl⟩)

/-- A diagonal union of small sets is small. -/
def Normal [LinearOrder X] : Prop :=
  ∀ f : X → Set X, (∀ i, J.Small (· ∈ f i)) → J.Small (fun x => ∃ i < x, x ∈ f i)

theorem pressing_down [LinearOrder X] (hn : Normal J)
    {s : Set X} (hs : Positive J s) {f : X → X} (hf : ∀ x ∈ s, f x < x) :
    ∃ i, Positive J {x | x ∈ s ∧ f x = i} := by
  by_contra he
  have h (i : X) : J.Small (fun x => x ∈ s ∧ f x = i) :=
    Classical.byContradiction (fun h' => he ⟨i, h'⟩)
  exact hs (J.subset_small (hn (fun i => {x | x ∈ s ∧ f x = i}) h) (fun x hx => ⟨f x, hf x hx, hx, rfl⟩))

/-- Fubini product on actual ordered pairs. -/
def product (K : SetIdeal Y) : SetIdeal (X × Y) :=
  J.fubini (fun x => K.pushforward (Prod.mk x))

theorem product_small (K : SetIdeal Y) (s : Set (X × Y)) :
    (product J K).Small (· ∈ s) ↔ J.Small (fun x => Positive K {y | (x,y) ∈ s}) := Iff.rfl

theorem product_proper {K : SetIdeal Y} (hj : J.IsProper) (hk : K.IsProper) :
    (product J K).IsProper := by
  intro h
  exact hj (J.subset_small (show J.Small (fun _ => ¬ K.Small (fun _ => True)) from h) (fun _ _ => hk))

theorem product_ultra {K : SetIdeal Y} (hj : J.IsUltrafilterDual) (hk : K.IsUltrafilterDual) :
    (product J K).IsUltrafilterDual :=
  hj.fubini _ (fun x => hk.pushforward (Prod.mk x))

end SetIdeal
end InfinitaryCombinatorics
