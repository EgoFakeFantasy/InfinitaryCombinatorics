import InfinitaryCombinatorics.PCF.CountablePcfClub
import InfinitaryCombinatorics.PCF.CountableSpectrumSequence
import InfinitaryCombinatorics.PCF.SmoothLabels

/-!
# Thinning one column of regular cardinals

Within any uncountable set of rows, either some label has an
uncountable fiber or there are ω₁ strictly increasing labels. In the second case
apply the club bound at their singular supremum and transport each
countable support back along the selected row indices.
-/

namespace InfinitaryCombinatorics.PCF
open Set Cardinal
universe u

variable {X : Type u} {r : X → Cardinal.{u}} {u₀ : Cardinal.{u}}

/-- Start with a prescribed set of rows, so the selection can be repeated
on later columns while preserving bounds established on earlier columns. -/
theorem QuietThrough.single_column_on (h : QuietThrough u₀) (S : Set X)
    (many : ¬ S.Countable) (hr : ∀ i, (r i).IsRegular)
    (large : ∀ i, ℵ₁ < r i) (bound : ∀ i, r i ≤ u₀) :
    ∃ T ⊆ S, ¬ T.Countable ∧ ∀ τ, SmallOn r ℵ₀ T τ → τ ≤ u₀ := by
  let label (x : S) := r x.val
  by_cases few : (range label).Countable
  · let fiber (ρ : Cardinal.{u}) := {x ∈ S | r x = ρ}
    have ex : ∃ ρ, ¬ (fiber ρ).Countable := by
      by_contra! hfib
      apply many
      have c : (⋃ ρ ∈ range label, fiber ρ).Countable := few.biUnion fun ρ _ => hfib ρ
      apply c.mono
      intro x hx
      apply mem_iUnion₂.mpr
      exact ⟨r x,⟨⟨x,hx⟩,rfl⟩,hx,rfl⟩
    obtain ⟨ρ,hρ⟩ := ex
    refine ⟨fiber ρ,fun _ hx => hx.1,hρ,?_⟩
    rintro τ ⟨V,sub,size,onV⟩
    have possible := (possible_restrict_iff hr V).mpr onV
    obtain ⟨i,_⟩ := possible.lower (fun x => hr x.val)
    have : Nonempty V := ⟨i⟩
    have eq : (fun x : V => r x.val) = (fun _ : V => r i.val) := by
      funext x
      exact (sub x.property).2.trans (sub i.property).2.symm
    rw [eq] at possible
    have small := size.trans_lt (aleph0_lt_aleph_one.trans (large i.val))
    exact ((constant_possible_iff (hr i.val) small τ).mp possible).le.trans (bound i.val)
  obtain ⟨p,inc⟩ := increasing_of_uncountable_labels few
  obtain ⟨L,hl,hs,hcf,hb,cof⟩ := singular_of_increasing_labels inc
    (fun i => large (p i).val) (fun i => bound (p i).val)
  obtain ⟨e,mono,_,upper⟩ := h.thin hl hs hcf (b := label ∘ p)
    (fun i => hr (p i).val) (fun i => aleph0_lt_aleph_one.trans (large (p i).val)) hb cof
  let d (i : Point (ℵ₁ : Cardinal.{u})) := (p (e i)).val
  have inj : Function.Injective d := fun _ _ eq => mono.injective (congrArg r eq)
  refine ⟨range d,range_subset_iff.mpr (fun i => (p (e i)).property),?_,?_⟩
  · intro c
    have le := c.le_aleph0
    simp only [mk_range_eq d inj,Point,mk_ord_toType] at le
    exact aleph0_lt_aleph_one.not_ge le
  rintro τ ⟨V,sub,size,onV⟩
  have small : #(d ⁻¹' V) ≤ ℵ₀ := (mk_preimage_of_injective d V inj).trans size
  refine (upper τ ⟨d ⁻¹' V,subset_univ _,small,?_⟩).trans hl
  change OnSupport (r ∘ d) (d ⁻¹' V) τ
  apply (onSupport_image_local d hr (d ⁻¹' V) (fun i _ =>
    small.trans_lt (aleph0_lt_aleph_one.trans (large (d i))))).mp
  rwa [image_preimage_eq_of_subset sub]

/-- The full-domain version of single-column thinning. -/
theorem QuietThrough.single_column (h : QuietThrough u₀)
    (many : ¬ (Set.univ : Set X).Countable) (hr : ∀ i, (r i).IsRegular)
    (large : ∀ i, ℵ₁ < r i) (bound : ∀ i, r i ≤ u₀) :
    ∃ S : Set X, ¬ S.Countable ∧ ∀ τ, SmallOn r ℵ₀ S τ → τ ≤ u₀ := by
  obtain ⟨S,_,unc,upper⟩ := h.single_column_on Set.univ many hr large bound
  exact ⟨S,unc,upper⟩

end InfinitaryCombinatorics.PCF
