import InfinitaryCombinatorics.PCF.CountablePcfClub
import InfinitaryCombinatorics.PCF.CountableSpectrumSequence
import InfinitaryCombinatorics.PCF.GeneratorSystem

/-!
# A stationary obstruction to countability of a bounded PCF spectrum

A tail ultrafilter on a cofinal row witnesses a cofinality strictly above
its supremum. PCF localization puts this same cofinality on a countable
subrow. A club disjoint from the high pseudopower points would let us
choose the row so that every such subrow has spectrum bounded by the
supremum. Progressiveness suffices for localization.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {u₀ : Cardinal.{u}}

/-- A cofinal collection of labels from the given spectrum forces
stationarily many high pseudopowers at its supremum. -/
theorem stationary_high_of_cofinal_spectrum
    (size : #I ≤ ℵ₀) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {L : Cardinal.{u}} (hs : L.IsSingular) (hcf : L.ord.cof = ℵ₁)
    {b : Point (ℵ₁ : Cardinal.{u}) → Cardinal.{u}} (spec : ∀ i, Possible a (b i))
    (big : ∀ i, ℵ₁ < b i) (hb : ∀ i, b i < L) (cof : ∀ ξ < L, ∃ i, ξ < b i) :
    IsStationary (highCountablePp L) := by
  by_contra h
  obtain ⟨e,mono,cof',small⟩ := thin_of_not_isStationary h hcf
    (fun i => (spec i).1) (fun i => aleph0_lt_aleph_one.trans (big i)) hb cof
  have fac : Factors (b ∘ e) L := by
    refine ⟨fun i => (spec (e i)).1,fun i => hb (e i),?_⟩
    intro ξ hξ
    obtain ⟨j,hj⟩ := cof' ξ hξ
    exact ⟨j,fun _ hle => hj.trans_le (mono.monotone hle)⟩
  have short : #(Point (ℵ₁ : Cardinal.{u})) < L := by
    simpa only [Point, mk_ord_toType, hcf] using hs.cof_ord_lt
  obtain ⟨τ,U,hτ,hu,tail,ht⟩ := fac.tail_tcf short
  have high := fac.tail_lower short hu.isProper tail ht
  have poss : Possible (b ∘ e) τ := ⟨hτ,U,hu,ht⟩
  have prog (i) : #(Point (ℵ₁ : Cardinal.{u})) < (b ∘ e) i := by
    simpa only [Point, mk_ord_toType, Function.comp_apply] using big (e i)
  obtain ⟨T,sub,le,w⟩ := spectrum_localization hr hp (fun i => spec (e i)) prog poss
  exact high.not_ge (small τ ⟨T,sub,le.trans size,w⟩)

/-- Only the spectrum through the indicated bound is counted. Labels
above the bound may exist. The indexing type stays in the original universe. -/
theorem QuietThrough.spectrum (h : QuietThrough u₀)
    (size : #I ≤ ℵ₀) (hr : ∀ i, (a i).IsRegular) (large : ∀ i, ℵ₁ < a i) :
    {τ | Possible a τ ∧ τ ≤ u₀}.Countable := by
  by_contra many
  have inf : {τ | Possible a τ ∧ τ ≤ u₀}.Infinite := fun fin => many fin.countable
  obtain ⟨τ,hτ,_⟩ := inf.nonempty
  obtain ⟨i,_⟩ := hτ.lower hr
  have : Nonempty I := ⟨i⟩
  have hp j := size.trans_lt (aleph0_lt_aleph_one.trans (large j))
  obtain ⟨k,_,enum,_⟩ := progressive_enumeration hr hp
  let T := {s : Set I | k s ≤ u₀}
  let f : T → Cardinal.{u} := fun s => k s.val
  have uncount : ¬ (range f).Countable := by
    intro hc
    apply many (hc.mono ?_)
    rintro ν ⟨poss,le⟩
    obtain ⟨s,rfl⟩ := (enum ν).mp poss
    exact ⟨⟨s,le⟩,rfl⟩
  obtain ⟨e,mono⟩ := increasing_of_uncountable_labels uncount
  have spec j : Possible a ((f ∘ e) j) := (enum _).mpr (mem_range_self (e j).val)
  have big j : ℵ₁ < (f ∘ e) j := by
    obtain ⟨x,hx⟩ := (spec j).lower hr
    exact (large x).trans_le hx
  obtain ⟨L,le,hs,cf,hb,cof⟩ :=
    singular_of_increasing_labels (u₀ := u₀) mono big (fun j => (e j).property)
  exact h L le hs cf (stationary_high_of_cofinal_spectrum size hr hp hs cf spec big hb cof)

/-- In particular an uncountable bounded part of a countable spectrum
gives a singular L of cofinality ℵ₁ with a stationary set of such points. -/
theorem stationary_high_of_uncountable_spectrum
    (size : #I ≤ ℵ₀) (hr : ∀ i, (a i).IsRegular) (large : ∀ i, ℵ₁ < a i)
    (many : ¬ {τ | Possible a τ ∧ τ ≤ u₀}.Countable) :
    ∃ L ≤ u₀, L.IsSingular ∧ L.ord.cof = ℵ₁ ∧ IsStationary (highCountablePp L) := by
  by_contra! h
  exact many (QuietThrough.spectrum h size hr large)

end InfinitaryCombinatorics.PCF
