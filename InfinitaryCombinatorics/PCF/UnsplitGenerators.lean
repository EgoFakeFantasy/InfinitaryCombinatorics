import InfinitaryCombinatorics.PCF.UnsplitSpectrum

/-!
# Upper and lower unsplit refinements of generators

Delete the generator of the largest split to shrink a support, or
adjoin it to enlarge one. Both steps strictly decrease the split peak.
The enlargement may respect an arbitrary list of existing inner tests:
it contains the original tested representatives, not necessarily the
enlarged ones. That distinction matters for simultaneous nesting.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I : Type u} {a : I → Cardinal.{u}} {S : Set I} {τ ν : Cardinal.{u}}
  {L : Type v} {b : L → Cardinal.{u}} {B : Cardinal.{u} → Set I}

/-- The split-peeling argument with a predicate on the admissible
supports, so that the two directions share the same termination proof. -/
theorem unsplit_refine (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (Q : Set I → Prop) (init : ∃ S, Q S)
    (step : ∀ S, Q S → ∀ ν, OnSupport a S ν → OnSupport a Sᶜ ν →
      ∃ T, Q T ∧ ∀ ρ, ν ≤ ρ → OnSupport a T ρ → OnSupport a Tᶜ ρ →
        ν < ρ ∧ OnSupport a S ρ ∧ OnSupport a Sᶜ ρ) :
    ∃ T, Q T ∧ UnsplitSpectrum a T := by
  classical
  let peak (S : Set I) (ν) := IsGreatest {ρ | OnSupport a S ρ ∧ OnSupport a Sᶜ ρ} ν
  by_contra h
  have bad (S) (hs : Q S) : ¬ UnsplitSpectrum a S := fun hu => h ⟨S,hs,hu⟩
  let P := {ν | ∃ S, Q S ∧ peak S ν}
  have hn : P.Nonempty := by
    obtain ⟨S,hS⟩ := init
    obtain ⟨ν,hν⟩ := split_spectral_maximum hr hp (bad _ hS)
    exact ⟨ν,S,hS,hν⟩
  obtain ⟨ν,⟨S,hs,hν⟩,hmin⟩ := wellFounded_lt.has_min P hn
  obtain ⟨T,ht,hl⟩ := step S hs ν hν.1.1 hν.1.2
  obtain ⟨ρ,hρ⟩ := split_spectral_maximum hr hp (bad _ ht)
  apply hmin ρ ⟨_,ht,hρ⟩
  by_contra! hn'
  obtain ⟨hlt,hh⟩ := hl ρ hn' hρ.1.1 hρ.1.2
  exact hlt.not_ge (hν.2 hh)

theorem Generates.split_lt (hg : Generates a τ S)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (h : OnSupport a S ν) (h' : OnSupport a Sᶜ ν) : ν < τ := by
  apply (Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp hg.small _ h)).lt_of_ne
  rintro rfl
  exact hg.not_on_compl hr hp h'

/-- Starting with any generator, get a smaller one inside it with
disjoint spectra on opposite sides. -/
theorem Generates.unsplit_subset (hg : Generates a τ S)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    ∃ T, (T ⊆ S ∧ Generates a τ T) ∧ UnsplitSpectrum a T := by
  refine unsplit_refine hr hp (fun T => T ⊆ S ∧ Generates a τ T) ⟨S,Subset.rfl,hg⟩ ?_
  rintro T ⟨ht,hT⟩ ν hν hc
  have hl := hT.split_lt hr hp hν hc
  have hreg := ((possible_restrict_iff hr T).mpr hν).1
  obtain ⟨U,hu,_,htcf⟩ := hν
  obtain ⟨D,hD⟩ := progressive_generator hr hp
    (show Possible a ν from ⟨hreg,U,hu,htcf⟩)
  refine ⟨T \ D,⟨diff_subset.trans ht,hT.replace ?_ ?_⟩,fun ρ h hl' hc' => ?_⟩
  · apply (belowIdeal a _).subset_small
      (below_mono a (Order.succ_le_of_lt hl) _ hD.small)
    exact fun _ hj => by_contra fun hn => hj.2 ⟨hj.1,hn⟩
  · exact (belowIdeal a _).subset_small hT.small diff_subset
  obtain rfl|hlt := h.eq_or_lt
  · exact (hD.not_on_compl hr hp (hl'.mono fun _ h => h.2)).elim
  exact ⟨hlt,hD.split_above hlt ⟨hl',hc'⟩⟩

/-- The original generators of all previously tested labels still
fit in the enlargement whenever their labels are supported there. -/
theorem TestsLabels.unsplit_superset (ht : TestsLabels a B b)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hg : ∀ τ, Generates a τ (B τ)) (τ : Cardinal.{u}) :
    ∃ S, (B τ ⊆ S ∧ Generates a τ S ∧
      ∀ x, OnSupport a S (b x) → B (b x) ⊆ S) ∧ UnsplitSpectrum a S := by
  let good (S : Set I) := B τ ⊆ S ∧ Generates a τ S ∧
    ∀ x, OnSupport a S (b x) → B (b x) ⊆ S
  refine unsplit_refine hr hp good ⟨B τ,Subset.rfl,hg τ,ht τ⟩ ?_
  rintro S ⟨hs,hS,hb⟩ ν hν hc
  have hl := hS.split_lt hr hp hν hc
  refine ⟨S ∪ B ν,⟨hs.trans subset_union_left,hS.replace ?_ ?_,?_⟩,?_⟩
  · exact (belowIdeal a _).subset_small (belowIdeal a _).empty_small
      fun _ h => h.2 (Or.inl h.1)
  · exact (belowIdeal a _).union_small hS.small
      (below_mono a (Order.succ_le_succ hl.le) _ (hg ν).small)
  · rintro x ⟨U,hu,hn,hc'⟩
    by_cases hu' : U.Small (· ∈ S)
    · have hbn : ¬ U.Small (· ∈ (B ν)) := fun h => hn (U.union_small hu' h)
      exact (ht ν x ⟨U,hu,hbn,hc'⟩).trans subset_union_right
    exact (hb x ⟨U,hu,hu',hc'⟩).trans subset_union_left
  intro ρ h hl' hc'
  obtain rfl|hlt := h.eq_or_lt
  · exact ((hg ν).not_on_compl hr hp
      (hc'.mono fun _ hj hk => hj (Or.inr hk))).elim
  obtain ⟨U,hu,hn,htcf⟩ := hl'
  have hsm := positive_threshold a hu htcf (Order.succ_le_of_lt hlt) _ (hg ν).small
  exact ⟨hlt,⟨U,hu,fun hh => hn (U.union_small hh hsm),htcf⟩,
    hc'.mono fun _ hj hk => hj (Or.inl hk)⟩

/-- With every spectral label tested, nesting forces every support
to be unsplit. This direction uses the *same* inner generator on both
sides of a hypothetical split. -/
theorem SpectralSystem.unsplit {X : Type v} {k : X → Cardinal.{u}}
    {C : X → Set I} (h : SpectralSystem a k C)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hk : ∀ τ, Possible a τ → τ ∈ range k) (x : X) : UnsplitSpectrum a (C x) := by
  intro τ hτ h'
  have pos : Possible a τ := by
    have hreg := ((possible_restrict_iff hr (C x)).mpr hτ).1
    obtain ⟨U,hu,_,ht⟩ := hτ
    exact ⟨hreg,U,hu,ht⟩
  obtain ⟨y,rfl⟩ := hk _ pos
  exact (h.generates y).not_on_compl hr hp
    (h'.mono fun _ hj hi => hj (h.nested x y hτ hi))

end InfinitaryCombinatorics.PCF
