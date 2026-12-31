import InfinitaryCombinatorics.PCF.SpectralHull

/-!
# A single-product criterion for full spectral nesting

There is no size restriction on the family of labels. Comparing the
original and the assigned products modulo the **same** ultrafilter is
equivalent to controlling the first expansion on one test at each
threshold. The stable hull then gives an actual nested system *above*
the chosen rows; unsplitness of those rows is not needed.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I : Type u} {X : Type v} {a : I → Cardinal.{u}}
    {b : X → Cardinal.{u}} {B : X → Set I} {S : Set I} {τ : Cardinal.{u}}

/-- Assignment of a row at each raw coordinate does not decrease true
cofinality if the rows contain those coordinates almost everywhere. -/
def SpectralTransfer (a : I → Cardinal.{u}) (b : X → Cardinal.{u})
    (B : X → Set I) : Prop :=
  ∀ (U : Ideal I) (p : I → X) (η ν : Cardinal.{u}), U.IsUltrafilterDual →
    HasTrueCofinality (frame a U) (length η) →
    HasTrueCofinality (frame (b ∘ p) U) (length ν) →
    (U.Eventually fun i => i ∈ B (p i)) → η ≤ ν

theorem SpectralExpansionBound.transfer (h : SpectralExpansionBound a b B)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hb : ∀ x, Possible a (b x)) : SpectralTransfer a b B := by
  intro U p η ν hu hc hc' he
  have hw : ∀ i, Possible a ((b ∘ p) i) := fun i => hb (p i)
  obtain ⟨μ,hm,ht⟩ := ultra_tcf_indexed (fun i => (hw i).1) hu
  obtain rfl := unique_tcf _ hc' ht
  obtain ⟨T,hT,hex⟩ := h ν (possible_of_possible hr hp hw ⟨hm,U,hu,hc'⟩)
  have hs := projected_generator hr hp hu hw hc' hT
  apply Order.lt_succ_iff.mp
  refine (below_iff_onSupport hr).mp hex η ⟨U,hu,?_,hc⟩
  intro hn
  exact (hu.small_iff_not_eventually _).mp hn
    (U.eventually_mono (U.eventually_and hs he) fun i hi => ⟨p i,hi.1,hi.2⟩)

/-- 逐行判别生成元。扩张界保证该行在标签的后继处小，
因此只需排除在其补集上仍能实现同一标签的超滤子。 -/
theorem SpectralExpansionBound.generates_iff (bound : SpectralExpansionBound a b B)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {x : X} (hx : Possible a (b x)) :
    Generates a (b x) (B x) ↔ ¬ OnSupport a (B x)ᶜ (b x) := by
  refine ⟨fun g => g.not_on_compl hr hp, fun hit => ?_⟩
  obtain ⟨T, ht, ex⟩ := bound _ hx
  apply generator_of_ultra hr hp ((belowIdeal a _).subset_small ex ?_)
  · intro U hu hc bad
    exact hit ⟨U, hu, fun sm => hu.not_small_and_compl_small _ ⟨bad, sm⟩, hc⟩
  obtain ⟨_, U, hu, hc⟩ := hx
  exact fun _ e => ⟨x, ⟨U, hu, ultra_generator hr hp ht hu hc, hc⟩, e⟩

/-- The testing support may live on a different domain. Only the chosen
labels on that support have to occur in the test product. -/
theorem SpectralTransfer.cross_small {J : Type u} {c : J → Cardinal.{u}}
    {T : Set J} (h : SpectralTransfer a b B) (ha : ∀ i, (a i).IsRegular)
    (hr : ∀ i, (c i).IsRegular) (hp : ∀ i, #I < c i)
    (hs : (belowIdeal c τ).Small (· ∈ T)) :
    (belowIdeal a τ).Small (· ∈ ({i : I | ∃ x, OnSupport c T (b x) ∧ i ∈ B x})) := by
  classical
  apply (below_iff_onSupport ha).mpr
  rintro η ⟨U,hu,hn,hc⟩
  have hne : ({i | ∃ x, OnSupport c T (b x) ∧ i ∈ B x}).Nonempty :=
    by_contra fun he => hn (U.subset_small U.empty_small fun i hi => he ⟨i,hi⟩)
  obtain ⟨_,x₀,h₀,_⟩ := hne
  have ex (i : I) : ∃ x, OnSupport c T (b x) ∧ (i ∈ {i | ∃ x, OnSupport c T (b x) ∧ i ∈ B x} → i ∈ B x) := by
    by_cases hi : i ∈ {i | ∃ x, OnSupport c T (b x) ∧ i ∈ B x}
    · obtain ⟨x,hx,hix⟩ := hi
      exact ⟨x,hx,fun _ => hix⟩
    exact ⟨x₀,h₀,fun h => (hi h).elim⟩
  choose p hS hB using ex
  have reg (i) : ((b ∘ p) i).IsRegular :=
    ((possible_restrict_iff hr T).mpr (hS i)).1
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed reg hu
  have hle := h U p η ν hu hc ht
    (U.eventually_mono ((hu.small_or_compl_small _).resolve_left hn) hB)
  choose D hD hd htc using hS
  exact hle.trans_lt ((below_iff_onSupport hr).mp hs ν
    ⟨U.fubini D,hu.fubini D hD,hu.isProper.not_eventually_of_forall_not hd,
      fubini_tcf hr hp D hD htc hu ht⟩)

/-- In fact transfer controls the first expansion on *every* support,
whether or not it generates a threshold. -/
theorem SpectralTransfer.expansion_small (h : SpectralTransfer a b B)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hs : (belowIdeal a τ).Small (· ∈ S)) :
    (belowIdeal a τ).Small (· ∈ (spectralExpansion a b B S)) :=
  h.cross_small hr hr hp hs

theorem SpectralTransfer.bound (h : SpectralTransfer a b B)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    SpectralExpansionBound a b B := by
  intro ν hv
  obtain ⟨T,hT⟩ := progressive_generator hr hp hv
  exact ⟨T,hT,h.expansion_small hr hp hT.small⟩

theorem SpectralSystem.transfer (h : SpectralSystem a b B)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hb : ∀ x, Possible a (b x)) (hall : ∀ τ, Possible a τ → τ ∈ range b) :
    SpectralTransfer a b B := by
  apply SpectralExpansionBound.transfer _ hr hp hb
  intro ν hv
  obtain ⟨x,rfl⟩ := hall ν hv
  refine ⟨B x,h.generates x,(belowIdeal a _).subset_small (h.generates x).small ?_⟩
  rintro i ⟨y,hy,hi⟩
  exact h.nested x y hy hi

/-- The full-spectrum statement, for arbitrary enumerations and
repetitions. The transfer requirement reads only the rows hit by one
map from the raw coordinates, not an entire product on the spectrum. -/
theorem spectralSystem_iff_transfer (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hb : ∀ x, Possible a (b x)) (hall : ∀ τ, Possible a τ → τ ∈ range b) :
    (∃ C, SpectralSystem a b C) ↔
      ∃ B, (∀ x, Generates a (b x) (B x)) ∧ SpectralTransfer a b B := by
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C,h.generates,h.transfer hr hp hb hall⟩
  rintro ⟨B,hg,h⟩
  exact ⟨_,(h.bound hr hp).system hr hp hall hg⟩

end InfinitaryCombinatorics.PCF
