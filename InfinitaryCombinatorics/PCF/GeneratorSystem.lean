import InfinitaryCombinatorics.PCF.ProgressiveGenerators

/-! Closed generators, support spectra and finite covers. As in the old
GeneratorSystem API, the ideal equivalence controls arbitrary subsets.
All simultaneous choices here are indexed by small codes. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {θ μ : Cardinal.{u}} {S T : Set I}

theorem Generates.small (h : Generates a θ S) :
    (belowIdeal a (Order.succ θ)).Small (· ∈ S) := by
  apply (h S).mpr
  rw [diff_self]
  exact (belowIdeal a θ).empty_small

theorem Generates.unique_mod (h : Generates a θ S) (k : Generates a θ T) :
    (belowIdeal a θ).Small (· ∈ (S \ T : Set I)) ∧ (belowIdeal a θ).Small (· ∈ (T \ S : Set I)) :=
  ⟨(k S).mp h.small, (h T).mp k.small⟩

theorem Generates.large (h : Generates a θ S) {U : Ideal I} (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame a U) (length θ)) (hw : Jump a T θ)
    (hn : ¬ U.Small (· ∈ T)) : ¬ U.Small (· ∈ S) := by
  intro hs
  exact hn (U.subset_small (U.union_small
    (positive_threshold a hu ht le_rfl _ ((h T).mp hw.2)) hs)
    fun _ hi => or_iff_not_imp_right.mpr fun he => ⟨hi, he⟩)

variable (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
include hr hp

theorem ultra_generator (h : Generates a θ S) {U : Ideal I} (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame a U) (length θ)) : ¬ U.Small (· ∈ S) := by
  obtain ⟨μ, hm, hμ⟩ := ultra_tcf_indexed hr hu
  have hθ := unique_tcf a ht hμ
  subst μ
  obtain ⟨T, hn, hc⟩ := ultra_support hr hp hu hm ht
  exact h.large hu ht ⟨fun h' => hn (positive_threshold a hu ht le_rfl _ h'),
    (carries_iff hr hp hm T).mp hc⟩ hn

/-- A generator tests membership of its label in every restricted spectrum. -/
theorem support_test (h : Generates a θ S) :
    OnSupport a T θ ↔ ¬ (belowIdeal a θ).Small (· ∈ (T ∩ S : Set I)) := by
  constructor
  · rintro ⟨U,hu,hn,ht⟩ hs
    have hc := (hu.small_or_compl_small (· ∈ S)).resolve_left (ultra_generator hr hp h hu ht)
    exact hn (U.subset_small (U.union_small (positive_threshold a hu ht le_rfl _ hs) hc)
      fun _ hi => or_iff_not_imp_right.mpr fun he => ⟨hi,not_not.mp he⟩)
  · intro hn
    change ¬ ∀ U : Ideal I, U.IsUltrafilterDual → ¬ U.Small (· ∈ (T ∩ S : Set I)) →
      CofBelow a U θ at hn
    push Not at hn
    obtain ⟨U,hu,hpos,hlo⟩ := hn
    obtain ⟨μ,_,ht⟩ := ultra_tcf_indexed hr hu
    have hle := Order.lt_succ_iff.mp ((cofBelow_iff a ht _).mp
      (h.small U hu fun h' => hpos (U.subset_small h' fun _ hi => hi.2)))
    have he := le_antisymm hle (le_of_not_gt fun h' => hlo ((cofBelow_iff a ht θ).mpr h'))
    subst μ
    exact ⟨U,hu,fun h' => hpos (U.subset_small h' fun _ hi => hi.1),ht⟩

theorem closed_generators_for (k : X → Cardinal.{u}) :
    ∃ B : X → Set I, ∀ x, Generates a (k x) (B x) ∧ pcfClosure a (B x) = B x ∧
      (Possible a (k x) ↔ ¬ (belowIdeal a (k x)).Small (· ∈ (B x))) ∧
      (Possible a (k x) → HasTrueCofinality
        (frame a ((belowIdeal a (k x)).localize (· ∈ (B x)))) (length (k x))) := by
  classical
  refine Classical.axiomOfChoice (β := fun _ : X => Set I)
    (r := fun x S => Generates a (k x) S ∧ pcfClosure a S = S ∧
      (Possible a (k x) ↔ ¬ (belowIdeal a (k x)).Small (· ∈ S)) ∧
      (Possible a (k x) → HasTrueCofinality
        (frame a ((belowIdeal a (k x)).localize (· ∈ S))) (length (k x)))) ?_
  intro x
  by_cases h : Possible a (k x)
  · obtain ⟨S,hS⟩ := progressive_generator hr hp h
    have hg := closed_generator hr hp hS
    have hn : ¬ (belowIdeal a (k x)).Small (· ∈ (pcfClosure a S)) := by
      obtain ⟨_,U,hu,ht⟩ := h
      exact fun hs => ultra_generator hr hp hg hu ht (positive_threshold a hu ht le_rfl _ hs)
    obtain ⟨s⟩ := (carries_iff hr hp h.1 _).mpr hg.small
    exact ⟨_,hg,pcfClosure_idem hr hp S,iff_of_true h hn,fun _ =>
      tcf_of_scale a h.1 (s.toScale (((belowIdeal a (k x)).localize_isProper_iff _).mpr hn))⟩
  · refine ⟨∅, fun T => ?_, ?_, iff_of_false h (not_not.mpr (belowIdeal a _).empty_small),
      fun hx => (h hx).elim⟩
    · change (belowIdeal a (Order.succ (k x))).Small (· ∈ T) ↔
        (belowIdeal a (k x)).Small (· ∈ (T \ ∅ : Set I))
      rw [no_jump_indexed hr h, diff_empty]
    · exact eq_empty_of_forall_notMem fun _ ⟨U,_,hn,_⟩ => hn U.empty_small

theorem progressive_enumeration [Nonempty I] :
    ∃ (k : Set I → Cardinal.{u}) (B : Set I → Set I),
      (∀ θ, Possible a θ ↔ θ ∈ range k) ∧
      ∀ x, Generates a (k x) (B x) ∧ pcfClosure a (B x) = B x ∧
        HasTrueCofinality (frame a ((belowIdeal a (k x)).localize (· ∈ (B x)))) (length (k x)) := by
  classical
  let i := Classical.choice (inferInstance : Nonempty I)
  let k := fun S => if h : ∃ θ, Jump a S θ then Classical.choose h else a i
  have hk (S) : Possible a (k S) := by
    unfold k
    split
    · exact (Classical.choose_spec ‹∃ θ, Jump a S θ›).possible hr
    · exact possible_coordinate a hr i
  obtain ⟨B,hB⟩ := closed_generators_for hr hp k
  refine ⟨k,B,fun θ => ⟨fun h => ?_,?_⟩,fun x =>
    ⟨(hB x).1,(hB x).2.1,(hB x).2.2.2 (hk x)⟩⟩
  · obtain ⟨S,hs⟩ := (progressive_jump hr hp).mp h
    have he : ∃ μ, Jump a S μ := ⟨θ,hs⟩
    exact ⟨S,(dif_pos he).trans ((Classical.choose_spec he).unique hs)⟩
  · rintro ⟨S,rfl⟩
    exact hk S

/-- Compactness on an arbitrary support. Only labels in its own PCF
spectrum occur in the finite cover. -/
theorem finite_cover {k : X → Cardinal.{u}} {B : X → Set I}
    (hk : ∀ μ, Possible a μ → μ ∈ range k) (hb : ∀ x, Generates a (k x) (B x))
    (S : Set I) :
    ∃ F : Finset X, (∀ x ∈ F, OnSupport a S (k x)) ∧ S ⊆ ⋃ x ∈ F, B x := by
  classical
  let J : Ideal I := {
    Small := fun T => ∃ F : Finset X, (∀ x ∈ F, OnSupport a S (k x)) ∧
      ∀ i, T i → ∃ x ∈ F, i ∈ B x
    empty_small := ⟨∅, by simp, fun _ h => h.elim⟩
    subset_small := by
      rintro _ _ ⟨F,hF,hc⟩ h
      exact ⟨F,hF,fun i hi => hc i (h i hi)⟩
    union_small := by
      rintro _ _ ⟨F,hF,hc⟩ ⟨G,hG,hd⟩
      refine ⟨F ∪ G,fun x h => (Finset.mem_union.mp h).elim (hF x) (hG x),fun i hi => ?_⟩
      rcases hi with h | h
      · obtain ⟨x,hx,hi⟩ := hc i h
        exact ⟨x,Finset.mem_union_left _ hx,hi⟩
      · obtain ⟨x,hx,hi⟩ := hd i h
        exact ⟨x,Finset.mem_union_right _ hx,hi⟩ }
  have hs : J.Small (· ∈ S) := by
    by_contra hn
    obtain ⟨U,hu,hle,hS⟩ := (SetIdeal.positive_iff_ultra J S).mp hn
    obtain ⟨μ,hm,ht⟩ := ultra_tcf_indexed hr hu
    obtain ⟨x,rfl⟩ := hk μ ⟨hm,U,hu,ht⟩
    have h : OnSupport a S (k x) :=
      ⟨U,hu,fun h => hu.not_small_and_compl_small (· ∈ S) ⟨h,hS⟩,ht⟩
    exact ultra_generator hr hp (hb x) hu ht (hle _ ⟨{x},by simpa using h,
      fun _ hi => ⟨x,Finset.mem_singleton_self _,hi⟩⟩)
  obtain ⟨F,hF,hc⟩ := hs
  exact ⟨F,hF,fun i hi => by simpa using hc i hi⟩

theorem support_maximum (hne : S.Nonempty) :
    ∃ μ, OnSupport a S μ ∧ (∀ θ, OnSupport a S θ → θ ≤ μ) ∧
      HasTrueCofinality (frame a ((belowIdeal a μ).localize (· ∈ S))) (length μ) := by
  classical
  obtain ⟨i,hi⟩ := hne
  letI : Nonempty I := ⟨i⟩
  obtain ⟨k,B,hk,hB⟩ := progressive_enumeration hr hp
  obtain ⟨F,hF,hc⟩ := finite_cover hr hp (fun μ => (hk μ).mp) (fun x => (hB x).1) S
  obtain ⟨x,hx,_⟩ := mem_iUnion₂.mp (hc hi)
  obtain ⟨m,hm,hmax⟩ := F.exists_max_image k ⟨x,hx⟩
  have upper (ν) (h : OnSupport a S ν) : ν ≤ k m := by
    obtain ⟨U,hu,hn,ht⟩ := h
    have ev := (hu.small_or_compl_small (· ∈ S)).resolve_left hn
    obtain ⟨y,hy,he⟩ := hu.exists_eventually_of_finset_cover (P := fun x i => i ∈ B x) F
      (U.eventually_mono ev fun i h => by simpa using hc h)
    have hpos : ¬ U.Small (· ∈ (B y)) := fun h => hu.not_small_and_compl_small _ ⟨h,he⟩
    exact (Order.lt_succ_iff.mp ((cofBelow_iff a ht _).mp
      ((hB y).1.small U hu hpos))).trans (hmax y hy)
  have small : (belowIdeal a (Order.succ (k m))).Small (· ∈ S) := by
    intro U hu hn
    obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed hr hu
    exact (cofBelow_iff a ht _).mpr (Order.lt_succ_iff.mpr (upper ν ⟨U,hu,hn,ht⟩))
  have hreg := ((hk _).mpr (mem_range_self m)).1
  obtain ⟨s⟩ := (carries_iff hr hp hreg _).mpr small
  have hn : ¬ (belowIdeal a (k m)).Small (· ∈ S) := by
    obtain ⟨U,hu,hn,ht⟩ := hF m hm
    exact fun h => hn (positive_threshold a hu ht le_rfl _ h)
  exact ⟨_,hF m hm,upper,tcf_of_scale a hreg
    (s.toScale (((belowIdeal a (k m)).localize_isProper_iff _).mpr hn))⟩

end InfinitaryCombinatorics.PCF
