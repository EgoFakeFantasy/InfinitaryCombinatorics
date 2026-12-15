import InfinitaryCombinatorics.PCF.Ultra
import InfinitaryCombinatorics.Filters.Duality

/-! Generator theorem directly on the original set of indices. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {θ : Cardinal.{u}}

/-- Least ideal making the product directed below the threshold, whenever
directedness at that threshold has been established. -/
theorem below_le_of_directed {K : Ideal I}
    (hd : (frame a K).PointwiseStrictDirectedBelow θ) : Ideal.Le (belowIdeal a θ) K := by
  intro S hs
  by_contra hn
  obtain ⟨U, hu, hle, hS⟩ := (SetIdeal.positive_iff_ultra K {i | S i}).mp hn
  obtain ⟨D, hD, hc⟩ := hs U hu (fun h => hu.not_small_and_compl_small S ⟨h, hS⟩)
  obtain ⟨g, hg⟩ := hd D hD (fun d => d.val)
  exact not_cofinal_of_bound hu hc (g := g) (fun i => hle _ (hg i))

theorem localize_le {J K : Ideal I} {X : I → Prop}
    (hle : Ideal.Le J K) (hx : K.Eventually X) : Ideal.Le (J.localize X) K := by
  intro S hs
  exact K.subset_small (K.union_small (hle _ hs) hx) fun i hi =>
    or_iff_not_imp_right.mpr fun hn => ⟨hi, not_not.mp hn⟩

theorem small_of_local_scale (hθ : θ.IsRegular) {X : Set I}
    (s : PointwiseStrictScale (frame a ((belowIdeal a θ).localize (· ∈ X))) (length θ)) :
    (belowIdeal a (Order.succ θ)).Small (· ∈ X) := by
  intro U hu hX
  by_cases hle : Ideal.Le (belowIdeal a θ) U
  · have he := (hu.small_or_compl_small (· ∈ X)).resolve_left hX
    have t := (s.withLargerIdeal U (localize_le hle (X := X.Mem) he)).toScale hu.isProper
    exact (cofBelow_iff a (tcf_of_scale a hθ t) _).mpr (Order.lt_succ _)
  · unfold Ideal.Le at hle
    push Not at hle
    obtain ⟨S, hs, hn⟩ := hle
    exact below_mono a (Order.le_succ _) S hs U hu hn

variable [Infinite I]

/-- A scale on X and directedness on its complement identify the entire
successor ideal. In the global scale case the complement is empty. -/
theorem regular_step (hθ : θ.IsRegular) (hg : 2 ^ #I < θ)
    (hd : (frame a (belowIdeal a θ)).PointwiseStrictDirectedBelow θ) (x : Section a) :
    (frame a (belowIdeal a θ)).PointwiseStrictDirectedBelow (Order.succ θ) ∨
      ∃ X : Set I, Generates a θ X ∧
        Nonempty (PointwiseStrictScale (frame a ((belowIdeal a θ).localize (· ∈ X))) (length θ)) ∧
        (frame a (belowIdeal a (Order.succ θ))).PointwiseStrictDirectedBelow (Order.succ θ) := by
  let J := belowIdeal a θ
  let K := belowIdeal a (Order.succ θ)
  have hjk : Ideal.Le J K := below_mono a (Order.le_succ _)
  suffices (frame a J).PointwiseStrictDirectedBelow (Order.succ θ) ∨
      ∃ X : Set I, Nonempty (PointwiseStrictScale (frame a (J.localize (· ∈ X))) (length θ)) ∧
        (frame a (J.localize (· ∈ Xᶜ))).PointwiseStrictDirectedBelow (Order.succ θ) by
    rcases this with h | ⟨X, ⟨s⟩, ht⟩
    · exact Or.inl h
    have hx : K.Small (· ∈ X) := small_of_local_scale hθ s
    have he : K.Eventually (· ∈ Xᶜ) :=
      K.subset_small hx fun _ hi => not_not.mp hi
    have hle := localize_le hjk he
    exact Or.inr ⟨X, fun S => ⟨below_le_of_directed ht S.Mem, hle S.Mem⟩, ⟨s⟩,
      ht.withLargerIdeal K hle⟩
  rcases trichotomy hθ hg hd x with h | h
  · exact Or.inl h
  rcases h with hs | ⟨X, Y, hcover, _, _, hs, hy⟩
  · obtain ⟨s⟩ := hs
    refine Or.inr ⟨univ, ⟨s.withLargerIdeal _ (J.le_localize _)⟩, ?_⟩
    intro ι _ d
    exact ⟨x, fun _ => J.subset_small J.empty_small fun _ hi => hi.2 trivial⟩
  · have hle : Ideal.Le (J.localize Y) (J.localize (fun i => ¬ X i)) := by
      intro S hs
      exact J.subset_small hs fun i hi => ⟨hi.1, (hcover i).resolve_left hi.2⟩
    exact Or.inr ⟨{i | X i}, hs, hy.withLargerIdeal _ hle⟩

section
variable (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, 2 ^ #I < a i)
include hr hp

theorem directed_indexed (κ : Cardinal.{u}) :
    (frame a (belowIdeal a κ)).PointwiseStrictDirectedBelow κ := by
  refine Cardinal.lt_wf.induction (motive := fun μ =>
    (frame a (belowIdeal a μ)).PointwiseStrictDirectedBelow μ) κ ?_
  intro μ ih T ht d
  by_cases h : ∀ i, #T < a i
  · obtain ⟨g, hg⟩ := section_bound hr h d
    exact ⟨g, fun j => (belowIdeal a μ).eventually_of_forall fun i =>
      ⟨(hg j i).le, (hg j i).not_ge⟩⟩
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hg := (hp i).trans_le hi
  have hinf := (aleph0_le_mk I).trans ((cantor #I).trans hg).le
  have hle := below_mono a (Order.succ_le_of_lt ht)
  have hd := ih #T ht
  rcases isRegular_or_isSingular hinf with hreg | hsing
  · let x : Section a := fun j => Ordinal.ToType.mk ⟨0, (hr j).ord_pos⟩
    rcases regular_step hreg hg hd x with hnext | ⟨_, _, _, hnext⟩
    · exact hnext.withLargerIdeal _ (below_mono a ht.le) T (Order.lt_succ _) d
    · exact hnext.withLargerIdeal _ hle T (Order.lt_succ _) d
  · exact (pointwiseStrictDirectedBelow_succ_of_isSingular hsing hd).withLargerIdeal
      _ (below_mono a ht.le) T (Order.lt_succ _) d

theorem generator_indexed (h : Possible a θ) :
    ∃ b : Set I, Generates a θ b ∧ ¬ (belowIdeal a θ).Small (· ∈ b) ∧
      HasTrueCofinality (frame a ((belowIdeal a θ).localize (· ∈ b))) (length θ) := by
  obtain ⟨i, hi⟩ := h.lower hr
  obtain ⟨hθ, U, hu, ht⟩ := h
  have hle := positive_threshold a hu ht le_rfl
  obtain ⟨t⟩ := ht.hasScaleWitness
  have hn : ¬ (frame a U).PointwiseStrictDirectedBelow (Order.succ θ) := by
    intro hd
    obtain ⟨g, hg⟩ := hd _ ((mk_length_level θ).trans_lt (Order.lt_succ _)) t.seq
    exact not_cofinal_of_bound hu t.cofinal hg
  let x : Section a := fun j => Ordinal.ToType.mk ⟨0, (hr j).ord_pos⟩
  rcases regular_step hθ ((hp i).trans_le hi) (directed_indexed hr hp θ) x with
    hs | ⟨b, hb, ⟨s⟩, hd⟩
  · exact (hn (hs.withLargerIdeal _ hle)).elim
  have hpos : ¬ (belowIdeal a θ).Small (· ∈ b) := by
    intro hsmall
    apply hn
    apply hd.withLargerIdeal U
    intro S hs
    exact hle _ ((belowIdeal a θ).subset_small
      ((belowIdeal a θ).union_small ((hb {i | S i}).mp hs) hsmall)
      fun i hi => or_iff_not_imp_right.mpr fun hn' => ⟨hi, hn'⟩)
  exact ⟨b, hb, hpos, tcf_of_scale a hθ (s.toScale
    (((belowIdeal a θ).localize_isProper_iff _).mpr hpos))⟩

end

omit [Infinite I] in
/-- Off the spectrum there is no jump in the filtration. -/
theorem no_jump_indexed (hr : ∀ i, (a i).IsRegular) {θ : Cardinal.{u}} (hn : ¬ Possible a θ) :
    belowIdeal a (Order.succ θ) = belowIdeal a θ := by
  apply Ideal.ext
  intro S
  refine ⟨fun hs U hu hS => ?_, below_mono a (Order.le_succ θ) S⟩
  obtain ⟨μ, hm, ht⟩ := ultra_tcf_indexed hr hu
  have hle := Order.lt_succ_iff.mp ((cofBelow_iff a ht _).mp (hs U hu hS))
  exact (cofBelow_iff a ht _).mpr (lt_of_le_of_ne hle (by
    rintro rfl
    exact hn ⟨hm, U, hu, ht⟩))

/-- Simultaneous generators as a relation. No spectrum subtype is used
as the domain of a product. -/
theorem generators_for (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, 2 ^ #I < a i)
    {τ : Type u} (k : τ → Cardinal.{u}) :
    ∃ B : τ → Set I, ∀ t, Generates a (k t) (B t) ∧
      (Possible a (k t) ↔ ¬ (belowIdeal a (k t)).Small (· ∈ B t)) := by
  classical
  refine Classical.axiomOfChoice (β := fun _ : τ => Set I)
    (r := fun t B => Generates a (k t) B ∧ (Possible a (k t) ↔ ¬ (belowIdeal a (k t)).Small (· ∈ B))) ?_
  intro t
  let θ := k t
  by_cases h : Possible a θ
  · obtain ⟨b, hg, hn, _⟩ := generator_indexed hr hp h
    exact ⟨b, hg, iff_of_true h hn⟩
  · refine ⟨∅, fun S => ?_, iff_of_false h (not_not.mpr (belowIdeal a θ).empty_small)⟩
    change (belowIdeal a (Order.succ θ)).Small (· ∈ S) ↔ (belowIdeal a θ).Small (· ∈ S \ ∅)
    rw [no_jump_indexed hr h, Set.diff_empty]

/- Preserve the named arguments of the injective enumeration API. -/
section Compatibility
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
theorem directed_below (ha : Function.Injective a) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, 2 ^ #I < a i)
    (θ : Cardinal.{u}) :
    (frame a (belowIdeal a θ)).PointwiseStrictDirectedBelow θ :=
  directed_indexed hr hp θ

/-- A generator witnesses the whole successor step and supports a true
cofinality scale modulo the restricted lower ideal. -/
theorem generator_scale (ha : Function.Injective a) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, 2 ^ #I < a i)
    {θ : Cardinal.{u}} (h : Possible a θ) :
    ∃ b : Set I, Generates a θ b ∧ ¬ (belowIdeal a θ).Small (· ∈ b) ∧
      HasTrueCofinality (frame a ((belowIdeal a θ).localize (· ∈ b))) (length θ) :=
  generator_indexed hr hp h

theorem ultra_tcf (ha : Function.Injective a) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, 2 ^ #I < a i)
    {U : Ideal I} (hu : U.IsUltrafilterDual) :
    ∃ θ : Cardinal.{u}, θ.IsRegular ∧ HasTrueCofinality (frame a U) (length θ) :=
  ultra_tcf_indexed hr hu

variable (ha : Function.Injective a) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, 2 ^ #I < a i)
include ha hr hp

/-- Off the spectrum there is no jump in the filtration. -/
theorem no_jump {θ : Cardinal.{u}} (hn : ¬ Possible a θ) :
    belowIdeal a (Order.succ θ) = belowIdeal a θ := by
  apply Ideal.ext
  intro S
  refine ⟨fun hs U hu hS => ?_, below_mono a (Order.le_succ θ) S⟩
  obtain ⟨μ, hm, ht⟩ := ultra_tcf ha hr hp hu
  have hle := Order.lt_succ_iff.mp ((cofBelow_iff a ht _).mp (hs U hu hS))
  exact (cofBelow_iff a ht _).mpr (lt_of_le_of_ne hle (by
    rintro rfl
    exact hn ⟨hm, U, hu, ht⟩))

/-- Simultaneous generators as a relation. No spectrum subtype is used
as the domain of a product. -/
theorem generating_sequence :
    ∃ B : Cardinal.{u} → Set I, ∀ θ, Generates a θ (B θ) ∧
      (Possible a θ ↔ ¬ (belowIdeal a θ).Small (· ∈ B θ)) := by
  classical
  refine Classical.axiomOfChoice (β := fun _ : Cardinal.{u} => Set I)
    (r := fun θ B => Generates a θ B ∧ (Possible a θ ↔ ¬ (belowIdeal a θ).Small (· ∈ B))) ?_
  intro θ
  by_cases h : Possible a θ
  · obtain ⟨b, hg, hn, _⟩ := generator_scale ha hr hp h
    exact ⟨b, hg, iff_of_true h hn⟩
  · refine ⟨∅, fun S => ?_, iff_of_false h (not_not.mpr (belowIdeal a θ).empty_small)⟩
    rw [no_jump ha hr hp h, Set.diff_empty]

end Compatibility
end InfinitaryCombinatorics.PCF
