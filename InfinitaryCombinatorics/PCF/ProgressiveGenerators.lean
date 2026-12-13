import InfinitaryCombinatorics.PCF.Universal
import InfinitaryCombinatorics.PCF.Stabilization
import InfinitaryCombinatorics.PCF.Closure

/-! Generators for progressive indexed products. A universally cofinal
family is made increasing and obedient to one small ladder at each
stage. The interval lemma then gives a chain of supports, and club
guessing reduces it to a single generator. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {θ τ : Cardinal.{u}}

theorem generator_of_ultra {S : Set I} (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hs : (belowIdeal a (Order.succ θ)).Small S)
    (hit : ∀ U : Ideal I, U.IsUltrafilterDual →
      HasTrueCofinality (frame a U) (length θ) → ¬ U.Small S) : Generates a θ S := by
  let J := belowIdeal a θ
  intro T
  refine ⟨fun ht => ?_,fun h => ?_⟩
  · by_contra hn
    obtain ⟨U, hu, hle, hT⟩ := (SetIdeal.positive_iff_ultra J (T \ S)).mp hn
    have hnT : ¬ U.Small T := fun h => hu.not_small_and_compl_small (T \ S : Set I)
      ⟨U.subset_small h fun _ hi => hi.1, hT⟩
    obtain ⟨μ, _, hm⟩ := ultra_tcf_indexed hr hu
    have hl := Order.lt_succ_iff.mp ((cofBelow_iff a hm _).mp (ht U hu hnT))
    rcases hl.eq_or_lt with rfl | hlt
    · exact hit U hu hm (U.subset_small hT fun _ hi hx => hx.2 hi)
    · obtain ⟨d⟩ := hm.hasScaleWitness
      obtain ⟨g, hg⟩ := progressive_directed hr hp θ _
        ((mk_length_level μ).trans_lt hlt) d.seq
      exact not_cofinal_of_bound hu d.cofinal (g := g) fun x => hle _ (hg x)
  · exact (belowIdeal a _).subset_small
      ((belowIdeal a _).union_small (below_mono a (Order.le_succ _) _ h) hs)
      fun _ hi => or_iff_not_imp_right.mpr fun hn => ⟨hi, hn⟩

variable (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
include hr hp

theorem obedient (h : Possible a θ) (τ : Cardinal.{u}) :
    ∃ d : Point θ → Section a, Universal a θ d ∧
      (∀ ⦃x y⦄, x < y → (frame a (belowIdeal a θ)).eventuallyPointwiseLt (d x) (d y)) ∧
      ∀ y, ∀ x ∈ ladder τ y, ∀ i, τ < a i → d x i < d y i := by
  classical
  obtain ⟨f,hf,_⟩ := universal_sequence hr hp h
  let J := belowIdeal a θ
  have step (y : Point θ) (v : ∀ x, x < y → Section a) :
      ∃ g : Section a, (∀ i, f y i ≤ g i) ∧
        (∀ x hx, (frame a J).eventuallyPointwiseLt (v x hx) g) ∧
        ∀ x : ladder τ y, ∀ i, τ < a i → v x.val (ladder_lt x.property) i < g i := by
    obtain ⟨q,hq⟩ := progressive_directed hr hp θ _ (initial_small y)
      (fun x : Iio y => v x.val x.property)
    change Section a at q
    have coord (i) : ∃ b : Point (a i), ∀ x : ladder τ y,
        τ < a i → v x.val (ladder_lt x.property) i < b := by
      by_cases hi : τ < a i
      · obtain ⟨b,hb⟩ := strict_bound (hr i) ((ladder_small y).trans_lt hi)
          (fun x : ladder τ y => v x.val (ladder_lt x.property) i)
        exact ⟨b, fun x _ => hb x⟩
      · exact ⟨q i, fun _ h' => (hi h').elim⟩
    choose b hb using coord
    refine ⟨fun i => max (f y i) (max (q i) (b i)),fun _ => le_max_left _ _,?_,
      fun x i hi => (hb i x hi).trans_le ((le_max_right _ _).trans (le_max_right _ _))⟩
    intro x hx
    apply J.eventually_mono (hq ⟨x,hx⟩)
    intro i hi
    have hlt : v x hx i < q i := lt_of_not_ge hi.2
    have h' := hlt.trans_le ((le_max_left (q i) (b i)).trans (le_max_right (f y i) _))
    exact ⟨h'.le,h'.not_ge⟩
  let d : Point θ → Section a := wellFounded_lt.fix fun y v => (step y v).choose
  have spec (y) : (∀ i, f y i ≤ d y i) ∧
      (∀ x < y, (frame a J).eventuallyPointwiseLt (d x) (d y)) ∧
      ∀ x : ladder τ y, ∀ i, τ < a i → d x.val i < d y i := by
    have he : d y = (step y (fun x _ => d x)).choose := WellFounded.fix_eq _ _ _
    rw [he]
    exact (step y (fun x _ => d x)).choose_spec
  refine ⟨d,fun U hu ht g => ?_,fun {_ y} hxy => (spec y).2.1 _ hxy,
    fun y x hx => (spec y).2.2 ⟨x,hx⟩⟩
  obtain ⟨x,hx⟩ := hf U hu ht g
  exact ⟨x,(frame a U).eventuallyLe_trans hx (U.eventually_of_forall (spec x).1)⟩

/-- Only three initial successor labels can obstruct pointwise ladder bounds. -/
theorem low_labels (θ : Cardinal.{u}) :
    (belowIdeal a θ).Small {i | a i ≤ Order.succ (Order.succ (Order.succ #I)) ∧ a i < θ} := by
  let J := belowIdeal a θ
  have fiber (μ : Cardinal.{u}) : J.Small {i | a i = μ ∧ a i < θ} := by
    by_cases h : ∃ i, a i = μ ∧ a i < θ
    · obtain ⟨i,rfl,hi⟩ := h
      obtain ⟨s⟩ := diagonal_support hr (hr i) (hp i) (belowIdeal a (a i))
      exact J.subset_small (below_mono a (Order.succ_le_of_lt hi) _
        (small_of_local_scale (hr i) (X := {j | a j = a i}) s)) fun _ hj => hj.1
    · exact J.subset_small J.empty_small fun i hi => h ⟨i,hi⟩
  let χ := Order.succ #I
  let σ := Order.succ χ
  apply J.subset_small (J.union_small (fiber (Order.succ σ))
    (J.union_small (fiber σ) (fiber χ)))
  intro i hi
  rcases hi.1.eq_or_lt with h | h
  · exact Or.inl ⟨h,hi.2⟩
  rcases (Order.lt_succ_iff.mp h).eq_or_lt with h' | h'
  · exact Or.inr (Or.inl ⟨h',hi.2⟩)
  exact Or.inr (Or.inr ⟨le_antisymm (Order.lt_succ_iff.mp h') (Order.succ_le_of_lt (hp i)),hi.2⟩)

theorem progressive_generator (h : Possible a θ) : ∃ S, Generates a θ S := by
  classical
  cases finite_or_infinite I with
  | inl hf => exact ⟨_, finite_generator a hr θ⟩
  | inr hinf =>
    let χ := Order.succ #I
    let σ := Order.succ χ
    let τ := Order.succ σ
    let J := belowIdeal a θ
    have hlow := low_labels hr hp θ
    rcases le_or_gt θ τ with hs | hs
    · obtain ⟨i,hi⟩ := h.lower hr
      obtain ⟨s⟩ := diagonal_support hr h.1 ((hp i).trans_le hi) J
      have hf := small_of_local_scale h.1 (X := {i | a i = θ}) s
      refine ⟨{i | a i = θ},fun T => ⟨fun ht => ?_,fun ht => ?_⟩⟩
      · apply J.subset_small hlow
        intro j hj
        have hle := Order.lt_succ_iff.mp
          ((cofBelow_iff a (principal_tcf a hr j) _).mp
            (ht _ (Ideal.excludePoint_isUltrafilterDual j) fun h' => h' hj.1))
        exact ⟨hle.trans hs,lt_of_le_of_ne hle hj.2⟩
      · exact (belowIdeal a _).subset_small
          ((belowIdeal a _).union_small (below_mono a (Order.le_succ _) _ ht) hf)
          fun _ hi => or_iff_not_imp_right.mpr fun hn => ⟨hi,hn⟩
    have hχ : χ.IsRegular := isRegular_succ (aleph0_le_mk I)
    have hσ : σ.IsRegular := isRegular_succ hχ.aleph0_le
    have hτ : τ.IsRegular := isRegular_succ hσ.aleph0_le
    have hcs : χ < σ := Order.lt_succ _
    have hst : σ < τ := Order.lt_succ _
    obtain ⟨d,hd,hm,hl⟩ := obedient hr hp h τ
    obtain ⟨g,hg⟩ := scale_supports hr hp h.1 (hcs.trans (hst.trans hs)) d hm
    let B (x : Point θ) := {i | g i ≤ d x i}
    have mono (x y) (hxy : x ≤ y) : J.Small (B x \ B y : Set I) := by
      rcases hxy.eq_or_lt with rfl | hlt
      · rw [diff_self]
        exact J.empty_small
      exact J.subset_small (hm hlt) fun _ hi hw => hi.2 (hi.1.trans hw.1)
    have obey (δ) : J.Small {i | (∃ x ∈ ladder τ δ, i ∈ B x) ∧ i ∉ B δ} := by
      apply J.subset_small hlow
      rintro i ⟨⟨x,hx,hi⟩,hn⟩
      have he : a i ≤ τ := le_of_not_gt fun hti => hn (hi.trans (hl δ x hx i hti).le)
      exact ⟨he,he.trans_lt hs⟩
    have hi : #I + 1 < χ := by rw [mk_add_one_eq]; exact Order.lt_succ _
    obtain ⟨α,ha⟩ := stabilizes hχ hσ hτ h.1 hi hcs hst hs B mono obey
    obtain ⟨s⟩ := hg α
    refine ⟨B α, generator_of_ultra hr hp (small_of_local_scale h.1 (X := B α) s) ?_⟩
    intro U hu ht hn
    obtain ⟨β,hβ⟩ := hd U hu ht g
    apply hu.not_small_and_compl_small (B β)
    exact ⟨U.subset_small (U.union_small (positive_threshold a hu ht le_rfl _ (ha β)) hn)
      (fun _ hi => or_iff_not_imp_right.mpr fun hn' => ⟨hi,hn'⟩),hβ⟩

end InfinitaryCombinatorics.PCF
