import InfinitaryCombinatorics.PCF.Localization
import InfinitaryCombinatorics.PCF.NormalSpectrum
import InfinitaryCombinatorics.PCF.SingularScales

/-!
# Normalizing an original ladder modulo bounded sets

Choose the least true cofinality of an ultrafilter extending the tails.
Its generator, in its original order, has the full length, and the product
on it has this true cofinality for the bounded ideal itself. The threshold
ideal is *contained in* the bounded ideal; equality is neither assumed nor
concluded. In particular a smaller support can realize the same cofinality.

This uses progressive generators, the true-scale test on a prescribed ideal,
and the localization theorem of Abraham–Magidor, *Cardinal Arithmetic*, §6.
No closure or cardinality bound on the entire spectrum is imposed.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section Threshold

variable {I X : Type u} {a : I → Cardinal.{u}} {η σ : Cardinal.{u}}
  {J : Ideal I} {B T : Set I}

/-- A lower bound on every allowed ultrafilter reading is exactly
inclusion of the corresponding lower PCF ideal in the prescribed ideal. -/
theorem below_le_iff_extension_lower (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) :
    (belowIdeal a σ).Le J ↔ ∀ U : Ideal I, U.IsUltrafilterDual → J.Le U →
      ∀ ν, HasTrueCofinality (frame a U) (length ν) → σ ≤ ν := by
  constructor
  · intro h U hu hl ν ht
    obtain ⟨ρ,hρ,hU⟩ := ultra_tcf_indexed hr hu
    obtain rfl := unique_tcf a ht hU
    obtain ⟨G,hG⟩ := progressive_generator hr hp (show Possible a ν from ⟨hρ,U,hu,ht⟩)
    by_contra! hn
    exact ultra_generator hr hp hG hu ht
      (hl _ (h _ (below_mono a (Order.succ_le_of_lt hn) _ hG.small)))
  intro h S hs
  by_contra hn
  obtain ⟨U,hu,hl,he⟩ := (SetIdeal.positive_iff_ultra J {i | S i}).mp hn
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed hr hu
  exact (hu.small_iff_not_eventually S).mp (positive_threshold a hu ht
    (h U hu hl ν ht) S hs) he

/-- The last threshold dominated by a proper ideal is attained by an
ultrafilter extending that ideal. The assertion is about the original
coordinates; it does not replace the original ideal by that ultrafilter. -/
theorem threshold_maximum (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hj : J.IsProper) :
    ∃ η, IsGreatest {σ | (belowIdeal a σ).Le J} η ∧ η.IsRegular ∧
      ∃ U : Ideal I, U.IsUltrafilterDual ∧ J.Le U ∧
        HasTrueCofinality (frame a U) (length η) := by
  let R := {ρ | ∃ U : Ideal I, U.IsUltrafilterDual ∧ J.Le U ∧
    HasTrueCofinality (frame a U) (length ρ)}
  obtain ⟨V,hv,hjv⟩ := exists_ultrafilterDual_ideal_extending J hj
  obtain ⟨ν,_,hν⟩ := ultra_tcf_indexed hr hv
  obtain ⟨η,⟨U,hu,hl,ht⟩,least⟩ := Cardinal.lt_wf.has_min R ⟨ν,V,hv,hjv,hν⟩
  obtain ⟨ρ,hρ,hU⟩ := ultra_tcf_indexed hr hu
  obtain rfl := unique_tcf a ht hU
  refine ⟨η,⟨(below_le_iff_extension_lower hr hp).mpr ?_,?_⟩,hρ,U,hu,hl,ht⟩
  · exact fun W hw hW ξ hξ => le_of_not_gt (least ξ ⟨W,hw,hW,hξ⟩)
  exact fun _ h => (below_le_iff_extension_lower hr hp).mp h U hu hl η ht

/-- Every generator for the last threshold is positive, independently
of the choice of a system of generators. -/
theorem Generates.positive_at_maximum (hg : Generates a η B)
    (hm : IsGreatest {σ | (belowIdeal a σ).Le J} η) :
    ¬ J.Small (· ∈ B) := by
  intro hs
  apply (Order.lt_succ η).not_ge
  apply hm.2
  intro T ht
  have h := (hg {i | T i}).mp ht
  exact J.subset_small (J.union_small (hm.1 _ h) hs) fun _ hi =>
    or_iff_not_imp_right.mpr fun hn => ⟨hi,hn⟩

/-- Even after restricting to any positive part of the generator, the
maximum is unchanged. The upper bound includes all ultrafilters, even
those concentrating on a small support. -/
theorem Generates.max_on_positive (hg : Generates a η B)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hl : (belowIdeal a η).Le J) (hs : T ⊆ B) (ht : ¬ J.Small (· ∈ T)) :
    IsGreatest {ρ | OnSupport a T ρ} η := by
  refine ⟨(support_test hr hp hg).mpr ?_,fun _ h =>
    hg.possible_le hr ((possible_restrict_iff hr B).mpr (OnSupport.mono h hs))⟩
  rw [inter_eq_self_of_subset_left hs]
  exact fun h => ht (hl _ h)

/-- Transport to a new index order while retaining its *given* ideal.
The lower-ideal test is made on the original coordinates. -/
theorem Generates.tcf_on_reindex (hg : Generates a η B)
    (hr : ∀ i, (a i).IsRegular) (e : X → I) (hp : ∀ x, #X < a (e x))
    {K : Ideal X} (hk : K.IsProper) (hl : (belowIdeal a η).Le (K.pushforward e))
    (he : K.Eventually fun x => e x ∈ B) :
    η.IsRegular ∧ HasTrueCofinality (frame (a ∘ e) K) (length η) := by
  apply (hg.comap e hr hp).tcf_of_eventually (fun _ => hr _) hp hk _ he
  intro S hs
  have hm := (below_image_iff (τ := η) e hr hp {x | S x}).mpr hs
  exact K.subset_small (hl _ hm) fun x hx => ⟨x,hx,rfl⟩

end Threshold

section Ladders

variable {I : Type u} [LinearOrder I] {a : I → Cardinal.{u}} {e : I → I}
  {η μ : Cardinal.{u}} {T : Set I}

/-- A cofinal re-enumeration of an actual generator at the largest threshold
below the bounded ideal. The original product need not have a tail scale. -/
structure NormalizedLadder (a : I → Cardinal.{u}) (e : I → I) (η : Cardinal.{u}) : Prop where
  strictMono : StrictMono e
  generator : Generates a η (range e)
  maximum : IsGreatest {σ | (belowIdeal a σ).Le (SetIdeal.ofFilter Filter.atTop)} η

private theorem orderTail_proper (I : Type u) [LinearOrder I] [Nonempty I] :
    (SetIdeal.ofFilter (Filter.atTop : Filter I)).IsProper := by
  rw [← SetIdeal.dual_neBot_iff,SetIdeal.dual_ofFilter]
  infer_instance

/-- All cofinal subsets, taken in the *original* domain, have the
same maximum possible cofinality. -/
theorem NormalizedLadder.max_on [Nonempty I] (h : NormalizedLadder a e η)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (ht : T ⊆ range e) (hc : IsCofinal T) :
    IsGreatest {ρ | OnSupport a T ρ} η := by
  apply h.generator.max_on_positive hr hp h.maximum.1 ht
  intro hs
  obtain ⟨i,hi⟩ := Filter.mem_atTop_sets.mp hs
  obtain ⟨j,hj,hij⟩ := hc i
  exact hi j hij hj

/-- Any full-length subladder inside the chosen support carries the
same true cofinality on its own order tails. It need not be a tail
or a club, and no extension of the bounded ideal is substituted. -/
theorem NormalizedLadder.tcf_on [Nonempty I] [WellFoundedLT I]
    (h : NormalizedLadder a e η) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {d : I → I} (hd : StrictMono d) (hs : range d ⊆ range e) :
    η.IsRegular ∧ HasTrueCofinality
      (frame (a ∘ d) (SetIdeal.ofFilter Filter.atTop)) (length η) := by
  let J := SetIdeal.ofFilter (Filter.atTop : Filter I)
  have hle : J.Le (J.pushforward d) := by
    intro S hS
    obtain ⟨i,hi⟩ := Filter.mem_atTop_sets.mp hS
    exact Filter.mem_atTop_sets.mpr ⟨i,fun j hj => hi _ (hj.trans (hd.id_le j))⟩
  exact h.generator.tcf_on_reindex hr d (fun _ => hp _) (orderTail_proper I)
    (Ideal.le_trans h.maximum.1 hle)
    (J.eventually_of_forall fun x => hs (mem_range_self x))

theorem NormalizedLadder.tcf [Nonempty I] [WellFoundedLT I]
    (h : NormalizedLadder a e η) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    η.IsRegular ∧ HasTrueCofinality
      (frame (a ∘ e) (SetIdeal.ofFilter Filter.atTop)) (length η) :=
  h.tcf_on hr hp h.strictMono Subset.rfl

theorem NormalizedLadder.scale [Nonempty I] [WellFoundedLT I]
    (h : NormalizedLadder a e η) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    Nonempty (TailScale (a ∘ e) (Point η)) := by
  obtain ⟨hη,ht⟩ := h.tcf hr hp
  exact (tailScale_iff_tcf (fun _ => hr _) hη).mpr ht

/-- The universal lower bound on the original ladder is sharp, not
merely a bound after thinning. -/
theorem NormalizedLadder.least [Nonempty I] (h : NormalizedLadder a e η)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    IsLeast {ν | ∃ U : Ideal I, U.IsUltrafilterDual ∧
      (SetIdeal.ofFilter Filter.atTop).Le U ∧ HasTrueCofinality (frame a U) (length ν)} η := by
  obtain ⟨ρ,hm,_,hρ⟩ := threshold_maximum hr hp (orderTail_proper I)
  obtain rfl := h.maximum.unique hm
  refine ⟨hρ,?_⟩
  rintro ν ⟨U,hu,hl,ht⟩
  exact (below_le_iff_extension_lower hr hp).mp h.maximum.1 U hu hl ν ht

/-- If the original ladder tends to a singular limit, the normalized
true length is strictly larger than that limit. -/
theorem NormalizedLadder.above [Nonempty I] (h : NormalizedLadder a e η)
    (ha : Factors a μ) (hp : ∀ i, #I < a i) : μ < η := by
  obtain ⟨U,hu,hl,ht⟩ := (h.least ha.regular hp).1
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ha.tail_lower ((hp i).trans (ha.below i)) hu.isProper
    (fun j => hl _ (tail_eventually_iff.mpr ⟨j,fun _ hk => hk⟩)) ht

/-- Any nonempty regular well-order (including the natural numbers)
can be used to enumerate the full generator without changing order type. -/
theorem normalize_ladder [Nonempty I] [WellFoundedLT I] [IsRegularCardinalOrder I]
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    ∃ (η : Cardinal.{u}) (e : I → I), NormalizedLadder a e η := by
  obtain ⟨η,hm,hη,U,hu,_,ht⟩ := threshold_maximum hr hp (orderTail_proper I)
  obtain ⟨B,hB⟩ := progressive_generator hr hp (show Possible a η from ⟨hη,U,hu,ht⟩)
  have hc : IsCofinal B := by
    intro i
    by_contra! hn
    exact hB.positive_at_maximum hm
      (Filter.mem_atTop_sets.mpr ⟨i,fun j hij hj => (hn j hj).not_ge hij⟩)
  obtain ⟨hmono,he⟩ := (Order.enum_eq_iff (hs := hc)).mp rfl
  exact ⟨η,_,hmono,he.symm ▸ hB,hm⟩

end Ladders

section Original

variable {X : Type u} {b : X → Cardinal.{u}} {θ L : Cardinal.{u}}

/-- Specialization to an arbitrary regular cardinal, in its given universe. -/
theorem normalize_point_ladder {a : Point θ → Cardinal.{u}} (hθ : θ.IsRegular)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, θ < a i) :
    ∃ (η : Cardinal.{u}) (e : Point θ → Point θ), NormalizedLadder a e η := by
  have : Nonempty (Point θ) := point_nonempty hθ
  have : IsRegularCardinalOrder (Point θ) := ⟨by
    simp only [Point,Ordinal.type_toType,Ordinal.cof_toType,hθ.cof_ord,le_refl]⟩
  exact normalize_ladder hr fun i => (mk_ord_toType θ).trans_lt (hp i)

/-- On a prescribed set of original labels, a high true cofinality
modulo bounded sets on some increasing ladder is equivalent to a
uniform lower bound on all tail ultrafilters on some such ladder.
In the reverse implication one may have to thin the latter ladder.
Its order type and the allowed set of indices do not change. -/
theorem original_high_ladder_iff [Preorder X] {S : Set X}
    (hθ : θ.IsRegular) (hr : ∀ x ∈ S, (b x).IsRegular)
    (hp : ∀ x ∈ S, θ < b x) :
    (∃ d : Point θ → X, StrictMono d ∧ range d ⊆ S ∧
      ∃ η, L ≤ η ∧ η.IsRegular ∧ HasTrueCofinality
        (frame (b ∘ d) (SetIdeal.ofFilter Filter.atTop)) (length η)) ↔
    ∃ d : Point θ → X, StrictMono d ∧ range d ⊆ S ∧
      ∀ U : Ideal (Point θ), U.IsUltrafilterDual → (SetIdeal.ofFilter Filter.atTop).Le U →
        ∀ ν, HasTrueCofinality (frame (b ∘ d) U) (length ν) → L ≤ ν := by
  have : Nonempty (Point θ) := point_nonempty hθ
  constructor
  · rintro ⟨d,hd,hs,η,hl,hη,ht⟩
    obtain ⟨s⟩ := strict_scale_of_tcf (a := b ∘ d)
      (fun i => hr _ (hs (mem_range_self i))) ht hη
    refine ⟨d,hd,hs,fun U hu he ν hν => ?_⟩
    exact hl.trans_eq (unique_tcf _ (tcf_of_scale _ hη
      ((s.withLargerIdeal U he).toScale hu.isProper)) hν)
  rintro ⟨d,hd,hs,hall⟩
  have reg (i) : ((b ∘ d) i).IsRegular := hr _ (hs (mem_range_self i))
  have prog (i) : θ < (b ∘ d) i := hp _ (hs (mem_range_self i))
  have prog' (i) := (mk_ord_toType θ).trans_lt (prog i)
  obtain ⟨η,e,h⟩ := normalize_point_ladder hθ reg prog
  obtain ⟨U,hu,hl,ht⟩ := (h.least reg prog').1
  exact ⟨d ∘ e,hd.comp h.strictMono,by rintro _ ⟨i,rfl⟩; exact hs (mem_range_self (e i)),
    η,hall U hu hl η ht,h.tcf reg prog'⟩

end Original

section Blocks

variable {A I : Type u} {c : A → Cardinal.{u}} {θ η μ : Cardinal.{u}}

/-- Separate bounded witnesses by a strictly increasing sequence of cuts.
At each stage we bound *only* the earlier cuts and their endpoints. -/
theorem separate_bounded_blocks (hθ : θ.IsRegular)
    (P : Set (Point θ) → Prop)
    (h : ∀ i, ∃ T ⊆ Ici i, #T < θ ∧ P T) :
    ∃ (m : Point θ → Point θ) (T : Point θ → Set (Point θ)),
      StrictMono m ∧ (∀ i, T i ⊆ Ici (m i) ∧ P (T i)) ∧
      ∀ ⦃i j⦄, i < j → T i ⊆ Iio (m j) := by
  choose T ht hs hw using h
  choose stop hstop using fun i => strict_bound hθ (hs i) (Subtype.val : T i → Point θ)
  have step (i : Point θ) (v : ∀ j, j < i → Point θ) :
      ∃ x : Point θ, ∀ j (hj : j < i), max (v j hj) (stop (v j hj)) < x := by
    obtain ⟨x,hx⟩ := strict_bound hθ (initial_small i)
      (fun j : Iio i => max (v j.val j.property) (stop (v j.val j.property)))
    exact ⟨x,fun j hj => hx ⟨j,hj⟩⟩
  let m : Point θ → Point θ := WellFounded.fix wellFounded_lt (fun i v => (step i v).choose)
  have rule (j) : ∀ i < j, max (m i) (stop (m i)) < m j := by
    have eq : m j = (step j (fun i _ => m i)).choose := WellFounded.fix_eq _ _ _
    rw [eq]
    exact (step j (fun i _ => m i)).choose_spec
  refine ⟨m,T ∘ m,fun {_ j} hij => (max_lt_iff.mp (rule j _ hij)).1,
    fun i => ⟨ht _,hw _⟩,?_⟩
  intro i j hij x hx
  exact (hstop (m i) ⟨x,hx⟩).trans (max_lt_iff.mp (rule j i hij)).2

/-- For a ladder of labels from a progressive family, the same maximum
is realized on a small set of original indices in every cofinal part.
The small set is not asserted to have a tail scale. -/
theorem NormalizedLadder.localize [LinearOrder I] [Nonempty I]
    {a : I → Cardinal.{u}} {e : I → I} {T : Set I} (h : NormalizedLadder a e η)
    (hr : ∀ x, (c x).IsRegular) (hp : ∀ x, #A < c x)
    (ha : ∀ i, Possible c (a i)) (hi : ∀ i, #I < a i)
    (ht : T ⊆ range e) (hc : IsCofinal T) :
    Possible c η ∧ ∃ W ⊆ T, #W ≤ #A ∧ IsGreatest {ρ | OnSupport a W ρ} η := by
  have hm := h.max_on (fun i => (ha i).1) hi ht hc
  have hη : OnSupport a T η := hm.1
  have hs := hη.localize hr hp ha (fun i _ => (mk_set_le _).trans_lt (hi i))
  refine ⟨hs.possible hr hp ha,?_⟩
  obtain ⟨W,hw,hw',hW⟩ := hs
  exact ⟨W,hw,hw',hW,fun _ h' => hm.2 (OnSupport.mono h' hw)⟩

/-- A cofinal sequence with a true length above its limit cannot realize
that length on a finite subproduct. -/
theorem Factors.infinite_support [LinearOrder I] {a : I → Cardinal.{u}}
    (ha : Factors a μ) (hη : μ < η) {T : Set I} (ht : OnSupport a T η) :
    T.Infinite := by
  intro hf
  have : Finite T := finite_coe_iff.mpr hf
  obtain ⟨i,hi⟩ := (finite_possible_iff _ (fun i : T => ha.regular i.val) η).mp
    ((possible_restrict_iff ha.regular T).mpr ht)
  exact ((ha.below i.val).trans hη).ne hi

/-- A single normalized ladder gives θ successive small blocks, all
realizing the same maximum. Every strict initial segment of the blocks
is bounded, as witnessed by the next cut. The whole family is not
claimed to be bounded. Neither progressivity of pcf(c) nor a bound
on the size of pcf(c) is needed. -/
theorem NormalizedLadder.blocks {a : Point θ → Cardinal.{u}} {e : Point θ → Point θ}
    (h : NormalizedLadder a e η) (hθ : θ.IsRegular) (hA : #A < θ)
    (hr : ∀ x, (c x).IsRegular) (hp : ∀ x, #A < c x)
    (ha : ∀ i, Possible c (a i)) (hi : ∀ i, θ < a i) (hf : Factors a μ) :
    Possible c η ∧ ∃ (m : Point θ → Point θ) (T : Point θ → Set (Point θ)),
      StrictMono m ∧
      (∀ i, T i ⊆ Ici (m i) ∧ T i ⊆ range e ∧ (T i).Infinite ∧ #(T i) ≤ #A ∧
        IsGreatest {ρ | OnSupport a (T i) ρ} η) ∧
      ∀ ⦃i j⦄, i < j → T i ⊆ Iio (m j) := by
  have : Nonempty (Point θ) := point_nonempty hθ
  have hi' (i) := (mk_ord_toType θ).trans_lt (hi i)
  have hη := h.above hf hi'
  have hc := isCofinal_range_of_strictMono h.strictMono
  refine ⟨(h.localize hr hp ha hi' Subset.rfl hc).1,?_⟩
  apply separate_bounded_blocks hθ
    (fun W => W ⊆ range e ∧ W.Infinite ∧ #W ≤ #A ∧ IsGreatest {ρ | OnSupport a W ρ} η)
  intro i
  have hci : IsCofinal (range e ∩ Ici i) := by
    intro j
    obtain ⟨z,hz,hz'⟩ := hc (max i j)
    exact ⟨z,⟨hz,(le_max_left _ _).trans hz'⟩,(le_max_right _ _).trans hz'⟩
  obtain ⟨T,ht,hs,hm⟩ := (h.localize hr hp ha hi' inter_subset_left hci).2
  exact ⟨T,ht.trans inter_subset_right,hs.trans_lt hA,ht.trans inter_subset_left,
    hf.infinite_support hη hm.1,hs,hm⟩

end Blocks

end InfinitaryCombinatorics.PCF
