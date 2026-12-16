import InfinitaryCombinatorics.Forcing.CohenLabels
import InfinitaryCombinatorics.MAD.CohenObstruction

/-!
# The Cohen trace test

Brendle–Yatabe (2005), Theorem 2.4.8(i)–(v), after Hrušák and
Kurilić. In fact admissibility suffices in the proof. Every restricted
domain below is an actual subtype of the tree and its inverse images
are pushed back to the original tree before testing meagreness.
-/

namespace InfinitaryCombinatorics.Forcing.Cohen

open Set SetIdeal MADTheory

variable {J : SetIdeal ℕ} {W : Set (List Bool)}

theorem resistant_iff_denseHit : Resistant J ℕ ↔ DenseHit J := by
  refine ⟨fun h => ?_,fun h => resistant_of_denseHit h ℕ⟩
  by_contra bad
  obtain ⟨k,_,grow,small⟩ := labels_of_not_denseHit bad
  obtain ⟨v,hv,miss⟩ := destroy_of_labels grow small
  exact top_ne_bot (h v ⊤ (infiniteValue_iff.mpr hv).ge (fun a ha => (miss a ha).ge))

theorem resistant_iff_products : Resistant J ℕ ↔ ∀ I : Type, Resistant J I :=
  ⟨fun h => resistant_of_denseHit (resistant_iff_denseHit.mp h),fun h => h ℕ⟩

/-- A bad map on one positive domain defeats the local hit test.
On a good cone every further cone carries infinitely many labels.
For each old small set, each such cone has a subcone missing it. -/
theorem not_denseHit_of_domain (hj : Admissible J) (pos : Positive trace W)
    (f : W → ℕ) (hf : ∀ a : Set ℕ, J.Small (· ∈ a) →
      trace.Small (· ∈ (Subtype.val '' (f ⁻¹' a : Set W)))) : ¬ DenseHit J := by
  obtain ⟨s,live⟩ := positive_cone pos
  let Y (t : List Bool) := {n : ℕ | ∃ u : W, t <:+ u.val ∧ f u = n}
  have sub {t r} (l : t <:+ r) : Y r ⊆ Y t := by
    rintro n ⟨u,h,e⟩
    exact ⟨u,l.trans h,e⟩
  have avoid (a : Set ℕ) (ha : J.Small (· ∈ a)) (t : List Bool) :
      ∃ r, t <:+ r ∧ Disjoint (Y r) a := by
    obtain ⟨r,l,hr⟩ := trace_avoiding.mp (hf a ha) t
    refine ⟨r,l,disjoint_left.mpr ?_⟩
    rintro _ ⟨u,h,rfl⟩ m
    exact hr u.val h ⟨u,m,rfl⟩
  let R := Y '' {t | s <:+ t}
  have ne : R.Nonempty := ⟨Y s,s,List.suffix_refl _,rfl⟩
  have count : R.Countable := (to_countable _).image Y
  have inf : ∀ y ∈ R, y.Infinite := by
    rintro _ ⟨t,l,rfl⟩ fin
    obtain ⟨r,h,dis⟩ := avoid _ (hj.finite_small fin) t
    obtain ⟨u,r₁,hu⟩ := live r ((show s <:+ t from l).trans h)
    have mem : f ⟨u,hu⟩ ∈ Y r := ⟨⟨u,hu⟩,r₁,rfl⟩
    exact disjoint_left.mp dis mem (sub h mem)
  intro h
  obtain ⟨a,ha,_,⟨t,l,rfl⟩,hit⟩ := h R ne count inf
  obtain ⟨r,m,dis⟩ := avoid a ha t
  exact hit (Y r) ⟨r,(show s <:+ t from l).trans m,rfl⟩ (sub m)
    (finite_empty.subset fun _ hn => disjoint_left.mp dis hn.1 hn.2)

theorem trace_iff_domain (hj : Admissible J) (hW : Positive trace W) :
    Katetov J trace ↔ ∃ f : W → ℕ, ∀ a : Set ℕ, J.Small (· ∈ a) →
      trace.Small (· ∈ (Subtype.val '' (f ⁻¹' a : Set W))) := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun w => f w.val,fun a ha => trace.subset_small (hf a ha) ?_⟩
    rintro _ ⟨w,h,rfl⟩
    exact h
  rintro ⟨f,hf⟩
  obtain ⟨g,_,_,hg⟩ := labels_of_not_denseHit (not_denseHit_of_domain hj hW f hf)
  exact ⟨g,hg⟩

theorem resistant_iff_no_trace (hj : Admissible J) :
    Resistant J ℕ ↔ ¬ Katetov J trace := by
  rw [resistant_iff_denseHit]
  constructor
  · intro h red
    obtain ⟨f,hf⟩ := (trace_iff_domain (W := univ) hj trace_admissible.1).mp red
    exact not_denseHit_of_domain (W := univ) hj trace_admissible.1 f hf h
  intro h
  by_contra bad
  obtain ⟨g,_,_,hg⟩ := labels_of_not_denseHit bad
  exact h ⟨g,hg⟩

theorem trace_iff_injective (hj : Admissible J) :
    Katetov J trace ↔ ∃ f : List Bool → ℕ, Function.Injective f ∧
      (∀ s, s.length ≤ f s) ∧ KatetovMap J trace f := by
  refine ⟨fun h => labels_of_not_denseHit ?_,fun ⟨f,_,_,hf⟩ => ⟨f,hf⟩⟩
  exact fun u => (resistant_iff_no_trace hj).mp (resistant_iff_denseHit.mpr u) h

theorem trace_iff_katetovBlass (hj : Admissible J) :
    Katetov J trace ↔ KatetovBlass J trace := by
  refine ⟨fun h => ?_,fun h => h.katetov⟩
  obtain ⟨f,inj,_,hf⟩ := (trace_iff_injective hj).mp h
  exact ⟨f,fun _ h => h.preimage inj.injOn,hf⟩

theorem trace_iff_injective_domain (hj : Admissible J) (hW : Positive trace W) :
    Katetov J trace ↔ ∃ f : W → ℕ, Function.Injective f ∧
      ∀ a : Set ℕ, J.Small (· ∈ a) → trace.Small (· ∈ (Subtype.val '' (f ⁻¹' a : Set W))) := by
  constructor
  · intro h
    obtain ⟨f,inj,_,hf⟩ := (trace_iff_injective hj).mp h
    refine ⟨f ∘ Subtype.val,inj.comp Subtype.val_injective,
      fun a ha => trace.subset_small (hf a ha) ?_⟩
    rintro _ ⟨w,l,rfl⟩
    exact l
  exact fun ⟨f,_,hf⟩ => (trace_iff_domain hj hW).mpr ⟨f,hf⟩

theorem resistant_iff_positive (hj : Admissible J) :
    Resistant J ℕ ↔ ∀ W : Set (List Bool), Positive trace W → ∀ f : W → ℕ,
      ∃ a : Set ℕ, J.Small (· ∈ a) ∧ Positive trace (Subtype.val '' (f ⁻¹' a : Set W)) := by
  rw [resistant_iff_no_trace hj]
  constructor
  · intro h W hW f
    by_contra! miss
    exact h ((trace_iff_domain hj hW).mpr ⟨f,fun a ha => of_not_not (miss a ha)⟩)
  intro h red
  obtain ⟨f,hf⟩ := (trace_iff_domain (J := J) (W := univ) hj trace_admissible.1).mp red
  obtain ⟨a,ha,pos⟩ := h univ trace_admissible.1 f
  exact pos (hf a ha)

theorem resistant_iff_positive_injective (hj : Admissible J) :
    Resistant J ℕ ↔ ∀ W : Set (List Bool), Positive trace W → ∀ f : W → ℕ,
      Function.Injective f →
      ∃ a : Set ℕ, J.Small (· ∈ a) ∧ Positive trace (Subtype.val '' (f ⁻¹' a : Set W)) := by
  refine ⟨fun h W hW f _ => (resistant_iff_positive hj).mp h W hW f, ?_⟩
  intro h
  apply (resistant_iff_no_trace hj).mpr
  intro red
  obtain ⟨f,hi,hf⟩ := (trace_iff_injective_domain (W := univ) hj trace_admissible.1).mp red
  obtain ⟨a,ha,pos⟩ := h univ trace_admissible.1 f hi
  exact pos (hf a ha)

theorem resistant_iff_injective (hj : Admissible J) :
    Resistant J ℕ ↔ ∀ f : List Bool → ℕ, Function.Injective f →
      ∃ a : Set ℕ, J.Small (· ∈ a) ∧ Positive trace (f ⁻¹' a) := by
  rw [resistant_iff_no_trace hj]
  constructor
  · intro h f _
    by_contra! miss
    exact h ⟨f,fun a ha => of_not_not (miss a ha)⟩
  intro h red
  obtain ⟨f,hi,_,hf⟩ := (trace_iff_injective hj).mp red
  obtain ⟨a,ha,pos⟩ := h f hi
  exact pos (hf a ha)

theorem indestructible_iff_no_trace {A : Set (Set ℕ)} (ha : MAD A) :
    CohenIndestructible A ↔ ¬ Katetov (generatedIdeal A) trace := by
  rw [← resistant_iff_no_trace (generated_admissible ha.1),cohen_indestructible_iff_local]
  constructor
  · rintro ⟨_,h⟩ v p inf miss
    exact h p v inf (fun a mem => miss a (inIdeal_of_mem mem))
  exact fun h => ⟨ha,fun p v inf miss => h v p inf (fun _ small => finiteOn_ideal small miss)⟩

end InfinitaryCombinatorics.Forcing.Cohen
