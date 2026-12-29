import InfinitaryCombinatorics.PCF.ContinuousCuts
import InfinitaryCombinatorics.PCF.SigmaComplete
import InfinitaryCombinatorics.PCF.TransitiveGenerators

/-!
# Reading continuous cuts on supports with bounded spectrum

Choose one scale for each label up to κ and bound the resulting operations
before seeing the cut. After the cut is given, shrink each generator to the
coordinates where its scale reads the cut exactly. These sets are still
generators, so the finite cover theorem applies to them directly.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {κ : Cardinal.{u}}

/-- One scale reads the cut on a generator for its label. Discarding
the exceptional coordinates preserves the generator property. -/
private theorem read_on_generator {τ : Cardinal.{u}} {A : Set I}
    (size : #I ≤ ℵ₀) (hr : ∀ i, (a i).IsRegular) (big : ∀ i, ℵ₁ < a i)
    (ht : Possible a τ) (hg : Generates a τ A) :
    ∃ (V : Set (Section a)) (F : Section a → Section a), #V ≤ τ ∧
      ∀ (r : Point (ℵ₁ : Cardinal.{u}) → Section a) (c : Section a),
        (∀ i, ContinuousCut (fun t => r t i) (c i)) →
        (∀ t i, F (r t) i < c i) →
        ∃ G, Generates a τ G ∧ ∃ w ∈ V, ∀ i ∈ G, w i = c i := by
  have hi := size.trans_lt aleph0_lt_aleph_one
  obtain ⟨j,hj⟩ := ht.lower hr
  obtain ⟨sc⟩ := (carries_iff hr (fun i => hi.trans (big i)) ht.1 A).mpr hg.small
  obtain ⟨e,F,read⟩ := read_continuous_cut isRegular_aleph_one hi ht.1
    ((big j).trans_le hj) sc
  refine ⟨range e,F,mk_range_le.trans (mk_ord_toType τ).le,?_⟩
  intro r c cut closed
  obtain ⟨t₀⟩ : Nonempty (Point (ℵ₁ : Cardinal.{u})) := point_nonempty isRegular_aleph_one
  obtain ⟨z,hz⟩ := read r c cut ⟨t₀,fun t _ => closed t⟩
  refine ⟨{i ∈ A | e z i = c i},hg.replace ?_ ?_,e z,mem_range_self z,fun _ h => h.2⟩
  · exact (belowIdeal a τ).subset_small hz fun _ h => ⟨fun h' => h.2 ⟨h.1,h'⟩,h.1⟩
  · exact (belowIdeal a _).subset_small hg.small fun _ h => h.1

/-- A countable bounded part of the spectrum admits one family of at most
κ sections and a single closure operation. The choice of support comes
after the cut, and only its own spectrum has to be bounded by κ. -/
theorem countable_cut_reading (hk : ℵ₁ ≤ κ) (size : #I ≤ ℵ₀)
    (hr : ∀ i, (a i).IsRegular) (big : ∀ i, ℵ₁ < a i)
    (few : {τ | Possible a τ ∧ τ ≤ κ}.Countable) :
    ∃ (V : Set (Section a)) (F : Section a → Section a), #V ≤ κ ∧
      ∀ (r : Point (ℵ₁ : Cardinal.{u}) → Section a) (c : Section a),
        (∀ i, ContinuousCut (fun t => r t i) (c i)) →
        (∀ t i, F (r t) i < c i) →
        ∀ S : Set I, (∀ τ, OnSupport a S τ → τ ≤ κ) →
          ∃ W ⊆ V, W.Finite ∧ ∀ i ∈ S, ∃ w ∈ W, w i = c i := by
  classical
  rcases isEmpty_or_nonempty I with hem | hne
  · exact ⟨∅,id,by simp,fun _ _ _ _ _ _ =>
      ⟨∅,Subset.rfl,finite_empty,fun i => (hem.false i).elim⟩⟩
  have hp (i) := size.trans_lt (aleph0_lt_aleph_one.trans (big i))
  obtain ⟨k,B,spec,gen⟩ := progressive_enumeration hr hp
  -- Index the small labels by representatives in the original universe.
  have sub : {τ | Possible a τ ∧ τ ≤ κ} ⊆ range k := fun τ h => (spec τ).mp h.1
  obtain ⟨X,eq,inj⟩ := exists_image_eq_injOn_of_subset_range sub
  have num : #X ≤ ℵ₀ :=
    (countable_of_injective_of_countable_image inj (by rw [eq]; exact few)).le_aleph0
  have label (x : X) : Possible a (k x.val) ∧ k x.val ≤ κ := by
    have h := mem_image_of_mem k x.property
    rw [eq] at h
    exact h
  choose V op card read using fun x : X =>
    read_on_generator size hr big (label x).1 (gen x.val).1
  choose F dominates using fun v : Section a =>
    section_bound hr (fun i => num.trans_lt (aleph0_lt_aleph_one.trans (big i)))
      (fun x => op x v)
  have inf := aleph0_lt_aleph_one.le.trans hk
  refine ⟨⋃ x, V x,F,union_size inf (num.trans inf) (fun x => (card x).trans (label x).2),?_⟩
  intro r c cut closed S bound
  -- Larger labels retain their original generators. They cannot occur in
  -- a finite cover selected from the spectrum of S.
  have shrink (y : Set I) : ∃ G, Generates a (k y) G ∧
      (k y ≤ κ → ∃ w ∈ ⋃ x, V x, ∀ i ∈ G, w i = c i) := by
    by_cases le : k y ≤ κ
    · have hy : k y ∈ k '' X := by
        rw [eq]
        exact ⟨(spec _).mpr (mem_range_self y),le⟩
      obtain ⟨x,hx,he⟩ := hy
      obtain ⟨G,hG,w,hw,agree⟩ := read ⟨x,hx⟩ r c cut
        (fun t i => (dominates (r t) ⟨x,hx⟩ i).trans (closed t i))
      refine ⟨G,?_,fun _ => ⟨w,mem_iUnion.mpr ⟨⟨x,hx⟩,hw⟩,agree⟩⟩
      rw [← he]
      exact hG
    · exact ⟨B y,(gen y).1,fun h => (le h).elim⟩
  choose G generates reads using shrink
  obtain ⟨A,labels,cover⟩ := finite_cover (B := G) hr hp (fun τ => (spec τ).mp) generates S
  choose w hw agree using fun x : ↥A => reads x.val (bound _ (labels _ x.property))
  refine ⟨range w,range_subset_iff.mpr hw,(by simpa only [image_univ] using
    ((Set.finite_univ (α := ↥A)).image w)),fun i hi => ?_⟩
  obtain ⟨x,hx,hit⟩ := mem_iUnion₂.mp (cover hi)
  exact ⟨w ⟨x,hx⟩,mem_range_self _,agree ⟨x,hx⟩ i hit⟩

end InfinitaryCombinatorics.PCF
