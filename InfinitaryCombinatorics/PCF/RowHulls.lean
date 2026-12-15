import InfinitaryCombinatorics.PCF.RankedLinks

/-!
# Hulls closed under a family of rows

For the two-hull argument of Shelah, Sh:430, Claim 1.1, the family of
unary operations varies with a prefix of a ladder. The seed varies
independently with a second cutoff. We use least hulls so that both
variations preserve increasing unions, including singular-length ones.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set
universe u

variable {X Y : Type u} {κ : Cardinal.{u}} {A B : Set X}
  {S T : Set Y} {h : Y → Y → Y} {f g : X → Y → Y}

/-- Close the seed under the binary table and just the indicated rows. -/
def rowHull (h : Y → Y → Y) (f : X → Y → Y) (A : Set X) (S : Set Y) : Set Y :=
  {x | ∀ U : Set Y, S ⊆ U → (∀ y ∈ U, ∀ z ∈ U, h y z ∈ U) →
    (∀ i ∈ A, ∀ y ∈ U, f i y ∈ U) → x ∈ U}

theorem subset_rowHull (h : Y → Y → Y) (f : X → Y → Y) (A : Set X) (S : Set Y) :
    S ⊆ rowHull h f A S :=
  fun _ hx _ hs _ _ => hs hx

theorem rowHull_pair {y z : Y} (hy : y ∈ rowHull h f A S) (hz : z ∈ rowHull h f A S) :
    h y z ∈ rowHull h f A S :=
  fun U hs hc hr => hc _ (hy U hs hc hr) _ (hz U hs hc hr)

theorem rowHull_row {i : X} {y : Y} (hi : i ∈ A) (hy : y ∈ rowHull h f A S) :
    f i y ∈ rowHull h f A S :=
  fun U hs hc hr => hr _ hi _ (hy U hs hc hr)

theorem rowHull_mono (ha : A ⊆ B) (hs : S ⊆ T) :
    rowHull h f A S ⊆ rowHull h f B T :=
  fun _ hx U ht hc hr => hx U (hs.trans ht) hc (fun i hi => hr i (ha hi))

theorem rowHull_congr (hf : EqOn f g A) : rowHull h f A S = rowHull h g A S := by
  apply Subset.antisymm
  · exact fun _ hx U hs hc hr => hx U hs hc
      (fun i hi y hy => by rw [hf hi]; exact hr i hi y hy)
  exact fun _ hx U hs hc hr => hx U hs hc
    (fun i hi y hy => by rw [← hf hi]; exact hr i hi y hy)

theorem rowHull_size (hκ : ℵ₀ ≤ κ) (ha : #A ≤ κ) (hs : #S ≤ κ) :
    #(rowHull h f A S) ≤ κ := by
  let W (y z : Y) := insert (h y z) (range fun i : A => f i.val y)
  have hw (y z) : #(W y z) ≤ κ :=
    mk_insert_le.trans ((add_le_add (mk_range_le.trans ha)
      (one_lt_aleph0.le.trans hκ)).trans_eq (add_eq_self hκ))
  obtain ⟨H,hH,hsize,hclosed⟩ := small_binary_closure hκ hs W hw
  apply (mk_le_mk_of_subset ?_).trans hsize
  intro x hx
  refine hx H hH (fun y hy z hz => hclosed y hy z hz (mem_insert _ _)) ?_
  exact fun i hi y hy => hclosed y hy y hy (Or.inr ⟨⟨i,hi⟩,rfl⟩)

theorem rowHull_small (hκ : ℵ₀ < κ) (ha : #A < κ) (hs : #S < κ) :
    #(rowHull h f A S) < κ :=
  (rowHull_size (le_max_left ℵ₀ (max #A #S)) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))).trans_lt (max_lt hκ (max_lt ha hs))

section Limits
variable {Z : Type u} [LinearOrder Z] [Nonempty Z]

omit [Nonempty Z] in
theorem rowHull_iUnion {A : Z → Set X} {S : Z → Set Y}
    (ha : Monotone A) (hs : Monotone S) :
    rowHull h f (⋃ i, A i) (⋃ i, S i) = ⋃ i, rowHull h f (A i) (S i) := by
  have hm : Monotone (fun i => rowHull h f (A i) (S i)) :=
    fun _ _ hij => rowHull_mono (ha hij) (hs hij)
  refine Subset.antisymm ?_ (iUnion_subset fun i =>
    rowHull_mono (subset_iUnion A i) (subset_iUnion S i))
  intro x hx
  refine hx _ (iUnion_mono fun i => subset_rowHull h f (A i) (S i)) ?_ ?_
  · intro y hy z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨max i j,rowHull_pair
      (hm (le_max_left i j) hi) (hm (le_max_right i j) hj)⟩
  intro k hk y hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hk
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  exact mem_iUnion.mpr ⟨max i j,rowHull_row
    (ha (le_max_left i j) hi) (hm (le_max_right i j) hj)⟩

theorem rowHull_iUnion_rows {D : Z → Set X} (hd : Monotone D) :
    rowHull h f (⋃ i, D i) S = ⋃ i, rowHull h f (D i) S := by
  simpa only [iUnion_const] using
    (rowHull_iUnion (h := h) (f := f) hd (monotone_const (α := Z) (c := S)))

theorem rowHull_iUnion_seed {D : Z → Set Y} (hd : Monotone D) :
    rowHull h f A (⋃ i, D i) = ⋃ i, rowHull h f A (D i) := by
  simpa only [iUnion_const] using
    (rowHull_iUnion (h := h) (f := f) (monotone_const (α := Z) (c := A)) hd)

end Limits

end InfinitaryCombinatorics.PCF
