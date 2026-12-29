import InfinitaryCombinatorics.PCF.RowCofinality

/-!
# Countable tables along a sequence of refinements

Within one family of cells, the union of the small cells has size at
most ℵ₁. Its countable subsets therefore have a cofinal family of size
at most ℵ₁. We keep the infinite rows and combine all these choices
before any countable set is specified.
-/

namespace InfinitaryCombinatorics.PCF
open Set Cardinal
universe u

private theorem table_of_cells {X : Type u} {Q : Set (Set X)} (width : #Q ≤ ℵ₁) :
    ∃ B : Set (Set X), #B ≤ ℵ₁ ∧ (∀ t ∈ B, #t = ℵ₀) ∧
      ∀ d : Set X, #d = ℵ₀ → (∀ x ∈ d, ∃ Z ∈ Q, #Z ≤ ℵ₁ ∧ x ∈ Z) →
        ∃ t ∈ B, d ⊆ t := by
  let C := {Z ∈ Q | #Z ≤ ℵ₁}
  let A := ⋃ Z : C, Z.val
  have size : #C ≤ ℵ₁ := (mk_le_mk_of_subset (sep_subset _ _)).trans width
  have small : #A ≤ ℵ₁ := union_size aleph0_lt_aleph_one.le size (fun Z => Z.property.2)
  obtain ⟨B,sub,num,cover⟩ := small_countable_rows small
  refine ⟨{t ∈ B | #t = ℵ₀},(mk_le_mk_of_subset (sep_subset _ _)).trans num,
    fun _ ht => ht.2,fun d hd hit => ?_⟩
  have inside : d ⊆ A := by
    intro x hx
    obtain ⟨Z,hZ,sz,hxZ⟩ := hit x hx
    exact mem_iUnion.mpr ⟨⟨Z,hZ,sz⟩,hxZ⟩
  obtain ⟨t,ht,inc⟩ := cover d ⟨le_aleph0_iff_set_countable.mp hd.le,inside⟩
  have eq : #t = ℵ₀ := le_antisymm (sub ht).1.le_aleph0 (hd.ge.trans (mk_le_mk_of_subset inc))
  exact ⟨t,⟨ht,eq⟩,inc⟩

/-- One family of countably infinite sets works simultaneously for all
layers and all their families of cells. -/
theorem tables_of_layers {X : Type u} {κ : Cardinal.{u}} (hk : ℵ₁ ≤ κ)
    (L : ℕ → Set (Set (Set X))) (num : ∀ n, #(L n) ≤ κ)
    (width : ∀ n, ∀ Q ∈ L n, #Q ≤ ℵ₁) :
    ∃ F : Set (Set X), #F ≤ κ ∧ (∀ t ∈ F, #t = ℵ₀) ∧
      ∀ n, ∀ Q ∈ L n, ∀ d : Set X, #d = ℵ₀ →
        (∀ x ∈ d, ∃ Z ∈ Q, #Z ≤ ℵ₁ ∧ x ∈ Z) → ∃ t ∈ F, d ⊆ t := by
  have inf := aleph0_lt_aleph_one.le.trans hk
  let A := ⋃ R : range L, R.val
  have size : #A ≤ κ := by
    apply union_size inf ((countable_range L).le_aleph0.trans inf)
    rintro ⟨_,n,rfl⟩
    exact num n
  have small (Q : A) : #Q.val ≤ ℵ₁ := by
    obtain ⟨⟨_,n,rfl⟩,hq⟩ := mem_iUnion.mp Q.property
    exact width n Q.val hq
  choose B bound card cover using fun Q : A => table_of_cells (small Q)
  refine ⟨⋃ Q, B Q,union_size inf size (fun Q => (bound Q).trans hk),?_,?_⟩
  · intro t ht
    obtain ⟨Q,hQ⟩ := mem_iUnion.mp ht
    exact card Q t hQ
  intro n Q hQ d hd hit
  let q : A := ⟨Q,mem_iUnion.mpr ⟨⟨L n,mem_range_self n⟩,hQ⟩⟩
  obtain ⟨t,ht,inc⟩ := cover q d hd hit
  exact ⟨t,mem_iUnion.mpr ⟨q,ht⟩,inc⟩

/-- Each row reaches a small cell by the stage at which its cardinality
is least. Some single stage must work for uncountably many rows. -/
theorem uncountable_small_stage {Y X : Type u} (many : ¬ (univ : Set Y).Countable)
    (e : ℕ → Y → Set X)
    (shrink : ∀ n i, ℵ₁ < #(e n i) → #(e (n+1) i) < #(e n i)) :
    ∃ n, ¬ {i | #(e n i) ≤ ℵ₁}.Countable := by
  by_contra! small
  apply many
  apply (countable_iUnion small).mono
  intro i _
  let a (n : ℕ) := #(e n i)
  obtain ⟨_,⟨n,rfl⟩,least⟩ := Cardinal.lt_wf.has_min (range a) (range_nonempty a)
  exact mem_iUnion.mpr ⟨n,le_of_not_gt fun big => least _ (mem_range_self (n+1)) (shrink n i big)⟩

end InfinitaryCombinatorics.PCF
