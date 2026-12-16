import InfinitaryCombinatorics.Forcing.HappyCriterion

/-!
# Heredity of Mathias genericity detects Ramsey ultrafilters

A Boolean version of Mathias, *Happy families* (1977), Theorem 2.10 and
Theorem 9.31(iii). The converse works in **any** complete Boolean algebra
on a nonzero piece. Instead of importing a forcing theorem for Ramsey's
theorem, use the last occurrences of each fibre of a ground function.

The quantifiers range over names for subsets of the naturals, not over
subsets belonging to a given old family. No coded transitive models.
-/
namespace InfinitaryCombinatorics.Forcing.HappyMathias

open Set SetIdeal

variable {J : SetIdeal ℕ} {B : Type} [CompleteBooleanAlgebra B] {x : ℕ → B} {b : B}

theorem extend_finset (hj : J.Admissible) (p : Condition J) (s : Finset ℕ)
    (sub : (s : Set ℕ) ⊆ p.val.pool) :
    ∃ q ≤ p, q.val.stem = p.val.stem ∪ s := by
  have hp := p.property.after hj s
  let q : Condition J :=
    ⟨⟨p.val.stem ∪ s,after p.val.pool s,hp.infinite hj,by
      intro i hi j hj'
      exact (Finset.mem_union.mp hi).elim
        (fun m => p.val.later i m j hj'.1) (fun m => hj'.2 i m)⟩,hp⟩
  exact ⟨q,⟨Finset.subset_union_left,fun _ a => a.1,
    fun _ h hn => sub ((Finset.mem_union.mp h).resolve_left hn)⟩,rfl⟩

/-- Take exactly the last member of the given name from each fibre
on which it has a nonempty finite trace. -/
noncomputable def lastHits (x : ℕ → B) (f : ℕ → ℕ) (i : ℕ) : B :=
  x i ⊓ ⨅ j > i, ⨅ _ : f j = f i, (x j)ᶜ

theorem lastHits_subset (x : ℕ → B) (f : ℕ → ℕ) (b : B) :
    b ≤ subsetValue (lastHits x f) x :=
  le_subsetValue.mpr fun _ => inf_le_right.trans inf_le_left

theorem lastHits_disjoint (x : ℕ → B) {f : ℕ → ℕ} {i j : ℕ}
    (hne : i ≠ j) (he : f i = f j) :
    Disjoint (lastHits x f i) (lastHits x f j) := by
  have step {i j : ℕ} (l : i < j) (e : f j = f i) :
      Disjoint (lastHits x f i) (lastHits x f j) := by
    have hl : lastHits x f i ≤ (x j)ᶜ :=
      inf_le_right.trans ((iInf_le _ j).trans ((iInf_le _ l).trans (iInf_le _ e)))
    exact (le_compl_iff_disjoint_right.mp hl).mono_right inf_le_left
  rcases lt_or_gt_of_ne hne with h|h
  · exact step h he.symm
  exact (step h he).symm

theorem lastHits_infinite {f : ℕ → ℕ} (hi : b ≤ infiniteValue x)
    (hfin : ∀ m, b ≤ finiteOn x {j | f j = m}) :
    b ≤ infiniteValue (lastHits x f) := by
  refine le_iInf fun k => refine_le fun c hc cb => ?_
  have h : c ⊓ (⨆ j ≥ k, x j) ≠ ⊥ := by
    rwa [inf_eq_left.mpr (cb.trans (hi.trans (iInf_le _ k)))]
  obtain ⟨n,hn⟩ := positive_inf_join h
  obtain ⟨nk,hp⟩ := positive_inf_join hn
  have h' : c ⊓ x n ⊓ finiteOn x {j | f j = f n} ≠ ⊥ := by
    rwa [inf_eq_left.mpr (inf_le_left.trans (cb.trans (hfin _)))]
  obtain ⟨m,hm⟩ := positive_inf_join h'
  let d := c ⊓ x n ⊓ (⨅ j ≥ m, ⨅ _ : f j = f n, (x j)ᶜ)
  have nd : d ≠ ⊥ := hm
  let W := {j | n ≤ j ∧ f j = f n ∧ d ⊓ x j ≠ ⊥}
  have mn : n ∈ W :=
    ⟨le_rfl,rfl,by rwa [inf_eq_left.mpr (show d ≤ x n from inf_le_left.trans inf_le_right)]⟩
  have fin : W.Finite := by
    refine (finite_Iio m).subset fun j hj => (show j < m from lt_of_not_ge fun l => ?_)
    have cl : d ≤ (x j)ᶜ :=
      inf_le_right.trans ((iInf_le _ j).trans ((iInf_le _ l).trans (iInf_le _ hj.2.1)))
    exact hj.2.2 (disjoint_iff.mp (le_compl_iff_disjoint_right.mp cl))
  obtain ⟨i,hi',top⟩ := Set.exists_max_image W id fin ⟨n,mn⟩
  refine ⟨d ⊓ x i,hi'.2.2,inf_le_left.trans (inf_le_left.trans inf_le_left),
    le_iSup_of_le i (le_iSup_of_le (nk.trans hi'.1) ?_)⟩
  refine le_inf inf_le_right (inf_le_left.trans (le_iInf fun j => le_iInf fun l =>
    le_iInf fun e => le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr ?_)))
  by_contra pos
  exact l.not_ge (top j ⟨hi'.1.trans l.le,e.trans hi'.2.1,pos⟩)

/-- Theorem 2.10, Boolean form. It even suffices to have a single name
all of whose infinite subnames are generic on the same nonzero piece. -/
theorem selective_of_hereditary (hj : J.Admissible) (hu : J.IsUltrafilterDual)
    {x : ℕ → B} (hb : b ≠ ⊥) (hi : b ≤ infiniteValue x)
    (h : ∀ y, b ⊓ infiniteValue y ⊓ subsetValue y x ≤ genericValue J y) :
    Selective J.dual := by
  intro f
  by_cases hf : ∀ n, J.Small (· ∈ {i | f i = n})
  · have gx : b ≤ genericValue J x :=
      (le_inf (le_inf le_rfl hi) (le_subsetValue.mpr (fun _ => inf_le_right))).trans (h x)
    have gy : b ≤ genericValue J (lastHits x f) :=
      (le_inf (le_inf le_rfl (lastHits_infinite hi fun n =>
        gx.trans (generic_avoids hj (hf n)))) (lastHits_subset x f b)).trans (h _)
    by_contra hn
    let D := {q : Condition J | ∃ i ∈ q.val.stem, ∃ j ∈ q.val.stem, i ≠ j ∧ f i = f j}
    have hd : DenseInOrder D := by
      intro p
      have bad : ¬ InjOn f p.val.pool :=
        fun inj => hn ⟨_,(hu.small_or_compl_small _).resolve_left p.property,Or.inr inj⟩
      unfold InjOn at bad
      push Not at bad
      obtain ⟨i,mi,j,mj,e,ne⟩ := bad
      obtain ⟨q,l,eq⟩ := extend_finset hj p {i,j} (by
        intro n hn
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl|rfl <;> assumption)
      exact ⟨q,l,i,by rw [eq]; simp,j,by rw [eq]; simp,ne,e⟩
    refine hb (bot_unique ((le_genericValue.mp gy D hd).trans ?_))
    refine iSup_le fun q => iSup_le fun hq => ?_
    obtain ⟨i,mi,j,mj,ne,e⟩ := hq
    have H := (le_inside.mp
      (le_rfl : inside (lastHits x f) q.val.stem q.val.pool ≤ _)).1
    exact (le_inf (H _ mi) (H _ mj)).trans (disjoint_iff.mp (lastHits_disjoint x ne e)).le
  push Not at hf
  obtain ⟨n,hn⟩ := hf
  exact ⟨_,(hu.small_or_compl_small _).resolve_left hn,Or.inl ⟨n,fun _ h' => h'⟩⟩

/-- The canonical generic suffices to test (iii), without requiring
every subname to be forced infinite at the top. -/
theorem happy_iff_points_hereditary (hj : J.Admissible) (hu : J.IsUltrafilterDual) :
    J.Happy ↔ ∀ y : ℕ → Completion (Condition J),
      infiniteValue y ⊓ subsetValue y (points J) ≤ genericValue J y := by
  refine ⟨points_hereditary,fun h => (happy_iff_selective hj hu).mpr ?_⟩
  letI : Nonempty (Condition J) := ⟨⟨⟨∅,univ,infinite_univ,by simp⟩,hj.1⟩⟩
  exact selective_of_hereditary hj hu (x := points J) top_ne_bot (points_infinite hj).ge
    fun y => (inf_le_inf_right _ inf_le_right).trans (h y)

theorem happy_iff_hereditary (hj : J.Admissible) (hu : J.IsUltrafilterDual) :
    J.Happy ↔ ∀ x y : ℕ → Completion (Condition J),
      genericValue J x ⊓ infiniteValue y ⊓ subsetValue y x ≤ genericValue J y := by
  constructor
  · intro hh x y
    exact hereditary hh (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right
  refine fun h => (happy_iff_points_hereditary hj hu).mpr fun y => ?_
  exact le_trans (inf_le_inf (le_inf (by rw [points_generic]; exact le_top) le_rfl) le_rfl)
    (h (points J) y)

end InfinitaryCombinatorics.Forcing.HappyMathias
