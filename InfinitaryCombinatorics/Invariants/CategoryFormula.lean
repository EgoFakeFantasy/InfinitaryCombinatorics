import InfinitaryCombinatorics.Invariants.CategoryBounds

namespace InfinitaryCombinatorics.Invariants.Cichon
open Set Cardinal SetIdeal

/-- A real outside a basic meagre set matches its pattern arbitrarily late.
Dominate the end of the next match to obtain an inclusion of generators. -/
theorem match_bound {p : Pattern} {f : ℕ → ℕ} {y : Real₂} (hy : y ∉ avoid p f) :
    ∃ g, ∀ d, EventuallyLE g d → avoid p f ⊆ avoid (fun _ => y) d := by
  change ¬ ∃ N, ∀ n ≥ N, ¬ Hit y (p n) n (f n) at hy
  push Not at hy
  choose a ha hh using hy
  refine ⟨fun n => f (a n),fun d ⟨m,hm⟩ x ⟨k,hk⟩ => ⟨max m k,fun n hn he => ?_⟩⟩
  apply hk (a n) (le_trans (by omega : k ≤ n) (ha n))
  intro i hi hi'
  exact (he i ((ha n).trans hi) (hi'.trans (hm n (by omega)))).trans (hh n i hi hi')

theorem add_category_eq :
    additivity category = min boundingNumber (covering category) := by
  refine le_antisymm (le_min add_category_le_b (add_le_cov category_admissible))
    ((completeBelow_iff_add category_admissible _).mp ?_)
  intro ι hi A hA
  choose p f hf using fun i => category_basis (s := A i) (hA i)
  let S (i : ι) := avoid (p i) (f i)
  have hex : ∃ y, ∀ i, y ∉ S i := by
    by_contra! hn
    have hc : Cover category (range S) := by
      constructor
      · rintro _ ⟨i,rfl⟩
        exact avoid_small _ _
      · rw [sUnion_range]
        exact eq_univ_of_forall fun x => mem_iUnion.mpr (hn x)
    exact (lt_min_iff.mp hi).2.not_ge ((minimumSize_le hc).trans mk_range_le)
  obtain ⟨y,hy⟩ := hex
  choose g hg using fun i => match_bound (hy i)
  obtain ⟨d,hd⟩ := bound_family (lt_min_iff.mp hi).1 g
  apply category.subset_small (avoid_small (fun _ => y) d)
  intro x hx
  obtain ⟨i,h⟩ := mem_iUnion.mp hx
  exact hg i d (hd i) (hf i h)

theorem cof_category_eq :
    cofinality category = max dominatingNumber (uniformity category) := by
  refine le_antisymm ?_ (max_le d_le_cof_category (non_le_cof category_admissible.1))
  obtain ⟨D,hD,he⟩ := exists_minimum_dominating
  obtain ⟨Y,hY,hy⟩ := minimum_positive category_admissible.1
  let B (a : D × Y) := avoid (fun _ => a.2.val) a.1.val
  have hb : Basis category (range B) := by
    constructor
    · rintro _ ⟨a,rfl⟩
      exact avoid_small _ _
    · intro s hs
      obtain ⟨p,f,hf⟩ := category_basis hs
      obtain ⟨y,hy',hn⟩ := not_subset.mp (show ¬ Y ⊆ avoid p f from
        fun h => hY (category.subset_small (avoid_small p f) h))
      obtain ⟨g,hg⟩ := match_bound hn
      obtain ⟨d,hd,hd'⟩ := hD g
      exact ⟨_,mem_range_self (f := B) (⟨d,hd⟩,⟨y,hy'⟩),hf.trans (hg d hd')⟩
  refine (minimumSize_le hb).trans (mk_range_le.trans ?_)
  rw [mk_prod,lift_id,lift_id,he,hy,mul_eq_max (aleph0_lt_boundingNumber.le.trans bounding_le_dominating)
    (aleph0_lt_boundingNumber.le.trans b_le_non_category)]

end InfinitaryCombinatorics.Invariants.Cichon
