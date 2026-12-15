import InfinitaryCombinatorics.PCF.AdjacentLadder

/-!
# Testing a rectangular tail by graphs

The cutoff on the height is a single ordinary natural number;
in particular this is not the ideal with a varying bound per site.
The coordinate at height zero is immaterial to this ideal.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {K U : Ideal I} {W : Ideal (I × ℕ)}
  {Z : Set (I × ℕ)}

/-- The product of the site filter with the ordinary tail filter
on the positive heights, written on the dual ideal side. -/
def rowRectangle (K : Ideal I) : Ideal (I × ℕ) where
  Small S := ∃ n : ℕ, K.Eventually fun i => ∀ m > n, ¬ S (i,m)
  empty_small := ⟨0,K.eventually_of_forall fun _ _ _ h => h⟩
  subset_small := by
    rintro _ _ ⟨n,hn⟩ hs
    exact ⟨n,K.eventually_mono hn fun _ hi m hm h => hi m hm (hs _ h)⟩
  union_small := by
    rintro _ _ ⟨n,hn⟩ ⟨m,hm⟩
    refine ⟨max n m,K.eventually_mono (K.eventually_and hn hm) ?_⟩
    rintro _ hi l hl (h|h)
    · exact hi.1 l ((le_max_left _ _).trans_lt hl) h
    exact hi.2 l ((le_max_right _ _).trans_lt hl) h

theorem rowRectangle.proper (hk : K.IsProper) : (rowRectangle K).IsProper := by
  rintro ⟨n,hn⟩
  exact hk.not_eventually_of_forall_not (fun _ hi => hi _ (Nat.lt_succ_self n) trivial) hn

theorem rowRectangle.fst_le (h : (rowRectangle K).Le W) : K.Le (W.pushforward Prod.fst) :=
  fun S hs => h (fun p => S p.1) ⟨0,K.eventually_mono (P := fun i => ¬ S i)
    (K.subset_small hs fun _ hi => not_not.mp hi) fun _ hi _ _ hn => hi hn⟩

theorem rowRectangle.project_hit (h : (rowRectangle K).Le W) (hz : W.Eventually Z)
    (n : ℕ) : (W.pushforward Prod.fst).Eventually fun i =>
      ∃ m ≥ n, (i,m+1) ∈ Z := by
  have hhigh : W.Eventually fun p => n < p.2 := by
    apply h
    exact ⟨n,K.eventually_of_forall fun _ m hm hh => hh hm⟩
  apply W.eventually_mono (W.eventually_and hz hhigh)
  rintro ⟨i,m⟩ hi
  cases m with
  | zero => exact False.elim (Nat.not_lt_zero n hi.2)
  | succ m => exact ⟨m,Nat.le_of_lt_succ hi.2,hi.1⟩

/-- If the fibres are finite almost everywhere, a set carrying
a law escaping every fixed height already carries a divergent
graph over that *same* projected site law. -/
theorem divergent_graph_of_rectangular_hit
    (he : ∀ n : ℕ, U.Eventually fun i => ∃ m ≥ n, (i,m+1) ∈ Z)
    (hf : U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, (i,n+1) ∉ Z) :
    ∃ g : I → ℕ, HeightDiverges U g ∧ U.Eventually fun i => (i,g i+1) ∈ Z := by
  classical
  have hs (n : ℕ) (i : I) : ∃ m, (∃ t ≥ n, (i,t+1) ∈ Z) → n ≤ m ∧ (i,m+1) ∈ Z := by
    by_cases h : ∃ t ≥ n, (i,t+1) ∈ Z
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose w hw using hs
  have hw' n := U.eventually_mono (he n) (hw n)
  have hh (n) : U.Eventually fun i => (i,w n i+1) ∈ Z :=
    U.eventually_mono (hw' n) fun _ hi => hi.2
  obtain ⟨g,hg,hmax⟩ := last_height_hit (D := fun i n => (i,n+1) ∈ Z) (f := w 0) hf (hh 0)
  exact ⟨g,fun n => U.eventually_mono
    (U.eventually_and (hw' (n+1)) (hmax _ (hh (n+1)))) fun _ hi => hi.1.1.trans hi.2,hg⟩


end InfinitaryCombinatorics.PCF
