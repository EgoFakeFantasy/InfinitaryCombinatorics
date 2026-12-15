import InfinitaryCombinatorics.PCF.AdjacentClub

/-!
# Full vertical tails with site-dependent cutoffs

The same site law is used to test an entire slab of heights. This
is not a scale just along a graph or on a Fubini ultrafilter. The
threshold may be different at each site.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I A : Type u} {r : I → ℕ → A} {K U : Ideal I}
  {d g : I → ℕ} {P : I → Prop}

/-- The final segment of each column above d, modulo K-small sets of sites. -/
def heightSlab (K : Ideal I) (r : I → ℕ → A) (d : I → ℕ) : Ideal A where
  Small S := K.Eventually fun i => ∀ n ≥ d i, ¬ S (r i n)
  empty_small := K.eventually_of_forall fun _ _ _ h => h
  subset_small := by
    intro _ _ ht hs
    exact K.eventually_mono ht fun _ hi n hn h => hi n hn (hs _ h)
  union_small := by
    intro _ _ hs ht
    refine K.eventually_mono (K.eventually_and hs ht) ?_
    rintro _ hi n hn (h|h)
    · exact hi.1 n hn h
    exact hi.2 n hn h

theorem heightSlab.proper (hk : K.IsProper) : (heightSlab K r d).IsProper :=
  fun h => hk.not_eventually_of_forall_not (fun _ hi => hi _ le_rfl trivial) h

theorem heightSlab.graph (hl : K.Le U) (hg : U.Eventually fun i => d i ≤ g i) :
    (heightSlab K r d).Le (heightLaw U r g) :=
  fun S hs => U.subset_small (U.eventually_mono
    (U.eventually_and (hl _ hs : U.Eventually fun i => ∀ n ≥ d i, ¬ S (r i n)) hg)
    fun _ h => h.1 _ h.2) fun _ hi hn => hn hi

theorem heightSlab.mono (hl : K.Eventually fun i => d i ≤ g i) :
    (heightSlab K r d).Le (heightSlab K r g) :=
  fun _ hs => K.eventually_mono (K.eventually_and hs hl)
    fun _ h n hn => h.1 n (h.2.trans hn)

/-- Passing a statement down to the original filter is legitimate
when it holds on *all* of its ultrafilter extensions. -/
theorem heightSlab.descend (hp : ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V →
    V.Eventually P) : K.Eventually P := by
  by_contra hn
  obtain ⟨V,hv,hl,he⟩ := (SetIdeal.positive_iff_ultra K {i | ¬ P i}).mp hn
  exact hv.1.not_eventually_false
    (V.eventually_mono (V.eventually_and he (hp V hv hl)) fun _ hi => hi.1 hi.2)

theorem heightSlab.profile {Z : Set A}
    (hp : ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V →
      V.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, r i n ∉ Z) :
    ∃ f, (heightSlab K r f).Small Z := by
  classical
  have h (i : I) : ∃ m : ℕ, (∃ l : ℕ, ∀ n ≥ l, r i n ∉ Z) → ∀ n ≥ m, r i n ∉ Z := by
    by_cases he : ∃ l : ℕ, ∀ n ≥ l, r i n ∉ Z
    · exact ⟨he.choose,fun _ => he.choose_spec⟩
    exact ⟨0,fun he' => (he he').elim⟩
  choose f hf using h
  exact ⟨f,K.eventually_mono (descend hp) hf⟩

/-- If a set is positive on a full slab, one graph through it is
visible on some ultrafilter extending the original site law. -/
theorem heightSlab.select {Z : Set A} (he : ¬ (heightSlab K r d).Small Z) :
    ∃ (V : Ideal I) (g : I → ℕ), V.IsUltrafilterDual ∧ K.Le V ∧
      (V.Eventually fun i => d i ≤ g i) ∧ (heightLaw V r g).Eventually Z := by
  classical
  let H (i : I) := ∃ m ≥ d i, r i m ∈ Z
  have h (i : I) : ∃ m, H i → d i ≤ m ∧ r i m ∈ Z := by
    by_cases hh : H i
    · exact ⟨hh.choose,fun _ => hh.choose_spec⟩
    exact ⟨0,fun h' => (hh h').elim⟩
  choose g hg using h
  have hn : ¬ K.Small H := by
    intro h'
    apply he
    exact K.eventually_mono (P := fun i => ¬ H i)
      (K.subset_small h' fun _ hi => not_not.mp hi) fun _ hi n hn hb => hi ⟨n,hn,hb⟩
  obtain ⟨V,hv,hl,hH⟩ := (SetIdeal.positive_iff_ultra K {i | H i}).mp hn
  exact ⟨V,g,hv,hl,V.eventually_mono hH fun _ hi => (hg _ hi).1,
    V.eventually_mono hH fun _ hi => (hg _ hi).2⟩

end InfinitaryCombinatorics.PCF
