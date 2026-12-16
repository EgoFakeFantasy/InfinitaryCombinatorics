import InfinitaryCombinatorics.MAD.Souslin
import InfinitaryCombinatorics.Filters.Borel

/-!
# Silver's theorem relative to a happy family

Mathias, *Happy families* (1977), Theorem 4.3 and Proposition 4.6.
An analytic family is an actual analytic subset of Cantor space. We use
the finite input/output tree of a continuous parametrization by Baire space.
-/

namespace InfinitaryCombinatorics
open Set MeasureTheory

namespace SetIdeal

variable {J : SetIdeal ℕ} {E : Set (Set ℕ)} {x : Set ℕ}

/-- The ordinary infinite reservoirs form a happy family (Mathias 0.2). -/
theorem finite_happy : Happy (PcfProject.Ideal.finiteSet ℕ) := by
  have ha : Admissible (PcfProject.Ideal.finiteSet ℕ) :=
    ⟨PcfProject.Ideal.finiteSet_isProper,fun _ => finite_singleton _⟩
  apply (happy_iff_successor ha).mpr
  intro Q _ hp
  choose g hg hlt using fun i => ((hp i).infinite ha).exists_gt i
  let f (n : ℕ) : ℕ := Nat.rec 0 (fun _ => g) n
  have hs : StrictMono f := strictMono_nat_of_lt_succ fun n => hlt (f n)
  exact ⟨f,infinite_range_of_injective hs.injective,fun n => hg (f n)⟩

private def cylinders (f : (ℕ → ℕ) → ℕ → Bool) (v : List ℕ) : Set (Set ℕ) :=
  {x | ∃ b, word b v.length = v ∧ ∀ i < v.length, (i ∈ x ↔ f b i = true)}

private theorem agree (f : (ℕ → ℕ) → ℕ → Bool) (v : List ℕ) (s : Finset ℕ)
    {z : Set ℕ} (hz : z ⊆ (Iio v.length)ᶜ) :
    (↑s : Set ℕ) ∪ z ∈ cylinders f v ↔ (↑s : Set ℕ) ∈ cylinders f v := by
  have eq (i : ℕ) (hi : i < v.length) : i ∈ (↑s : Set ℕ) ∪ z ↔ i ∈ (↑s : Set ℕ) :=
    ⟨fun hm => hm.resolve_right (fun h => hz h hi),Or.inl⟩
  exact ⟨fun ⟨b,hb,h⟩ => ⟨b,hb,fun i hi => (eq i hi).symm.trans (h i hi)⟩,
    fun ⟨b,hb,h⟩ => ⟨b,hb,fun i hi => (eq i hi).trans (h i hi)⟩⟩

private theorem cylinder_ramsey (hj : J.Admissible) (f : (ℕ → ℕ) → ℕ → Bool) (v : List ℕ) :
    J.CompletelyRamsey (cylinders f v) := by
  intro s x hx
  refine ⟨_,diff_subset,hx.minus (hj.finite_small (finite_Iio v.length)),?_⟩
  by_cases hm : (↑s : Set ℕ) ∈ cylinders f v
  · exact .inl (fun z hz _ => (agree f v s (fun _ hi => (hz hi).2)).mpr hm)
  · exact .inr (fun z hz _ h => hm ((agree f v s (fun _ hi => (hz hi).2)).mp h))

/-- Continuity at a branch: the finite prefix needed may depend on both
the branch and the particular output coordinate. -/
private theorem depends {f : (ℕ → ℕ) → ℕ → Bool} (hf : Continuous f)
    (b : ℕ → ℕ) (i : ℕ) : ∃ n > i, ∀ b', word b' n = word b n → f b' i = f b i := by
  have ho : IsOpen {c | f c i = f b i} :=
    (isOpen_discrete {f b i}).preimage ((continuous_apply i).comp hf)
  obtain ⟨I,u,hu,hs⟩ := isOpen_pi_iff.mp ho b rfl
  let n := max (I.sup id) i + 1
  refine ⟨n,Nat.lt_succ_of_le (le_max_right _ _),fun b' he => hs ?_⟩
  intro j hj
  have hj' : j < n := Nat.lt_succ_of_le
    (le_trans (Finset.le_sup (f := id) hj) (le_max_left _ _))
  have eq : b' j = b j := congrFun (List.ofFn_injective he) ⟨j,hj'⟩
  rw [eq]
  exact (hu j hj).2

private theorem analytic_souslin {f : (ℕ → ℕ) → ℕ → Bool} (hf : Continuous f) :
    {x : Set ℕ | ∃ b, ∀ i, i ∈ x ↔ f b i = true} = souslin (cylinders f) := by
  ext x
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b,fun n => ⟨b,?_,fun i _ => hb i⟩⟩
    rw [show (word b n).length = n from List.length_ofFn]
  · rintro ⟨b,hb⟩
    refine ⟨b,fun i => ?_⟩
    obtain ⟨n,hni,hf'⟩ := depends hf b i
    obtain ⟨c,hc,he⟩ := hb n
    have hn : (word b n).length = n := List.length_ofFn
    rw [hn] at hc he
    rw [← hf' c hc]
    exact he i hni

/-- Mathias 4.3. This includes the empty family, with the usual coding of
subsets of the naturals by elements of Cantor space. -/
theorem Happy.analytic_ramsey (hh : J.Happy)
    (hE : AnalyticSet {w : ℕ → Bool | {i | w i = true} ∈ E}) : J.CompletelyRamsey E := by
  classical
  have eq : E = {s : Set ℕ | (fun i => decide (i ∈ s)) ∈
      {w : ℕ → Bool | {i | w i = true} ∈ E}} := by ext s; simp
  rw [AnalyticSet] at hE
  rcases hE with he | ⟨f,hf,hr⟩
  · rw [eq,he]
    exact fun _ x hx => ⟨x,Subset.rfl,hx,.inr (fun _ _ _ h => h)⟩
  have rep : E = {x : Set ℕ | ∃ b, ∀ i, i ∈ x ↔ f b i = true} := by
    ext s
    constructor
    · intro hs
      rw [eq] at hs
      change (fun i => decide (i ∈ s)) ∈ {w : ℕ → Bool | {i | w i = true} ∈ E} at hs
      rw [← hr] at hs
      obtain ⟨b,hb⟩ := hs
      exact ⟨b,fun i => by rw [hb];simp⟩
    · rintro ⟨b,hb⟩
      have hm : f b ∈ {w : ℕ → Bool | {i | w i = true} ∈ E} := hr ▸ mem_range_self b
      have he : s = {i | f b i = true} := Set.ext hb
      exact he.symm ▸ (show {i | f b i = true} ∈ E from hm)
  rw [rep,analytic_souslin hf]
  exact hh.ramsey_souslin (cylinder_ramsey hh.1 f)

/-- Silver's theorem inside any infinite set, with no fixed added stem. -/
theorem silver (hE : AnalyticSet {w : ℕ → Bool | {i | w i = true} ∈ E}) (hx : x.Infinite) :
    ∃ y ⊆ x, y.Infinite ∧
      ((∀ z ⊆ y, z.Infinite → z ∈ E) ∨ (∀ z ⊆ y, z.Infinite → z ∉ E)) := by
  obtain ⟨y,hy,hp,hd⟩ := finite_happy.analytic_ramsey hE ∅ x hx
  exact ⟨y,hy,hp,by simpa [Decides,Forces] using hd⟩

/-- A completely Ramsey positive family witnesses the Fréchet property
at each positive set, not merely at the whole space. -/
theorem frechet_of_ramsey (hj : J.Admissible)
    (hr : J.CompletelyRamsey {u | J.Positive u}) : J.Frechet := by
  intro x hx
  obtain ⟨y,hy,hp,hd⟩ := hr ∅ x hx
  have hi := hp.infinite hj
  have hall : ∀ z ⊆ y, z.Infinite → J.Positive z := by
    rcases hd with h | h
    · simpa [Forces] using h
    · exact (h y Subset.rfl hi (by simpa using hp)).elim
  refine ⟨y,hy,hi,fun t ht => ?_⟩
  exact not_not.mp (fun h => hall (y ∩ t) inter_subset_left h
    (J.subset_small ht (fun _ hi' => hi'.2)))

/-- Mathias 4.6, with both analytic and coanalytic positive families. -/
theorem Happy.analytic_frechet (hh : J.Happy)
    (h : AnalyticSet (codes J) ∨ AnalyticSet (codes J)ᶜ) : J.Frechet := by
  apply frechet_of_ramsey hh.1
  rcases h with ha | ha
  · exact (hh.analytic_ramsey (E := {s | J.Small (· ∈ s)}) ha).compl
  · exact hh.analytic_ramsey ha

theorem Happy.analytic_not_tall (hh : J.Happy)
    (h : AnalyticSet (codes J) ∨ AnalyticSet (codes J)ᶜ) : ¬ J.Tall := by
  intro ht
  obtain ⟨y,_,hi,ho⟩ := hh.analytic_frechet h univ hh.1.1
  obtain ⟨t,hy,ht',hs⟩ := ht y hi
  exact ht' ((ho t hs).subset fun _ h' => ⟨hy h',h'⟩)

end SetIdeal

/-- In particular the *ideal* of an infinite MAD family is neither analytic
nor coanalytic. This is distinct from definability of the set of its generators. -/
theorem MADTheory.mad_ideal_nonanalytic {A : Set (Set ℕ)} (ha : MAD A) :
    ¬ AnalyticSet (SetIdeal.codes (generatedIdeal A)) ∧
    ¬ AnalyticSet (SetIdeal.codes (generatedIdeal A))ᶜ := by
  have hm := MADTheory.mathias_mad ha
  exact not_or.mp fun h => hm.2.2.2.analytic_not_tall h hm.2.1

end InfinitaryCombinatorics
