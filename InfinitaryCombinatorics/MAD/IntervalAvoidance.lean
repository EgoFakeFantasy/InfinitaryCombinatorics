import InfinitaryCombinatorics.MAD.IntervalPackets
import InfinitaryCombinatorics.MAD.ActiveGenerators

/-!
# Interval avoidance and common bounds

For fewer than continuum distinct ultrafilters, simultaneous interval
avoidance below any positive set is equivalent to pointwise bounds
modulo the corresponding ultrafilters. There is no restriction on how
many functions use the same ultrafilter.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Filter Cardinal SetIdeal

/-- An infinite set missing the prescribed intervals on a large set of indices. -/
def intervalAvoidance (p : FreeUltra) (f : ℕ → ℕ) : Set (Set ℕ) :=
  {X | X.Infinite ∧ {n | Disjoint X (Icc n (f n))} ∈ p.val}

theorem mem_intervalAvoidance_of_almostSubset {p : FreeUltra} {f : ℕ → ℕ}
    {X Z : Set ℕ} (hz : Z ∈ intervalAvoidance p f)
    (inf : X.Infinite) (sub : AlmostSubset X Z) : X ∈ intervalAvoidance p f := by
  obtain ⟨N,hN⟩ := (show (X \ Z).Finite from sub).bddAbove
  have late : ∀ᶠ n in (p.val : Filter ℕ), N < n :=
    (eventually_gt_atTop N).filter_mono p.property
  have miss : ∀ᶠ n in (p.val : Filter ℕ), Disjoint Z (Icc n (f n)) := hz.2
  refine ⟨inf,(late.and miss).mono fun n hn => disjoint_left.mpr fun x hx hi => ?_⟩
  exact hn.1.not_ge (hi.1.trans (hN (show x ∈ X \ Z from
    ⟨hx,fun h => disjoint_left.mp hn.2 h hi⟩)))

variable {ι : Type} {J : SetIdeal ℕ} {A : Set (Set ℕ)} {Y : Set ℕ}

/-- A positive answer to a fixed list of interval tests. -/
def IntervalSolution (J : SetIdeal ℕ) (Y : Set ℕ) (q : ι → FreeUltra)
    (f : ι → ℕ → ℕ) : Prop :=
  ∃ X ⊆ Y, Positive J X ∧ ∀ i, X ∈ intervalAvoidance (q i) (f i)

/-- Picking one later point for each index gives a strict bound.
This direction has no cardinal restriction or ideal hypothesis. -/
theorem strict_bound_of_interval_avoidance {q : ι → FreeUltra} {f : ι → ℕ → ℕ}
    {X : Set ℕ} (avoid : ∀ i, X ∈ intervalAvoidance (q i) (f i)) :
    ∃ g : ℕ → ℕ, ∀ i, {n | f i n < g n} ∈ (q i).val := by
  by_cases non : Nonempty ι
  · obtain ⟨i₀⟩ := non
    choose g mem late using fun n => (avoid i₀).1.exists_gt n
    refine ⟨g,fun i => ?_⟩
    have miss : ∀ᶠ n in ((q i).val : Filter ℕ), Disjoint X (Icc n (f i n)) := (avoid i).2
    exact miss.mono fun n hn => lt_of_not_ge fun le =>
      disjoint_left.mp hn (mem n) ⟨(late n).le,le⟩
  · exact ⟨fun _ => 0,fun i => False.elim (non ⟨i⟩)⟩

theorem ADMod.interval_avoidance_iff (ha : ADMod J A) (hj : Admissible J) (fs : FSigma J)
    (pos : Positive (generatedMod J A) Y) (q : ι → FreeUltra) (f : ι → ℕ → ℕ)
    (few : #(range q) < 𝔠) :
    IntervalSolution (generatedMod J A) Y q f ↔
      ∃ g : ℕ → ℕ, ∀ i, f i ≤ᶠ[((q i).val : Filter ℕ)] g := by
  constructor
  · rintro ⟨X,_,_,avoid⟩
    obtain ⟨g,hg⟩ := strict_bound_of_interval_avoidance avoid
    exact ⟨g,fun i => (show ∀ᶠ n in ((q i).val : Filter ℕ), f i n < g n from
      hg i).mono fun _ h => h.le⟩
  rintro ⟨g,hg⟩
  obtain ⟨X,sub,px,miss⟩ := ha.avoid_locally_finite_rows hj fs pos few
    (fun n => Icc n (g n)) (fun _ => finite_Icc _ _)
    (fun x => (finite_Iic x).subset fun _ h => h.1)
  refine ⟨X,sub,px,fun i => ⟨fun fin => px (le_generatedMod J A _ (hj.finite_small fin)),?_⟩⟩
  exact ((miss (q i) (mem_range_self i)).and (hg i)).mono fun _ h =>
    h.1.mono_right (Icc_subset_Icc le_rfl h.2)

theorem interval_avoidance_iff (hj : Admissible J) (fs : FSigma J) (pos : Positive J Y)
    (q : ι → FreeUltra) (f : ι → ℕ → ℕ) (few : #(range q) < 𝔠) :
    IntervalSolution J Y q f ↔ ∃ g : ℕ → ℕ, ∀ i, f i ≤ᶠ[((q i).val : Filter ℕ)] g := by
  have ha : ADMod J ∅ := ⟨fun _ m => False.elim m,fun _ m => False.elim m⟩
  have eq : generatedMod J ∅ = J :=
    generatedMod_eq_of_smallFamily (fun _ m => False.elim m)
  have h := ha.interval_avoidance_iff hj fs (Y := Y) (by rwa [eq]) q f few
  rwa [eq] at h

/-- The original generators can be retained, including any that are already small. -/
theorem interval_avoidance_iff_of_ad (ha : ADFamily A) (hj : Admissible J) (fs : FSigma J)
    (pos : Positive (generatedMod J A) Y) (q : ι → FreeUltra) (f : ι → ℕ → ℕ)
    (few : #(range q) < 𝔠) :
    IntervalSolution (generatedMod J A) Y q f ↔
      ∃ g : ℕ → ℕ, ∀ i, f i ≤ᶠ[((q i).val : Filter ℕ)] g := by
  have h := (adMod_active hj ha).interval_avoidance_iff hj fs (Y := Y)
    (by rwa [generatedMod_active]) q f few
  rwa [generatedMod_active] at h

/-- Every single test has a positive solution below every positive condition. -/
theorem exists_interval_avoidance_of_ad (ha : ADFamily A) (hj : Admissible J)
    (fs : FSigma J) (pos : Positive (generatedMod J A) Y) (p : FreeUltra) (f : ℕ → ℕ) :
    ∃ X ⊆ Y, Positive (generatedMod J A) X ∧ X ∈ intervalAvoidance p f := by
  have few : #(range fun _ : ℕ => p) < 𝔠 :=
    (le_aleph0_iff_set_countable.mpr (countable_range _)).trans_lt aleph0_lt_continuum
  obtain ⟨X,sub,px,avoid⟩ := (interval_avoidance_iff_of_ad ha hj fs pos
    (fun _ : ℕ => p) (fun _ => f) few).mpr ⟨f,fun _ => Eventually.of_forall fun _ => le_rfl⟩
  exact ⟨X,sub,px,avoid 0⟩

end InfinitaryCombinatorics.MADTheory
