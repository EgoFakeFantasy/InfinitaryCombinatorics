import InfinitaryCombinatorics.MAD.AnalyticHull
import InfinitaryCombinatorics.MAD.Silver
import InfinitaryCombinatorics.MAD.Katetov

/-!
# Mathias's gaunt ideal criterion

*Happy families* (1977), Definition 2.11, Theorems 2.12 and 9.31(iv–v).
Here 'gaunt' is proper, free and analytic. An ideal meets an ultrafilter
if the two have a **common member**, not just a positive intersection.
-/
namespace InfinitaryCombinatorics.SetIdeal

open MADTheory Set MeasureTheory

variable {J : SetIdeal ℕ}

def Gaunt (I : SetIdeal ℕ) : Prop := I.Admissible ∧ AnalyticSet (codes I)

def MeetsTallGaunt (J : SetIdeal ℕ) : Prop :=
  ∀ I : SetIdeal ℕ, I.Tall → I.Gaunt → ∃ a ∈ J.dual, I.Small (· ∈ a)

def AnalyticRamsey (J : SetIdeal ℕ) : Prop :=
  ∀ A : Set (Set ℕ), AnalyticSet (adCodes A) → J.CompletelyRamsey A

theorem Happy.analyticRamsey (hh : J.Happy) : J.AnalyticRamsey :=
  fun _ h => hh.analytic_ramsey h

theorem AnalyticRamsey.meets (hr : J.AnalyticRamsey) (hj : J.Admissible)
    (hu : J.IsUltrafilterDual) : J.MeetsTallGaunt := by
  intro I ht hg
  obtain ⟨a,_,hp,hd⟩ := hr {s | I.Small (· ∈ s)} hg.2 ∅ univ hj.1
  have ha := hp.infinite hj
  refine ⟨a,(hu.small_or_compl_small _).resolve_left hp,?_⟩
  rcases hd with h|h
  · simpa using (show I.Small (· ∈ ((↑(∅ : Finset ℕ) : Set ℕ) ∪ a)) from h a Subset.rfl ha)
  obtain ⟨t,sub,hi,sm⟩ := ht a ha
  exact (h t sub hi (by simpa using sm)).elim

/-- Include finite sets and all singletons. No diagonal convention for the coloring. -/
def homogeneousSets (c : PairColoring ℕ Bool) : Set (Set ℕ) :=
  {s | ∃ k, c.Monochromatic s k}

theorem homogeneous_closed (c : PairColoring ℕ Bool) :
    IsClosed (adCodes (homogeneousSets c)) := by
  let H (k : Bool) := {z : ℕ → Bool | c.Monochromatic {i | z i = true} k}
  have eq : adCodes (homogeneousSets c) = ⋃ k, H k := by
    ext z
    rw [mem_iUnion]
    rfl
  rw [eq]
  apply isClosed_iUnion_of_finite
  intro k
  apply isOpen_compl_iff.mp
  refine isOpen_iff_forall_mem_open.mpr fun z hz => ?_
  change ¬ c.Monochromatic {i | z i = true} k at hz
  unfold PairColoring.Monochromatic at hz
  push Not at hz
  obtain ⟨i,hi,j,hj,ne,bad⟩ := hz
  let U (n : ℕ) := {w : ℕ → Bool | w n = true}
  have h (n : ℕ) : IsOpen (U n) :=
    (isOpen_discrete ({true} : Set Bool)).preimage
      (show Continuous (fun z : ℕ → Bool => z n) from continuous_apply n)
  exact ⟨U i ∩ U j,fun _ a good => bad (good i a.1 j a.2 ne),
    (h i).inter (h j),hi,hj⟩

theorem homogeneous_tall (c : PairColoring ℕ Bool) :
    (generatedIdeal (homogeneousSets c)).Tall := by
  intro x hx
  obtain ⟨y,sub,hy,hm⟩ := finite_happy.ramsey (x := x) hx c
  exact ⟨y,sub,hy,inIdeal_of_mem (show y ∈ homogeneousSets c from hm)⟩

/-- If c defeats the ultrafilter, its homogeneous sets generate a tall
analytic ideal lying *inside* J. This also proves properness. -/
theorem homogeneous_obstruction (hj : J.Admissible) (hu : J.IsUltrafilterDual)
    {c : PairColoring ℕ Bool} (bad : ¬ ∃ s ∈ J.dual, ∃ k, c.Monochromatic s k) :
    let I := generatedIdeal (homogeneousSets c)
    I.Tall ∧ I.Gaunt ∧ ∀ a : Set ℕ, I.Small (· ∈ a) → J.Small (· ∈ a) := by
  let I := generatedIdeal (homogeneousSets c)
  have sub : KatetovMap I J id := by
    refine katetovMap_generated_iff.mpr ⟨fun n => hj.2 n,?_⟩
    intro a ha
    change J.Small (· ∈ a)
    exact (hu.small_or_compl_small a.Mem).resolve_right fun h => bad ⟨a,h,ha⟩
  have hp : I.Admissible :=
    ⟨fun h => hj.1 (sub univ h),fun i => inIdeal_of_finite _ (finite_singleton i)⟩
  refine ⟨homogeneous_tall c,⟨hp,analytic_generated ?_⟩,sub⟩
  apply adCodes_analytic_iff_closed_projection.mpr
  refine ⟨Prod.fst ⁻¹' adCodes (homogeneousSets c),
    (homogeneous_closed c).preimage continuous_fst,fun z => ?_⟩
  exact ⟨fun h => ⟨fun _ => 0,h⟩,fun ⟨_,h⟩ => h⟩

theorem MeetsTallGaunt.ramsey (h : J.MeetsTallGaunt) (hj : J.Admissible)
    (hu : J.IsUltrafilterDual) : RamseyFilter J.dual := by
  intro c
  by_contra bad
  obtain ⟨ht,hg,sub⟩ := homogeneous_obstruction hj hu (c := c) bad
  obtain ⟨a,ha,sm⟩ := h _ ht hg
  exact hu.not_small_and_compl_small a.Mem ⟨sub a sm,ha⟩

theorem happy_iff_meets_tall_gaunt (hj : J.Admissible) (hu : J.IsUltrafilterDual) :
    J.Happy ↔ J.MeetsTallGaunt := by
  refine ⟨fun hh => hh.analyticRamsey.meets hj hu,fun h => ?_⟩
  exact (happy_iff_selective hj hu).mpr ((h.ramsey hj hu).selective)

theorem happy_iff_analytic_ramsey (hj : J.Admissible) (hu : J.IsUltrafilterDual) :
    J.Happy ↔ J.AnalyticRamsey :=
  ⟨Happy.analyticRamsey,fun h => (happy_iff_meets_tall_gaunt hj hu).mpr (h.meets hj hu)⟩

end InfinitaryCombinatorics.SetIdeal
