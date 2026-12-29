import InfinitaryCombinatorics.MAD.IntervalThreshold
import InfinitaryCombinatorics.MAD.BlockPresentation

/-!
# Common interval answers modulo finite sets

The static tests can be presented by families of admissible answers.
A common infinite almost subset of individual answers already solves
every test. No uniform selection of the individual answers is needed.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal SetIdeal Invariants

theorem intervalAvoidance_positive (p : FreeUltra) (f : ℕ → ℕ)
    {J : SetIdeal ℕ} {A : Set (Set ℕ)} (hj : Admissible J) (fs : FSigma J)
    (ha : ADFamily A) (proper : (generatedMod J A).IsProper) :
    ∃ Z ∈ intervalAvoidance p f, Positive (generatedMod J A) Z := by
  obtain ⟨Z,_,pos,hit⟩ :=
    exists_interval_avoidance_of_ad ha hj fs (Y := univ) proper p f
  exact ⟨Z,hit,pos⟩

/-- The threshold without side conditions on the required infinite set. -/
theorem covDfin_isLeast_interval_avoidance :
    IsLeast {κ : Cardinal.{0} | ∃ (I : Type) (q : I → FreeUltra) (f : I → ℕ → ℕ),
      #I = κ ∧ ¬ ∃ X : Set ℕ, X.Infinite ∧ ∀ i, X ∈ intervalAvoidance (q i) (f i)}
      covDfin := by
  let J := PcfProject.Ideal.finiteSet ℕ
  have hj : Admissible J := ⟨PcfProject.Ideal.finiteSet_isProper,fun _ => finite_singleton _⟩
  have ha : ADMod J ∅ := ⟨fun _ m => False.elim m,fun _ m => False.elim m⟩
  have eq : generatedMod J ∅ = J :=
    generatedMod_eq_of_smallFamily (fun _ m => False.elim m)
  have pos : Positive (generatedMod J ∅) univ := by rw [eq]; exact hj.1
  have least := ha.covDfin_isLeast_interval_failure hj finiteSet_presentation.fsigma pos
  rw [eq] at least
  constructor
  · obtain ⟨I,q,f,card,fail⟩ := least.1
    refine ⟨I,q,f,card,?_⟩
    rintro ⟨X,inf,all⟩
    exact fail ⟨X,subset_univ _,inf,all⟩
  rintro κ ⟨I,q,f,card,fail⟩
  refine least.2 ⟨I,q,f,card,?_⟩
  rintro ⟨X,_,inf,all⟩
  exact fail ⟨X,inf,all⟩

theorem covDfin_eq_continuum_iff_interval_almost :
    covDfin = 𝔠 ↔ ∀ (I : Type) (q : I → FreeUltra) (f : I → ℕ → ℕ), #I < 𝔠 →
      ∃ X : Set ℕ, X.Infinite ∧ ∀ i, ∃ Z ∈ intervalAvoidance (q i) (f i), AlmostSubset X Z := by
  constructor
  · intro eq I q f size
    have sol : ∃ X : Set ℕ, X.Infinite ∧ ∀ i, X ∈ intervalAvoidance (q i) (f i) := by
      by_contra fail
      exact (size.trans_eq eq.symm).not_ge
        (covDfin_isLeast_interval_avoidance.2 ⟨I,q,f,rfl,fail⟩)
    obtain ⟨X,inf,all⟩ := sol
    exact ⟨X,inf,fun i => ⟨X,all i,by simp [AlmostSubset]⟩⟩
  intro select
  refine le_antisymm (covDfin_le_dominatingNumber.trans dominating_le_continuum)
    (le_of_not_gt fun lt => ?_)
  obtain ⟨I,q,f,eq,fail⟩ := covDfin_isLeast_interval_avoidance.1
  obtain ⟨X,inf,all⟩ := select I q f (eq.trans_lt lt)
  refine fail ⟨X,inf,fun i => ?_⟩
  obtain ⟨_,mem,sub⟩ := all i
  exact mem_intervalAvoidance_of_almostSubset mem inf sub

/-- It suffices to select an infinite almost subset for every short list
of families with a positive member for each proper almost disjoint extension. -/
theorem covDfin_eq_continuum_of_positive_selection
    (select : ∀ (I : Type) (D : I → Set (Set ℕ)), #I < 𝔠 →
      (∀ i, ∀ Z ∈ D i, Z.Infinite) →
      (∀ i, ∀ (J : SetIdeal ℕ) (A : Set (Set ℕ)), Admissible J → FSigma J → ADFamily A →
        (generatedMod J A).IsProper → ∃ Z ∈ D i, Positive (generatedMod J A) Z) →
      ∃ X : Set ℕ, X.Infinite ∧ ∀ i, ∃ Z ∈ D i, AlmostSubset X Z) :
    covDfin = 𝔠 := by
  apply covDfin_eq_continuum_iff_interval_almost.mpr
  intro I q f size
  exact select I (fun i => intervalAvoidance (q i) (f i)) size
    (fun _ _ h => h.1) (fun i _ _ => intervalAvoidance_positive (q i) (f i))

end InfinitaryCombinatorics.MADTheory
