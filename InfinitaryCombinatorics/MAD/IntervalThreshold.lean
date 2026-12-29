import InfinitaryCombinatorics.MAD.IntervalAvoidance
import InfinitaryCombinatorics.MAD.GermCofinality

/-!
# Two sharp thresholds for interval avoidance

For arbitrary free ultrafilters the first possible failure is at
cov(𝒟_fin). If all tests use one prescribed ultrafilter, the threshold
is the cofinality of its natural-number ultrapower. Both assertions hold
below every positive set, including for almost disjoint extensions.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Filter Cardinal SetIdeal Invariants

variable {ι : Type} {J : SetIdeal ℕ} {A : Set (Set ℕ)} {Y : Set ℕ}

/-- A covering list forbids even an unrestricted common infinite answer. -/
theorem not_intervalSolution_of_cover {q : ι → FreeUltra} {f : ι → ℕ → ℕ}
    (cover : ∀ g : ℕ → ℕ, ∃ i, g ≤ᶠ[((q i).val : Filter ℕ)] f i) :
    ¬ IntervalSolution J Y q f := by
  rintro ⟨_,_,_,avoid⟩
  obtain ⟨g,diag⟩ := strict_bound_of_interval_avoidance avoid
  obtain ⟨i,hi⟩ := cover g
  have lt : ∀ᶠ n in ((q i).val : Filter ℕ), f i n < g n := diag i
  obtain ⟨_,hl,le⟩ := (lt.and hi).exists
  exact hl.not_ge le

namespace ADMod
variable (ha : ADMod J A) (hj : Admissible J) (fs : FSigma J)
    (pos : Positive (generatedMod J A) Y)
include ha hj fs pos

theorem not_intervalSolution_iff (q : ι → FreeUltra) (f : ι → ℕ → ℕ)
    (few : #(range q) < 𝔠) :
    ¬ IntervalSolution (generatedMod J A) Y q f ↔
      ∀ g : ℕ → ℕ, ∃ i, g ≤ᶠ[((q i).val : Filter ℕ)] f i := by
  refine ⟨fun none g => ?_,not_intervalSolution_of_cover⟩
  by_contra fail
  apply none
  refine (ha.interval_avoidance_iff hj fs pos q f few).mpr ⟨g,fun i => ?_⟩
  have out : ∀ᶠ n in ((q i).val : Filter ℕ), ¬ g n ≤ f i n :=
    Ultrafilter.compl_mem_iff_notMem.mpr (fun h => fail ⟨i,h⟩)
  exact out.mono fun _ h => (lt_of_not_ge h).le

theorem intervalSolution_of_lt_covDfin (q : ι → FreeUltra) (f : ι → ℕ → ℕ)
    (size : #ι < covDfin) : IntervalSolution (generatedMod J A) Y q f := by
  have few : #(range q) < 𝔠 := mk_range_le.trans_lt
    (size.trans_le (covDfin_le_dominatingNumber.trans dominating_le_continuum))
  by_contra none
  exact size.not_ge (covDfin_le_of_ultraCover q f
    ((ha.not_intervalSolution_iff hj fs pos q f few).mp none))

theorem covDfin_isLeast_interval_failure :
    IsLeast {κ : Cardinal.{0} | ∃ (I : Type) (q : I → FreeUltra) (f : I → ℕ → ℕ),
      #I = κ ∧ ¬ IntervalSolution (generatedMod J A) Y q f} covDfin := by
  constructor
  · obtain ⟨I,q,f,eq,cover⟩ := covDfin_isLeast_ultraCover.1
    exact ⟨I,q,f,eq,not_intervalSolution_of_cover cover⟩
  rintro _ ⟨I,q,f,rfl,none⟩
  exact le_of_not_gt fun lt => none (ha.intervalSolution_of_lt_covDfin hj fs pos q f lt)

theorem covDfin_eq_continuum_iff_interval :
    covDfin = 𝔠 ↔ ∀ (I : Type) (q : I → FreeUltra) (f : I → ℕ → ℕ),
      #I < 𝔠 → IntervalSolution (generatedMod J A) Y q f := by
  refine ⟨fun eq I q f size => ha.intervalSolution_of_lt_covDfin hj fs pos q f
    (size.trans_eq eq.symm),fun all => ?_⟩
  apply le_antisymm (covDfin_le_dominatingNumber.trans dominating_le_continuum)
  obtain ⟨I,q,f,eq,none⟩ := (ha.covDfin_isLeast_interval_failure hj fs pos).1
  exact le_of_not_gt fun lt => none (all I q f (eq.trans_lt lt))

/-- If there are few distinct ultrafilters, failure is already witnessed by
the tests on one of them. -/
theorem cofinal_fiber_of_interval_failure (q : ι → FreeUltra) (f : ι → ℕ → ℕ)
    (few : #(range q) < covDfin) (none : ¬ IntervalSolution (generatedMod J A) Y q f) :
    ∃ p ∈ range q, Order.cof (Germ (p.val : Filter ℕ) ℕ) ≤ #{i | q i = p} ∧
      IsCofinal (range fun i : {i // q i = p} => (f i.val : Germ (p.val : Filter ℕ) ℕ)) := by
  have small := few.trans_le (covDfin_le_dominatingNumber.trans dominating_le_continuum)
  exact ultraCover_cofinal_fiber q f ((ha.not_intervalSolution_iff hj fs pos q f small).mp none) few

theorem interval_failure_fixed_iff (p : FreeUltra) (f : ι → ℕ → ℕ) :
    ¬ IntervalSolution (generatedMod J A) Y (fun _ => p) f ↔
      IsCofinal (range fun i => (f i : Germ (p.val : Filter ℕ) ℕ)) := by
  have sub : (range fun _ : ι => p) ⊆ {p} := by
    rintro _ ⟨_,rfl⟩
    exact mem_singleton _
  have few : #(range fun _ : ι => p) < 𝔠 :=
    (le_aleph0_iff_set_countable.mpr ((finite_singleton _).subset sub).countable).trans_lt
      aleph0_lt_continuum
  rw [isCofinal_germ_range_iff]
  exact ha.not_intervalSolution_iff hj fs pos (fun _ => p) f few

theorem cof_germ_isLeast_interval_failure (p : FreeUltra) :
    IsLeast {κ : Cardinal.{0} | ∃ (I : Type) (f : I → ℕ → ℕ),
      #I = κ ∧ ¬ IntervalSolution (generatedMod J A) Y (fun _ => p) f}
      (Order.cof (Germ (p.val : Filter ℕ) ℕ)) := by
  constructor
  · obtain ⟨I,f,eq,cover⟩ := (cof_germ_isLeast (p.val : Filter ℕ)).1
    exact ⟨I,f,eq,not_intervalSolution_of_cover (q := fun _ => p) (f := f) cover⟩
  rintro _ ⟨I,f,rfl,none⟩
  exact (Order.cof_le ((ha.interval_failure_fixed_iff hj fs pos p f).mp none)).trans mk_range_le

end ADMod

end InfinitaryCombinatorics.MADTheory
