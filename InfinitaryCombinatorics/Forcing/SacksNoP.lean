import InfinitaryCombinatorics.Forcing.RandomNoP
import InfinitaryCombinatorics.MAD.SacksTraceKB
import InfinitaryCombinatorics.MAD.Katetov
import InfinitaryCombinatorics.Invariants.Null

/-!
# Single-step random preservation implies Sacks preservation

Brendle–Guzmán–Hrušák–Raghavan, Proposition 30(3–4), Sacks parts.
Use the injective presentation of the Sacks reduction from the existing
trace API. The labelled prefixes of a branch give an infinite set at
*every* path. Each old small set hits infinitely often on countably many
paths at most, hence on a null set for the fixed atomless probability.
There is no requirement that the ideal of countable branch hits be Borel.
-/
namespace InfinitaryCombinatorics.Forcing.Sacks
open Set SetIdeal MeasureTheory MADTheory Invariants.Cichon

abbrev TestAlgebra := Completion (Random.Poset law)

namespace ReadTrace
variable (f : List Bool → ℕ)

def patchAt (i : ℕ) := {x : Space | ∃ n, f (PiNat.res x n) = i}

theorem open_patch (i) : IsOpen (patchAt f i) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨n,rfl⟩
  refine ⟨PiNat.cylinder x n,?_,PiNat.isOpen_cylinder _ _ _,PiNat.self_mem_cylinder _ _⟩
  intro y m
  rw [PiNat.cylinder_eq_res] at m
  exact ⟨n,congrArg f m⟩

theorem visits_of_recur (s : Set ℕ) :
    Random.Hits.recur (patchAt f) s ⊆ visits (f ⁻¹' s) := by
  intro x h n
  obtain ⟨b,l⟩ := ((finite_lt_nat n).image (fun i => f (PiNat.res x i))).bddAbove
  obtain ⟨i,⟨inS,k⟩,m,e⟩ := mem_iUnion₂.mp (mem_iInter.mp h (b+1))
  refine ⟨m,le_of_not_gt fun small => k ?_,show f (PiNat.res x m) ∈ s from e.symm ▸ inS⟩
  exact Nat.lt_succ_of_le (l ⟨m,small,e⟩)

theorem recur_all (inj : Function.Injective f) :
    Random.Hits.recur (patchAt f) univ = univ := by
  apply eq_univ_of_forall
  intro x
  have i : Function.Injective (fun n => f (PiNat.res x n)) := by
    intro n m e
    simpa only [PiNat.res_length] using congrArg List.length (inj e)
  apply mem_iInter.mpr
  intro n
  obtain ⟨_,⟨j,rfl⟩,l⟩ := (infinite_range_of_injective i).exists_gt n
  exact mem_iUnion₂.mpr ⟨_,⟨mem_univ _,not_lt.mpr l.le⟩,j,rfl⟩

theorem law_null {s : Set Space} (c : s.Countable) : law s = 0 := by
  letI : Countable s := c.to_subtype
  apply measure_mono_null (t := ⋃ x : s, {x.val}) ?_ (measure_iUnion_null fun x =>
    (show law {x.val} = 0 from null_admissible.2 x.val))
  exact fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,rfl⟩

end ReadTrace

variable {J : SetIdeal ℕ}

theorem random_destroyer (hj : Admissible J) (red : Katetov J trace) :
    ∃ w : ℕ → TestAlgebra, ⊤ ≤ infiniteValue w ∧
      ∀ a : Set ℕ, J.Small (· ∈ a) → ⊤ ≤ finiteOn w a := by
  obtain ⟨f,fi,e⟩ := (trace_iff_injective hj).mp red
  let E := ReadTrace.patchAt f
  have m (i) : MeasurableSet (E i) := (ReadTrace.open_patch f i).measurableSet
  let w (i) := Random.value law (E i)
  have v (s : Set ℕ) : Random.value law (Random.Hits.recur E s) = meetValue w s := by
    exact (Random.Hits.value_recur law m (v := w) (p := ⊤)
      (fun i => (top_inf_eq _).symm) s).trans (top_inf_eq _)
  refine ⟨w,?_,?_⟩
  · have r : meetValue w univ = infiniteValue w := by
      unfold meetValue
      refine congrArg infiniteValue ?_
      funext i
      simp only [Pi.inf_apply,checkSubset,Set.mem_univ,if_true]
      exact inf_top_eq _
    rw [← r,← v,show Random.Hits.recur E univ = univ from ReadTrace.recur_all f fi,
      Random.value_top]
  intro a ha
  have z : law (Random.Hits.recur E a) = 0 :=
    ReadTrace.law_null ((trace_small.mp (e a ha)).mono (ReadTrace.visits_of_recur f a))
  rw [finiteOn_eq,← v,(Random.value_bot (Random.Hits.measurable_recur m _)).mpr z,compl_bot]

/-- It suffices to preserve J for the canonical probability in the null API. -/
theorem of_random (hj : Admissible J)
    (h : ∀ w : ℕ → TestAlgebra, ⊤ ≤ infiniteValue w →
      (∀ a : Set ℕ, J.Small (· ∈ a) → ⊤ ≤ finiteOn w a) → (⊤ : TestAlgebra) = ⊥)
    {p : Algebra} {v : ℕ → Algebra} (inf : p ≤ infiniteValue v)
    (miss : ∀ a : Set ℕ, J.Small (· ∈ a) → p ≤ finiteOn v a) : p = ⊥ := by
  by_contra nz
  obtain ⟨w,l,g⟩ := random_destroyer hj (trace_reduction nz inf miss)
  exact null_proper ((Random.value_bot MeasurableSet.univ).mp
    ((Random.value_top law).trans (h w l g)))

variable {p : Algebra} {v : ℕ → Algebra}

theorem noP_orthogonal_bot (hj : Admissible J) (n : NoPEnvelope J)
    (inf : p ≤ infiniteValue v) (miss : ∀ a : Set ℕ, J.Small (· ∈ a) → p ≤ finiteOn v a) :
    p = ⊥ := of_random hj (fun _ i m => Random.noP_orthogonal_bot n i m) inf miss

theorem square_no_orthogonal (hj : Admissible J) (n : BorelSquareLike J)
    (inf : p ≤ infiniteValue v) (miss : ∀ a : Set ℕ, J.Small (· ∈ a) → p ≤ finiteOn v a) :
    p = ⊥ := of_random hj (fun _ i m => Random.square_no_orthogonal n i m) inf miss

theorem preserves_noP_mad {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A)
    (h : NoPEnvelope (generatedIdeal A)) (inf : p ≤ infiniteValue v)
    (miss : ∀ a ∈ A, p ≤ finiteOn v a) :
    p = ⊥ := noP_orthogonal_bot (generated_admissible ha) h inf
      (fun _ e => finiteOn_ideal e miss)

theorem square_preserves_mad {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A)
    (h : FiniteSquareLike (generatedIdeal A)) (inf : p ≤ infiniteValue v)
    (miss : ∀ a ∈ A, p ≤ finiteOn v a) :
    p = ⊥ := preserves_noP_mad ha h.noPEnvelope inf miss

end InfinitaryCombinatorics.Forcing.Sacks
