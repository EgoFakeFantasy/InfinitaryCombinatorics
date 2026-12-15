import InfinitaryCombinatorics.Forcing.RandomBounding
import InfinitaryCombinatorics.Forcing.SmallCCC
import InfinitaryCombinatorics.Invariants.Null
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-! A random real on the existing Cichoń probability space. Row zero
has independent fair bits. Both outcomes occur infinitely often on
each infinite ground set, so this row is a splitting real. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Random
open MeasureTheory
open scoped ENNReal

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

open MeasurableSpace Cichon Filter

theorem size (μ : Measure X) [CountablyGenerated X] : #(Poset μ) ≤ 𝔠 := by
  have h := cardinal_measurableSet_le_continuum (s := range (natGeneratingSequence X))
    (mk_range_le.trans (mk_nat.le.trans aleph0_le_continuum))
  rw [generateFrom_natGeneratingSequence] at h
  exact (mk_le_mk_of_subset (show {s | MeasurableSet s ∧ μ s ≠ 0} ⊆
    {s | MeasurableSet s} from fun _ hs => hs.1)).trans h

abbrev Algebra := Completion (Poset law)

theorem continuum :
    (∀ x y : ℕ → ℕ, x ≠ y →
      (⨅ n, relationValue (· = ·) (checkName Algebra x n) (checkName Algebra y n)) = ⊥) ∧
      #{v : ℕ → ℕ → Algebra | PartitionName v} ≤ 𝔠 :=
  (ccc law).continuum (size law)

def bit (b : Bool) (n : ℕ) : Set (ℕ → Bool) := {x | x (Nat.pair 0 n) = b}

theorem bit_meas (b n) : MeasurableSet (bit b n) :=
  by
    have e : Measurable (fun x : ℕ → Bool => x (Nat.pair 0 n)) := measurable_pi_apply _
    exact e (measurableSet_singleton b)

noncomputable def splitter (n : ℕ) : Algebra := value law (bit true n)

theorem constant_null {S : Set ℕ} (h : S.Infinite) (b : Bool) :
    law {x | ∀ k ∈ S, x (Nat.pair 0 k) = b} = 0 := by
  have half : coin (Nat.pair 0 0) {true} = miss 0 := by
    rw [row_probability]
    norm_num [chance,miss]
  have fair (i : ℕ) : coin (Nat.pair 0 i) {b} = miss 0 := by
    cases b
    · rw [row_probability]; rfl
    rw [row_probability,← half,row_probability]
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto' (miss_decay 0)
  intro m
  obtain ⟨F,sub,card⟩ := h.exists_subset_card_eq m
  let e : ℕ ↪ ℕ := ⟨Nat.pair 0,fun _ _ he => (Nat.pair_eq_pair.mp he).2⟩
  refine (measure_mono (μ := law) (t := Set.pi (↑(F.map e)) (fun _ => {b})) ?_).trans ?_
  · intro x hx i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hi
    exact hx k (sub hk)
  unfold law
  rw [Measure.infinitePi_pi coin (fun _ _ => measurableSet_singleton _),Finset.prod_map]
  change (∏ i ∈ F, coin (Nat.pair 0 i) {b}) ≤ _
  simp [fair,card]

theorem hits {S : Set ℕ} (h : S.Infinite) (b : Bool) :
    infiniteValue (fun n => checkSubset Algebra S n ⊓ value law (bit b n)) = ⊤ := by
  refine infiniteValue_iff.mpr fun k => ?_
  let A := S \ {n | n < k}
  have infA : A.Infinite := h.diff (finite_lt_nat k)
  let U := ⋃ i : A, bit b i.val
  have m : MeasurableSet U := MeasurableSet.iUnion fun i : A => bit_meas b i.val
  have null : law Uᶜ = 0 := by
    refine measure_mono_null ?_ (constant_null infA (!b))
    intro x hx n hn
    have ne : x (Nat.pair 0 n) ≠ b := fun e => hx (mem_iUnion.mpr ⟨⟨n,hn⟩,e⟩)
    cases b
    · exact Bool.eq_true_of_not_eq_false ne
    exact Bool.eq_false_of_not_eq_true ne
  have total : value law U = ⊤ := by
    apply compl_eq_bot.mp
    rw [← value_compl m]
    exact (value_bot m.compl).mpr null
  unfold U at total
  rw [value_union (fun i : A => bit_meas b i.val)] at total
  refine top_unique (total.ge.trans (iSup_le fun i =>
    le_iSup_of_le i.val (le_iSup_of_le (le_of_not_gt i.property.2) ?_)))
  exact le_inf (by simp [checkSubset,i.property.1]) le_rfl

theorem splits_ground {S : Set ℕ} (h : S.Infinite) :
    splits (checkSubset Algebra S) splitter = ⊤ := by
  have neg (n) : (splitter n)ᶜ = value law (bit false n) := by
    have e : (bit true n)ᶜ = bit false n := by
      ext x
      simp [bit]
    rw [← e,value_compl (bit_meas true n)]
    rfl
  unfold splits
  simp_rw [neg]
  exact top_unique (le_inf (hits h true).ge (hits h false).ge)

end Random

end InfinitaryCombinatorics.Forcing
