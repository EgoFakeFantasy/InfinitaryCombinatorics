import InfinitaryCombinatorics.Forcing.RandomSplitting
import InfinitaryCombinatorics.Forcing.RandomDistinct
import InfinitaryCombinatorics.Forcing.RandomCounting
import InfinitaryCombinatorics.Forcing.SplittingValues

/-! In a random product, 𝔟 and 𝔡 keep their ground values while
𝔰 = ℵ₁ and 𝔯 = 𝔠 = κ. The concrete instance uses κ = 2^𝔠
in the ground universe to obtain strict separation without CH. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Random.Product
open MeasureTheory MeasurableSpace ProbabilityTheory Cichon
open scoped ENNReal

variable {I : Type}

theorem splitting (big : ℵ₁ ≤ #I) :
    DominatingValue InfiniteName (fun _ => True) (splits (B := Algebra I)) ℵ₁ :=
  StrongSplitting.splitting (splitter := splitter) (fun {_} => few_unsplit) big

theorem reaping (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    BoundingValue InfiniteName (fun _ => True) (splits (B := Algebra I)) #I :=
  StrongSplitting.reaping (splitter := splitter) (fun {_} => few_unsplit) big
    (count_sequences (size (aleph0_lt_aleph_one.le.trans big) pow) pow)

theorem continuum (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    (∀ i j : I, i ≠ j →
      (⨆ n, (real i n ⊓ (real j n)ᶜ) ⊔ (real j n ⊓ (real i n)ᶜ)) = ⊤) ∧
    #(ℕ → Algebra I) ≤ #I :=
  ⟨fun _ _ ne => distinct ne,count_sequences (size (aleph0_lt_aleph_one.le.trans big) pow) pow⟩

theorem separation :
    ∃ I : Type, #I = 2 ^ 𝔠 ∧ dominatingNumber < #I ∧ Nontrivial (Algebra I) ∧
      ChainCondition ℵ₁ (Algebra I) ∧
      (∀ i j : I, i ≠ j →
        (⨆ n, (real i n ⊓ (real j n)ᶜ) ⊔ (real j n ⊓ (real i n)ᶜ)) = ⊤) ∧
      #(ℕ → Algebra I) ≤ #I ∧
      BoundingValue PartitionName PartitionName (leStar (B := Algebra I)) boundingNumber ∧
      DominatingValue PartitionName PartitionName (leStar (B := Algebra I)) dominatingNumber ∧
      DominatingValue InfiniteName (fun _ => True) (splits (B := Algebra I)) ℵ₁ ∧
      BoundingValue InfiniteName (fun _ => True) (splits (B := Algebra I)) #I := by
  let I := Set (𝔠 : Cardinal).ord.ToType
  have eq : #I = 2 ^ 𝔠 := by simp only [I,mk_set,mk_ord_toType]
  have lt : 𝔠 < #I := (cantor _).trans_eq eq.symm
  have big : ℵ₁ ≤ #I := aleph_one_le_continuum.trans lt.le
  have pow : #I ^ ℵ₀ = #I := by
    rw [eq,← power_mul,mul_eq_max aleph0_le_continuum le_rfl,
      max_eq_left aleph0_le_continuum]
  obtain ⟨nt,b,d⟩ := values (prob I)
  exact ⟨I,eq,dominating_le_continuum.trans_lt lt,nt,(ccc _).completion,
    (continuum big pow).1,(continuum big pow).2,b,d,splitting big,reaping big pow⟩

end Random.Product

end InfinitaryCombinatorics.Forcing
