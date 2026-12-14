import InfinitaryCombinatorics.Forcing.ProductRows
import InfinitaryCombinatorics.Forcing.CohenProjection
import InfinitaryCombinatorics.Forcing.CohenRelative
import InfinitaryCombinatorics.Forcing.ProductCount
import InfinitaryCombinatorics.Forcing.RelativeFamilies
import InfinitaryCombinatorics.Forcing.RandomLocalization
import InfinitaryCombinatorics.Forcing.RandomDistinct

/-! A mixed product. The first factor uses independent probability
coordinates. The second is the ground Cohen poset. We use relative
goodness only in the direction from the random algebra to the product. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace RandomCohen

abbrev Conditions (I J : Type) :=
  Random.Poset (Random.Product.prob I) × Cohen.Poset (J × ℕ)

abbrev Algebra (I J : Type) := Completion (Conditions I J)

variable {I J : Type}

theorem ccc (I J : Type) : CCC (Conditions I J) :=
  (Random.ccc _).prod_knaster (Cohen.knaster _)

theorem count (big : ℵ₀ ≤ #I) (pow : #I ^ ℵ₀ = #I) (small : #J ≤ #I) :
    #(ℕ → Algebra I J) ≤ #I :=
  count_sequences (Product.size (ccc I J) big pow (Random.Product.size big pow)
    ((Cohen.algebra_mono small).trans (Cohen.size big pow))) pow

noncomputable def real (J : Type) (i : I) (n : ℕ) : Algebra I J :=
  (Product.fst _ _).embed (Random.Product.real i n)

theorem distinct (J : Type) {i j : I} (ne : i ≠ j) :
    (⨆ n, (real J i n ⊓ (real J j n)ᶜ) ⊔ (real J j n ⊓ (real J i n)ᶜ)) = ⊤ := by
  exact map_distinct_bits
    (Product.fst (Random.Poset (Random.Product.prob I)) (Cohen.Poset (J × ℕ))).embed
    (Random.Product.distinct ne)

theorem localization_values (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) (small : #J ≤ #I)
    {h : ℕ → ℕ} (grow : ∀ i, ∃ k, ∀ n ≥ k, i < h n) :
    BoundingValue PartitionName PartitionName (tailValue (B := Algebra I J) (caught h)) ℵ₁ ∧
    DominatingValue PartitionName PartitionName (tailValue (B := Algebra I J) (caught h)) #I := by
  obtain ⟨w,hw,miss⟩ := Random.Product.localization_family I h
  have fit : Fits (caught h) h := fun _ A l => ⟨⟨A,l⟩,fun _ ha => ha⟩
  have good := Cohen.relative_good (Random.ccc (Random.Product.prob I)) (J × ℕ) (caught h)
  exact good.tail_values fit grow hw miss big pow
    (count (aleph0_lt_aleph_one.le.trans big) pow small)

/-- With κ Cohen rows the full product has enough fresh rows for
the reverse family of estimates. -/
theorem baire_values (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    BoundingValue PartitionName PartitionName (leStar (B := Algebra I I)) ℵ₁ ∧
    DominatingValue PartitionName PartitionName (leStar (B := Algebra I I)) #I := by
  refine Cohen.product_values (D := fun _ => ℕ) (E := fun _ => ℕ) (R := fun _ => (· ≤ ·))
    (h := id) (Random.ccc (Random.Product.prob I)) ?_
    (fun i => ⟨i+1,fun _ l => l⟩) (fun _ => id) (fun _ b => ⟨b+1,Nat.not_succ_le_self b⟩)
    big pow (count (aleph0_lt_aleph_one.le.trans big) pow le_rfl)
  exact fun _ F _ => ⟨F.sup id,fun _ ha => Finset.le_sup (f := id) ha⟩

theorem ed_values (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    BoundingValue PartitionName PartitionName (tailValue (B := Algebra I I) different) ℵ₁ ∧
    DominatingValue PartitionName PartitionName (tailValue (B := Algebra I I) different) #I := by
  refine Cohen.product_values (R := different) (h := id) (Random.ccc (Random.Product.prob I))
    ?_ (fun i => ⟨i+1,fun _ l => l⟩) (fun _ => id) (fun _ b => ⟨b,fun h => h rfl⟩)
    big pow (count (aleph0_lt_aleph_one.le.trans big) pow le_rfl)
  exact fun _ F _ => ⟨F.sup id + 1,fun _ ha =>
    (lt_of_le_of_lt (Finset.le_sup (f := id) ha) (Nat.lt_succ_self _)).ne⟩

theorem anti_values (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I)
    {h : ℕ → ℕ} (pos : {n | 0 < h n}.Infinite) :
    BoundingValue PartitionName PartitionName (tailValue (B := Algebra I I) (avoided h)) ℵ₁ ∧
    DominatingValue PartitionName PartitionName (tailValue (B := Algebra I I) (avoided h)) #I :=
  SlalomBlocks.transfer pos (ed_values big pow)

end RandomCohen


end InfinitaryCombinatorics.Forcing
