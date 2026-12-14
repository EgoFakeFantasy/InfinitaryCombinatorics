import InfinitaryCombinatorics.Forcing.ProductReading
import InfinitaryCombinatorics.Forcing.CohenGood

/-! Cohen factors of arbitrary size preserve goodness over arbitrary
nonempty ccc ground posets, including those adding unbounded reals. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Cohen

variable {I : Type}

theorem test_representatives (U : Set (Poset I)) (c : U.Countable) :
    ∃ T : Set (Poset I), T.Countable ∧ ∀ q, ∃ t ∈ T,
      ∀ r ∈ U, Compatible t r → Compatible q r := by
  let S := ⋃ r ∈ U, (support r : Set I)
  have small : S.Countable := c.biUnion fun r _ => (support r).finite_toSet.countable
  let tr (p : Poset I) := (graph p : Set (I × ℕ)) ∩ (S ×ˢ (univ : Set ℕ))
  have count : (range tr).Countable := by
    refine (countable_setOf_finite_subset (small.prod (countable_univ (α := ℕ)))).mono ?_
    rintro _ ⟨p,rfl⟩
    exact ⟨(graph p).finite_toSet.subset inter_subset_left,inter_subset_right⟩
  choose rep eq using fun t : range tr => t.property
  haveI := count.to_subtype
  refine ⟨range rep,countable_range _,fun q => ?_⟩
  let t : range tr := ⟨tr q,mem_range_self q⟩
  refine ⟨rep t,mem_range_self _,?_⟩
  rintro r hr ⟨w,wt,wr⟩
  apply compatible
  intro i a b ha hb
  have mem : (i,a) ∈ tr (rep t) := by
    rw [eq t]
    exact ⟨ha,mem_biUnion hr (mem_support.mpr ⟨_,hb⟩),mem_univ _⟩
  exact assigns w i a b (stronger.mp wt mem.1) (stronger.mp wr hb)

theorem relative_good {P : Type} [Preorder P] [Nonempty P] (cc : CCC P)
    (I : Type) {D E : ℕ → Type} (R : ∀ n, D n → E n → Prop) :
    RelativeGood R ℵ₁ (Product.fst P (Poset I)).embed :=
  Product.relative_good_of_tests (cc.prod_knaster (knaster I)) test_representatives R

end Cohen


end InfinitaryCombinatorics.Forcing
