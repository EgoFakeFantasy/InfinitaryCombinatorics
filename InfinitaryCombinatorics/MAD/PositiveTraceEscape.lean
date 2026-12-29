import InfinitaryCombinatorics.Filters.Preservation
import InfinitaryCombinatorics.MAD.CommonSeedThreshold

/-!
# Finite-intersection refinements from infinitely many positive traces

The old family is ordinary almost disjoint. Truncate its rows using
Fin, independently of the ideal in which positivity is needed. Only
the final pseudointersection is taken with that positivity condition.
For finite support one can remove the support and localize.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set

theorem PIdeal.localize {J : SetIdeal ℕ} (hp : PIdeal J) (X : Set ℕ) :
    PIdeal (J.localize (· ∈ X)) := by
  intro s small
  obtain ⟨b,hb,sub⟩ := hp (fun n => s n ∩ X) small
  refine ⟨b ∪ Xᶜ,J.subset_small hb fun _ h => h.1.resolve_right
    (fun out => out h.2),fun n => ?_⟩
  apply (sub n).subset
  exact fun _ h => ⟨⟨h.1,of_not_not fun out => h.2 (Or.inr out)⟩,
    fun mem => h.2 (Or.inl mem)⟩

end InfinitaryCombinatorics.SetIdeal

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal SetIdeal Invariants
variable {A : Set (Set ℕ)} {J : SetIdeal ℕ} {X : Set ℕ}

theorem escape_infinite_mod_support (ha : ADFamily A) (size : #A < boundingNumber)
    (hj : Admissible J) (hp : PositivePseudointersections J)
    (many : (supportMod J A X).Infinite) :
    ∃ Y ⊆ X, Positive J Y ∧ Y ∈ Orthogonal A := by
  let u : ℕ ↪ supportMod J A X := many.natEmbedding _
  let e : ℕ ↪ A := ⟨fun n => ⟨(u n).val,(u n).property.1⟩,
    fun _ _ h => u.injective (Subtype.ext (congrArg (fun x : A => x.val) h))⟩
  obtain ⟨g,thin⟩ := ((adMod_fin A).mpr ha).truncate_rows finite_pIdeal
    (bounding_of_card_lt size) e
  let D (n) := (e n).val \ Iio (g n)
  let T (m : ℕ) := X ∩ ⋃ n ≥ m, D n
  have dec : Antitone T := by
    rintro i j le x ⟨hx,mem⟩
    obtain ⟨n,hn,hit⟩ := mem_iUnion₂.mp mem
    exact ⟨hx,mem_iUnion₂.mpr ⟨n,le.trans hn,hit⟩⟩
  have pos (n) : Positive J (T n) := by
    have good : Positive J (X ∩ (e n).val) := (u n).property.2
    intro small
    apply good.minus (hj.finite_small (finite_lt_nat (g n)))
    exact J.subset_small small fun _ h =>
      ⟨h.1.1,mem_iUnion₂.mpr ⟨n,le_rfl,h.1.2,h.2⟩⟩
  obtain ⟨Y,hy,sub⟩ := hp T dec pos
  refine ⟨Y ∩ X,inter_subset_right,?_,fun a hm => ?_⟩
  · intro small
    apply hy.minus (hj.finite_small (sub 0))
    apply J.subset_small small
    rintro x ⟨mem,out⟩
    have inside : x ∈ T 0 := of_not_not fun miss => out ⟨mem,miss⟩
    exact ⟨mem,inside.1⟩
  obtain ⟨m,old⟩ := thin a hm
  have fin : ((⋃ n ≥ m, D n) ∩ a).Finite := old
  apply ((sub m).union fin).subset
  rintro x ⟨⟨mem,_⟩,am⟩
  by_cases inside : x ∈ T m
  · exact Or.inr ⟨inside.2,am⟩
  exact Or.inl ⟨mem,inside⟩

/-- In the remaining case the restricted ideal contains the entire
old family. A positive orthogonal set there is sufficient. -/
theorem escape_of_localized_small_family (ha : ADFamily A) (size : #A < boundingNumber)
    (hj : Admissible J) (hp : PositivePseudointersections J)
    (escape : ∀ Z : Set ℕ, Positive J Z → SmallFamily (J.localize (· ∈ Z)) A →
      ∃ Y ∈ Orthogonal A, Positive (J.localize (· ∈ Z)) Y)
    (pos : Positive (generatedMod J A) X) :
    ∃ Y ⊆ X, Positive J Y ∧ Y ∈ Orthogonal A := by
  rcases (supportMod J A X).finite_or_infinite with fin | many
  · let Z := X \ ⋃₀ supportMod J A X
    have live : Positive J Z :=
      fun hs => pos ((generatedMod_small J A X).mpr ⟨_,fin,fun _ h => h.1,hs⟩)
    have small : SmallFamily (J.localize (· ∈ Z)) A := by
      intro a hm
      change J.Small (· ∈ (a ∩ Z : Set ℕ))
      by_contra bad
      have mem : a ∈ supportMod J A X :=
        ⟨hm,fun hs => bad (J.subset_small hs fun _ h => ⟨h.2.1,h.1⟩)⟩
      exact bad (J.subset_small J.empty_small fun _ h => h.2.2 ⟨a,mem,h.1⟩)
    obtain ⟨Y,thin,hy⟩ := escape Z live small
    exact ⟨Y ∩ Z,fun _ h => h.2.1,hy,
      fun a hm => (thin a hm).subset fun _ h => ⟨h.1.1,h.2⟩⟩
  exact escape_infinite_mod_support ha size hj hp many

end InfinitaryCombinatorics.MADTheory
