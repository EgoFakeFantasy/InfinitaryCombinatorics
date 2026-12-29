import InfinitaryCombinatorics.MAD.SmallPackets
import InfinitaryCombinatorics.MAD.Happy
import InfinitaryCombinatorics.MAD.ModuloUltrafilter

/-!
# Thinning a positive set after adjoining almost disjoint generators

Density of small sets for a P-ideal transfers through adjoining an
arbitrary almost disjoint family. Applied to a test with bounded finite
witnesses, one can make the image small under any prescribed map.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal

variable {J L : SetIdeal ℕ} {A : Set (Set ℕ)}

/-- No definability, size or maximality condition on the family is needed. -/
theorem DenseSmall.generated (dense : DenseSmall J L) (hj : Admissible J)
    (pi : PIdeal L) (ha : ADMod J A) :
    DenseSmall (generatedMod J A) L := by
  intro X pos
  let B := supportMod J A X
  rcases B.finite_or_infinite with few | many
  · have live : Positive J (X \ ⋃₀ B) := fun sm =>
      pos ((generatedMod_small _ _ _).mpr ⟨B,few,fun _ m => m.1,sm⟩)
    obtain ⟨Y,sub,big,small⟩ := dense _ live
    refine ⟨Y,sub.trans sdiff_subset,?_,small⟩
    intro bad
    apply big
    apply J.subset_small (ha.supportMod_covers (s := Y) bad)
    intro x hx
    refine ⟨hx,?_⟩
    rintro ⟨a,hit,mem⟩
    exact (sub hx).2 ⟨a,⟨hit.1,fun sm => hit.2
      (J.subset_small sm fun _ m => ⟨(sub m.1).1,m.2⟩)⟩,mem⟩
  let e : ℕ ↪ B := many.natEmbedding B
  choose Y sub big small using fun i => dense _ (e i).property.2
  obtain ⟨Z,sm,cover⟩ := pi Y small
  refine ⟨X ∩ Z,inter_subset_left,?_,L.subset_small sm fun _ m => m.2⟩
  intro bad
  have inj : Function.Injective (fun i => (e i).val) :=
    Subtype.val_injective.comp e.injective
  apply infinite_range_of_injective inj
  apply (ha.supportMod_finite (s := X ∩ Z) bad).subset
  rintro _ ⟨i,rfl⟩
  refine ⟨(e i).property.1,(big i).mono_almost hj ?_⟩
  exact (cover i).subset fun _ m =>
    ⟨m.1,fun z => m.2 ⟨⟨(sub i m.1).1,z⟩,(sub i m.1).2⟩⟩

/-- For a P⁺ test it suffices to handle finite-to-one maps. A positive
fibre settles the problem. Otherwise thin the domain first. -/
theorem dense_image_of_finiteToOne (hj : Admissible J) (plus : PositivePseudointersections J)
    (hl : Admissible L)
    (dense : ∀ p : ℕ → ℕ, FiniteToOne p → DenseSmall J (L.restrictAlong p))
    (p : ℕ → ℕ) : DenseSmall J (L.restrictAlong p) := by
  classical
  intro X pos
  by_cases fibers : ∀ b, J.Small (· ∈ (X ∩ p ⁻¹' {b} : Set ℕ))
  · obtain ⟨Z,inc,live,fin⟩ := thin_small_fibers hj plus p pos fibers
    let q (i) := if i ∈ Z then p i else i
    have fto : FiniteToOne q := by
      apply (finiteToOne_iff _).mpr
      intro b
      apply ((fin b).insert b).subset
      intro x hx
      change q x = b at hx
      by_cases m : x ∈ Z
      · have eq : p x = b := by simpa [q,m] using hx
        exact mem_insert_of_mem _ ⟨m,eq⟩
      have eq : x = b := by simpa [q,m] using hx
      exact mem_insert_iff.mpr (Or.inl eq)
    obtain ⟨Y,sub,big,small⟩ := dense q fto _ live
    refine ⟨Y,sub.trans inc,big,(small_restrictAlong_iff _ _ _).mpr ?_⟩
    rw [show p '' Y = q '' Y from image_congr fun i m => by simp [q,sub m]]
    exact (small_restrictAlong_iff _ _ _).mp small
  push Not at fibers
  obtain ⟨b,live⟩ := fibers
  refine ⟨X ∩ p ⁻¹' {b},inter_subset_left,live,(small_restrictAlong_iff _ _ _).mpr ?_⟩
  exact L.subset_small (hl.2 b) fun _ m =>
    image_preimage_subset _ _ (image_mono inter_subset_right m)

theorem ADMod.dense_image (ha : ADMod J A) (hj : Admissible J)
    (test : BoundedBlockers J) (hl : Admissible L) (ht : Tall L) (pi : PIdeal L)
    (p : ℕ → ℕ) : DenseSmall (generatedMod J A) (L.restrictAlong p) := by
  intro X pos
  have proper : (generatedMod J A).IsProper :=
    fun sm => pos ((generatedMod J A).subset_small sm fun _ _ => trivial)
  exact dense_image_of_finiteToOne (generatedMod_admissible hj proper)
    (ha.generatedMod_pPlus hj test.fsigma.positivePseudointersections) hl
    (fun q fto => (test.dense_image hl ht pi q).generated hj (pi.restrictAlong fto) ha)
    p X pos

/-- Even an arbitrary restriction to a positive set cannot receive a
Katětov reduction from a tall admissible P-ideal. -/
theorem ADMod.not_katetov_localize_of_boundedBlockers
    (ha : ADMod J A) (hj : Admissible J) (test : BoundedBlockers J)
    (hl : Admissible L) (ht : Tall L) (pi : PIdeal L)
    {X : Set ℕ} (pos : Positive (generatedMod J A) X) :
    ¬ Katetov L ((generatedMod J A).localize (· ∈ X)) := by
  rintro ⟨p,map⟩
  obtain ⟨Y,sub,big,sm⟩ := ha.dense_image hj test hl ht pi p X pos
  exact big ((generatedMod J A).subset_small (map _ ((small_restrictAlong_iff _ _ _).mp sm))
    fun _ m => ⟨mem_image_of_mem p m,sub m⟩)

/-- Arbitrary overlapping blocks, including infinite blocks, are allowed. -/
theorem ADMod.width_small_image {C : ℕ → Set ℕ} (ha : ADMod (blockWidth C) A)
    (hl : Admissible L) (ht : Tall L) (pi : PIdeal L) (p : ℕ → ℕ) :
    DenseSmall (generatedMod (blockWidth C) A) (L.restrictAlong p) := by
  intro X pos
  have proper : (blockWidth C).IsProper := fun sm => pos
    (le_generatedMod _ _ _ ((blockWidth C).subset_small sm fun _ _ => trivial))
  exact ha.dense_image (blockWidth_admissible proper) (blockWidth_boundedBlockers C)
    hl ht pi p X pos

end InfinitaryCombinatorics.MADTheory
