import InfinitaryCombinatorics.MAD.TriangleIdeal

/-!
# Mapping triangular rows into almost disjoint columns

A generator can coincide with at most one of the selected columns.
Discard a bounded initial segment of columns containing that exception.
On the remaining triangle, every finite interval of columns has finite
trace on the generator. No condition on the map outside the triangle
is needed for either conclusion.
-/

namespace InfinitaryCombinatorics.MADTheory.BlockRows
open Set SetIdeal

theorem triangle_columns {𝓐 : Set (Set ℕ)} {L : ℕ → Set ℕ} {u : ℕ → ℕ}
    (ha : ADFamily 𝓐) (inj : Function.Injective L) (mem : ∀ i, L i ∈ 𝓐)
    (mono : (⋃ k, Triangular.C k).InjOn u)
    (lands : ∀ k i : ℕ, i ≤ k → u (Nat.pair k i) ∈ L i) (a : Set ℕ) (ma : a ∈ 𝓐) :
    Triangular.W.Small (· ∈ (u ⁻¹' a : Set ℕ)) := by
  obtain ⟨d,apart⟩ : ∃ d : ℕ, ∀ i ≥ d, L i ≠ a := by
    by_cases h : ∃ j, L j = a
    · obtain ⟨j,hj⟩ := h
      exact ⟨j+1,fun i hi eq => (show j < i from hi).ne (inj (hj.trans eq.symm))⟩
    exact ⟨0,fun i _ eq => h ⟨i,eq⟩⟩
  let s := (u ⁻¹' a ∩ ⋃ k, Triangular.C k) ∩ Triangular.A d
  have hs : (chainPIdeal Triangular.A).Small (· ∈ s) := by
    apply (chainPIdeal_small _ _).mpr
    intro m
    have fin : (⋃ i ∈ Ico d m, a ∩ L i).Finite :=
      (finite_Ico d m).biUnion fun i hi => ha.2 a ma (L i) (mem i) (apart i hi.1).symm
    have sub : s \ Triangular.A m ⊆ ⋃ k, Triangular.C k := fun _ h => h.1.1.2
    apply Set.Finite.of_finite_image (f := u) _ (mono.mono sub)
    apply fin.subset
    rintro _ ⟨x,⟨⟨⟨hx,inside⟩,hd⟩,out⟩,rfl⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp inside
    obtain ⟨i,le,rfl⟩ := hk
    have lo : d ≤ i := by simpa [Triangular.A] using hd
    have hi : i < m := lt_of_not_ge fun h => out (by simpa [Triangular.A] using h)
    exact mem_iUnion₂.mpr ⟨i,⟨lo,hi⟩,hx,lands k i le⟩
  unfold Triangular.W
  refine (generatedMod_small _ _ _).mpr ⟨{s},finite_singleton _,singleton_subset_iff.mpr hs,?_⟩
  rw [sUnion_singleton]
  obtain ⟨r,hr⟩ := Triangular.compl_small d
  refine ⟨r,fun k => ?_⟩
  change ((u ⁻¹' a \ s) ∩ Triangular.C k).encard ≤ (r : ENat)
  refine (encard_le_encard ?_).trans (hr k)
  exact fun _ h => ⟨fun hd => h.1.2 ⟨⟨h.1.1,mem_iUnion.mpr ⟨k,h.2⟩⟩,hd⟩,h.2⟩

/-- A row map pulls each uniform width bound back with the same constant. -/
theorem triangle_map {C : ℕ → Set ℕ} {u r : ℕ → ℕ}
    (mono : (⋃ k, Triangular.C k).InjOn u)
    (lands : ∀ k i : ℕ, i ≤ k → u (Nat.pair k i) ∈ C (r k)) :
    KatetovMap (blockWidth C) Triangular.W u := by
  rintro s ⟨b,bound⟩
  unfold Triangular.W
  refine le_generatedMod _ _ _ ⟨b,fun k => ?_⟩
  have maps : MapsTo u (u ⁻¹' s ∩ Triangular.C k) (s ∩ C (r k)) := by
    rintro _ ⟨hx,i,le,rfl⟩
    exact ⟨hx,lands k i le⟩
  have sub : u ⁻¹' s ∩ Triangular.C k ⊆ ⋃ j, Triangular.C j :=
    inter_subset_right.trans (subset_iUnion _ k)
  exact (encard_le_encard_of_injOn maps (mono.mono sub)).trans (bound (r k))

end InfinitaryCombinatorics.MADTheory.BlockRows
