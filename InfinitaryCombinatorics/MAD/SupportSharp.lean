import InfinitaryCombinatorics.MAD.SupportThreshold

/-!
# Sharpness of the compact partition bound

In a minimum compact partition of Baire space, label each point by the
unique piece containing it. Both the hit tests and the finite containment
tests are closed. Thus singleton supports already attain the lower bound
for arbitrary finite supports on Polish spaces.
-/

namespace InfinitaryCombinatorics.MADTheory

open Set Cardinal Invariants

/-- Singleton supports on Baire space realize the compact partition number. -/
theorem exists_singleton_support_compactPartitionNumber :
    ∃ (E : Type) (S : (ℕ → ℕ) → Set E),
      (∀ p, (S p).Finite ∧ (S p).Nonempty ∧ (S p).Subsingleton) ∧
      (∀ e, IsGδ {p | e ∈ S p}) ∧
      (∀ F : Set E, F.Finite → IsFσSet {p | S p ⊆ F}) ∧
      #(⋃ p, S p) = compactPartitionNumber := by
  obtain ⟨A,hA,hcard⟩ := exists_minimum_compactPartition
  let S (p : ℕ → ℕ) := {a ∈ A | p ∈ a}
  have ne (p : ℕ → ℕ) : (S p).Nonempty := by
    obtain ⟨a,ha,hp⟩ := mem_sUnion.mp (show p ∈ ⋃₀ A by rw [hA.2.2]; exact mem_univ _)
    exact ⟨a,ha,hp⟩
  have one (p : ℕ → ℕ) : (S p).Subsingleton := by
    rintro a ⟨ha,hpa⟩ b ⟨hb,hpb⟩
    by_contra hab
    exact disjoint_left.mp (hA.2.1 ha hb hab) hpa hpb
  have closed (a : Set (ℕ → ℕ)) : IsClosed {p | a ∈ S p} := by
    by_cases ha : a ∈ A
    · simpa [S,ha] using (hA.1 a ha).2.isClosed
    · simp [S,ha]
  refine ⟨Set (ℕ → ℕ),S,fun p => ⟨(one p).finite,ne p,one p⟩,
    fun a => (closed a).isGδ,?_,?_⟩
  · intro F hF
    have eq : {p | S p ⊆ F} = ⋃ a ∈ F, {p | a ∈ S p} := by
      ext p
      constructor
      · intro h
        obtain ⟨a,ha⟩ := ne p
        exact mem_iUnion₂.mpr ⟨a,h ha,ha⟩
      · intro h b hb
        obtain ⟨a,ha,hpa⟩ := mem_iUnion₂.mp h
        rw [one p hb hpa]
        exact ha
    rw [eq, isFσSet_iff_isGδ_compl]
    exact (hF.isClosed_biUnion (f := fun a => {p | a ∈ S p})
      (fun a _ => closed a)).isOpen_compl.isGδ
  · have eq : (⋃ p, S p) = A := by
      ext a
      constructor
      · intro h
        obtain ⟨p,hp⟩ := mem_iUnion.mp h
        exact hp.1
      · intro ha
        obtain ⟨p,hp⟩ := (hA.1 a ha).1
        exact mem_iUnion.mpr ⟨p,ha,hp⟩
    rw [eq]
    exact hcard

/-- Among all finite support maps on Polish spaces with Gδ hit tests and
Fσ finite containment tests, the least uncountable number of labels is
the compact partition number. -/
theorem isLeast_compactPartitionNumber_support :
    IsLeast {κ : Cardinal.{0} | ℵ₀ < κ ∧
      ∃ (P E : Type) (_ : TopologicalSpace P) (_ : PolishSpace P) (S : P → Set E),
        (∀ p, (S p).Finite) ∧ (∀ e, IsGδ {p | e ∈ S p}) ∧
        (∀ F : Set E, F.Finite → IsFσSet {p | S p ⊆ F}) ∧ #(⋃ p, S p) = κ}
      compactPartitionNumber := by
  constructor
  · obtain ⟨E,S,hS,hh,hf,he⟩ := exists_singleton_support_compactPartitionNumber
    have hu := aleph0_lt_boundingNumber.trans_le
      (bounding_le_dominating.trans dominatingNumber_le_compactPartitionNumber)
    exact ⟨hu,(ℕ → ℕ),E,inferInstance,inferInstance,S,fun p => (hS p).1,hh,hf,he⟩
  · rintro κ ⟨hu,P,E,t,hP,S,hS,hh,hf,rfl⟩
    exact compactPartitionNumber_le_support S hS hh hf (fun h => hu.not_ge h.le_aleph0)

end InfinitaryCombinatorics.MADTheory
