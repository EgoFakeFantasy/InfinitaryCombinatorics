import InfinitaryCombinatorics.MAD.MarkedCopies
import InfinitaryCombinatorics.MAD.ClosedRationalMAD

/-!
# The original marked points form a relatively closed copy of the rationals

The same compact copy works inside every intermediate trace family on
the common infinite set. Its entire old part is closed there, and each of
its points is approached by the marks at other finite inputs.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Filter Topology

theorem preperfect_finiteOnes : Preperfect FiniteOnes := by
  rw [preperfect_iff_nhds]
  intro x hx U hU
  obtain ⟨V,sub,op,mem⟩ := mem_nhds_iff.mp hU
  obtain ⟨r,inside⟩ := Invariants.Cichon.cylinder_inside op mem
  have fin : {n | x n = true}.Finite := hx
  obtain ⟨b,hb⟩ := fin.bddAbove
  let j := max r (b + 1)
  let y (i : ℕ) := if i = j then true else x i
  refine ⟨y,⟨sub (inside ?_),?_⟩,?_⟩
  · intro i hi
    exact ite_eq_right (hi.trans_le (le_max_left _ _)).ne
  · apply (fin.insert j).subset
    intro i hi
    by_cases eq : i = j
    · exact Or.inl eq
    exact Or.inr ((show y i = x i from ite_eq_right eq).symm.trans hi)
  intro eq
  have bit : x j = true := by rw [← eq]; simp [y]
  exact (lt_of_lt_of_le (Nat.lt_succ_self b) (le_max_right r (b + 1))).not_ge
    (hb (show j ∈ {n | x n = true} from bit))

/-- The witness is exactly the set of all images of finite inputs,
regarded as a subspace of E. -/
theorem closed_rat_of_finiteOnes {E : Set (ℕ → Bool)}
    {f : (ℕ → Bool) → ℕ → Bool} (cf : Continuous f) (inj : Function.Injective f)
    (test : ∀ x, f x ∈ E ↔ x ∈ FiniteOnes) :
    ∃ W : Set E, Subtype.val '' W = f '' FiniteOnes ∧ IsClosed W ∧ W.Countable ∧
      W.Nonempty ∧ Preperfect W ∧ Nonempty (W ≃ₜ ℚ) := by
  let W := (Subtype.val : E → (ℕ → Bool)) ⁻¹' range f
  have image : Subtype.val '' W = f '' FiniteOnes := by
    apply Subset.antisymm
    · rintro _ ⟨p,⟨x,eq⟩,rfl⟩
      exact ⟨x,(test x).mp (eq.symm ▸ p.property),eq⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨f x,(test x).mpr hx⟩,mem_range_self x,rfl⟩
  have cl : IsClosed W := (cf.isClosedEmbedding inj).isClosed_range.preimage continuous_subtypeVal
  have count : W.Countable := by
    apply ((countable_finiteOnes.image f).preimage Subtype.val_injective).mono
    intro p hp
    change p.val ∈ f '' FiniteOnes
    rw [← image]
    exact mem_image_of_mem _ hp
  have ne : W.Nonempty := by
    have zero : (fun _ : ℕ => false) ∈ FiniteOnes := by simp [FiniteOnes]
    exact ⟨⟨_,(test _).mpr zero⟩,mem_range_self _⟩
  have perf : Preperfect W := by
    rw [preperfect_iff_nhds]
    intro p hp U hu
    obtain ⟨x,eq⟩ := hp
    have hx : x ∈ FiniteOnes := (test x).mp (eq.symm ▸ p.property)
    obtain ⟨V,sub,op,mem⟩ := mem_nhds_iff.mp hu
    obtain ⟨B,ob,rfl⟩ := isOpen_induced_iff.mp op
    have inside : f x ∈ B := eq.symm ▸ (show p.val ∈ B from mem)
    obtain ⟨y,⟨hy,fin⟩,ne'⟩ := preperfect_iff_nhds.mp preperfect_finiteOnes x hx _
      ((ob.preimage cf).mem_nhds inside)
    let q : E := ⟨f y,(test y).mpr fin⟩
    exact ⟨q,⟨sub (show q ∈ Subtype.val ⁻¹' B from hy),mem_range_self y⟩,
      fun h => ne' (inj ((congrArg Subtype.val h).trans eq.symm))⟩
  exact ⟨W,image,cl,count,ne,perf,
    homeomorph_rat_of_countable_crowded IsEmbedding.subtypeVal count ne perf⟩

namespace MarkedTraceCopies
variable {K : Type} [TopologicalSpace K] {T R H B : Set (Set ℕ)} {mark : T → K}
    (P : MarkedTraceCopies T R H mark)

/-- This includes both the detecting family and the full family of traces. -/
theorem closed_rat_between (lo : T ⊆ B) (hi : B ⊆ R) (i : ℕ → Bool) :
    ∃ W : Set (adCodes {s ∈ B | P.D ⊆ s}), Subtype.val '' W = P.φ i '' FiniteOnes ∧
      IsClosed W ∧ W.Countable ∧ W.Nonempty ∧ Preperfect W ∧ Nonempty (W ≃ₜ ℚ) := by
  apply closed_rat_of_finiteOnes (P.continuous i) (P.injective i)
  intro x
  change ({n | P.φ i x n = true} ∈ B ∧ P.D ⊆ {n | P.φ i x n = true}) ↔ _
  exact ⟨fun h => (P.exact_trace i x).mp (hi h.1),
    fun hx => ⟨lo ((P.original i x).mpr hx),P.common i x⟩⟩

theorem not_completely_baire_between (lo : T ⊆ B) (hi : B ⊆ R) :
    ¬ ∀ F : Set (adCodes {s ∈ B | P.D ⊆ s}), IsClosed F → BaireSpace F := by
  intro baire
  obtain ⟨W,_,cl,count,ne,perf,_⟩ := P.closed_rat_between lo hi (fun _ => false)
  exact ScatteredCountableClosed.of_closed_baire baire W cl count ne perf

end MarkedTraceCopies
end InfinitaryCombinatorics.MADTheory
