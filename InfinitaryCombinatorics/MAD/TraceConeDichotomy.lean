import InfinitaryCombinatorics.MAD.MarkedRationals

/-!
# A single cone for all enlargements of a splitting family

Choose the common set before specifying the larger family of traces.
On this cone, each enlargement either has full size or contains a
relatively closed copy of the rationals. In particular, a completely
Baire enlargement on this cone has full size.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal

variable {T : Set (Set ℕ)}

theorem trace_cone_dichotomy (split : R0.Splitting T) :
    ∃ D : Set ℕ, D.Infinite ∧ ∀ B : Set (Set ℕ), T ⊆ B →
      #{s ∈ B | D ⊆ s} = 𝔠 ∨
        ∃ W : Set (adCodes {s ∈ B | D ⊆ s}), IsClosed W ∧ W.Countable ∧
          W.Nonempty ∧ Preperfect W ∧ Nonempty (W ≃ₜ ℚ) := by
  let mark (_ : T) := false
  obtain ⟨D,_,_,inf,cf,inj,cg,all,old⟩ := marked_common_of_splitting split mark
  refine ⟨D,inf,fun B incl => ?_⟩
  have le : #{s ∈ B | D ⊆ s} ≤ 𝔠 := by
    simpa only [mk_set,mk_nat,two_power_aleph0] using mk_set_le {s ∈ B | D ⊆ s}
  rcases le.eq_or_lt with eq | small
  · exact Or.inl eq
  right
  have empty : #(∅ : Set (Set ℕ)) < 𝔠 :=
    (countable_empty (α := Set ℕ)).le_aleph0.trans_lt aleph0_lt_continuum
  obtain ⟨P,eq⟩ := marked_copies_of_common mark incl inf small empty cf inj cg all old
  obtain ⟨W,_,cl,count,ne,perf,rat⟩ := P.closed_rat_between incl Subset.rfl (fun _ => false)
  rw [← eq]
  exact ⟨W,cl,count,ne,perf,rat⟩

theorem full_trace_cone_of_closed_baire (split : R0.Splitting T) :
    ∃ D : Set ℕ, D.Infinite ∧ ∀ B : Set (Set ℕ), T ⊆ B →
      (∀ F : Set (adCodes {s ∈ B | D ⊆ s}), IsClosed F → BaireSpace F) →
      #{s ∈ B | D ⊆ s} = 𝔠 := by
  obtain ⟨D,inf,test⟩ := trace_cone_dichotomy split
  refine ⟨D,inf,fun B incl baire => ?_⟩
  rcases test B incl with eq | ⟨W,cl,count,ne,perf,_⟩
  · exact eq
  exact (ScatteredCountableClosed.of_closed_baire baire W cl count ne perf).elim

end InfinitaryCombinatorics.MADTheory
