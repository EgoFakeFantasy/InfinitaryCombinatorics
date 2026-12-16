import InfinitaryCombinatorics.MAD.RandomMillerRecursion
import InfinitaryCombinatorics.Forcing.MadMillerUnbounded
import InfinitaryCombinatorics.Invariants.Cichon
import InfinitaryCombinatorics.Invariants.MAD

/-!
# Random-indestructible, Miller-destructible MADs

Brendle–Yatabe Theorem 3.6.1. The preservation and destruction
statements are for one and the same family. Miller destruction is
exhibited on a nonzero Boolean piece. The random law is the actual
one in the library. This is not an iteration preservation theorem.
-/

namespace InfinitaryCombinatorics.Forcing.Random.MillerSeparation

open Set MeasureTheory Cardinal SetIdeal Invariants Invariants.Cichon Filter Topology
open scoped ENNReal NNReal
noncomputable section


open MADTheory

theorem short_seed (e : ℕ ≃ List ℕ) :
    ∃ A, R0.AlmostDisjoint A ∧ #A < 𝔠 ∧
      ∀ a ∈ A, MadMiller.trace.Small (· ∈ e '' a) := by
  let r (n : ℕ) := range fun k : ℕ => e.symm [n,k]
  have inj : Function.Injective r := by
    intro i j eq
    have h : e.symm [i,0] ∈ r j := eq ▸ (show e.symm [i,0] ∈ r i from ⟨0,rfl⟩)
    obtain ⟨k,hk⟩ := h
    exact (List.cons.inj (e.symm.injective hk)).1.symm
  refine ⟨range r,⟨infinite_range_of_injective inj,?_,?_⟩,
    (mk_range_le.trans_eq mk_nat).trans_lt aleph0_lt_continuum,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact infinite_range_of_injective (fun _ _ eq =>
      (List.cons.inj (List.cons.inj (e.symm.injective eq)).2).1)
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ diff
    apply finite_empty.subset
    rintro x ⟨⟨k,rfl⟩,⟨l,he⟩⟩
    exact (diff (congrArg r (List.cons.inj (e.symm.injective he)).1.symm)).elim
  · rintro _ ⟨i,rfl⟩
    refine ⟨fun _ => 0,fun x hx => ?_⟩
    obtain ⟨n,hn,y,⟨k,rfl⟩,eq⟩ := hx 3
    rw [e.apply_symm_apply] at eq
    have len := congrArg List.length eq
    rw [MadMiller.path_length] at len
    simp only [List.length_cons,List.length_nil] at len
    omega

theorem destroyed {A : Set (Set ℕ)} (e : ℕ ≃ List ℕ) (h : MAD A)
    (g : ∀ a ∈ A, MadMiller.trace.Small (· ∈ e '' a)) :
    ∃ w : ℕ → MadMiller.Algebra, InfiniteName w ∧
      (⨅ a : A, finiteOn w a.val) ≠ ⊥ := by
  have red : Katetov (generatedIdeal A) MadMiller.trace := by
    refine ⟨e.symm,katetovMap_generated_iff.mpr ⟨fun i => ?_,fun a ha => ?_⟩⟩
    · change MadMiller.trace.Small (· ∈ e.symm ⁻¹' {i})
      rw [← e.image_eq_preimage_symm,image_singleton]
      exact MadMiller.trace_admissible.2 _
    · rw [← e.image_eq_preimage_symm]
      exact g a ha
  by_contra! no
  exact (MadMiller.mad_iff_trace h).mp no red

/-- The same MAD and its actual Boolean-name witnesses, with no CH
assumption and no changes to the underlying orders. -/
theorem separation (add : additivity nullIdeal = 𝔠) :
    ∃ A : Set (Set ℕ), MAD A ∧ #A = 𝔠 ∧
      (∀ v : ℕ → Algebra, ∀ p : Algebra, p ≤ infiniteValue v →
        (∀ a ∈ A, p ≤ finiteOn v a) → p = ⊥) ∧
      ∃ w : ℕ → MadMiller.Algebra, InfiniteName w ∧
        (⨅ a : A, finiteOn w a.val) ≠ ⊥ := by
  classical
  letI : Denumerable (List ℕ) := Denumerable.ofEncodableOfInfinite (List ℕ)
  let e := (Denumerable.eqv (List ℕ)).symm
  obtain ⟨A,ha,sm,g⟩ := short_seed e
  obtain ⟨D,_,hd,hit,guarded⟩ := construct add e ha sm g
  refine ⟨D,hd,le_antisymm ?_ ?_,hit.preserves,destroyed e hd guarded⟩
  · exact (mk_set_le _).trans_eq mk_set_nat
  · exact add.ge.trans (add_null_le_add_category.trans
      (add_category_le_b.trans (boundingNumber_le_mad_card hd)))

end
end InfinitaryCombinatorics.Forcing.Random.MillerSeparation
