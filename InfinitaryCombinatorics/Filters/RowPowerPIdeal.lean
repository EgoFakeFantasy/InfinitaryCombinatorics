import InfinitaryCombinatorics.Filters.RowPower
import InfinitaryCombinatorics.Filters.Preservation

/-! The row power preserves and reflects the P-ideal property.
On row i, include the first i sets as well as a pseudounion on that
row. For a fixed input set only finitely many rows can then contribute
errors, each of which is finite. -/

namespace InfinitaryCombinatorics.SetIdeal
open Set

theorem rowPower_pIdeal (e : ℕ ≃ ℕ × ℕ) {J : SetIdeal ℕ} (hp : PIdeal J) :
    PIdeal (rowPower e J) := by
  intro s hs
  let t (i n : ℕ) := {j | e.symm (i,j) ∈ s n}
  have small (i n : ℕ) : J.Small (· ∈ t i n) := (rowPower_small e J _).mp (hs n) i
  choose a ha he using fun i => hp (t i) (small i)
  have head (i m : ℕ) : J.Small (fun j => ∃ n < m, j ∈ t i n) := by
    induction m with
    | zero => simpa using J.empty_small
    | succ m ih =>
      apply J.subset_small (J.union_small ih (small i m))
      rintro j ⟨n,hn,hj⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with h|rfl
      · exact Or.inl ⟨n,h,hj⟩
      · exact Or.inr hj
  let b : Set ℕ := {x | (e x).2 ∈ a (e x).1 ∨ ∃ n < (e x).1, x ∈ s n}
  refine ⟨b,(rowPower_small e J b).mpr (fun i => ?_),fun n => ?_⟩
  · simpa only [b,t,mem_ofPred_eq,e.apply_symm_apply] using J.union_small (ha i) (head i i)
  · apply ((finite_lt_nat (n+1)).biUnion (fun i _ =>
      (he i n).image (fun j => e.symm (i,j)))).subset
    rintro x ⟨hx,hb⟩
    have le : (e x).1 ≤ n := le_of_not_gt fun h => hb (Or.inr ⟨n,h,hx⟩)
    refine mem_iUnion₂.mpr ⟨(e x).1,Nat.lt_succ_of_le le,(e x).2,⟨?_,?_⟩,?_⟩
    · change e.symm ((e x).1,(e x).2) ∈ s n
      simpa using hx
    · exact fun h => hb (Or.inl h)
    · exact e.symm_apply_apply x

/-- Projecting to the column coordinate recovers the original ideal.
This requires neither properness nor small singletons. -/
theorem rowPower_pIdeal_iff (e : ℕ ≃ ℕ × ℕ) (J : SetIdeal ℕ) :
    PIdeal (rowPower e J) ↔ PIdeal J :=
  ⟨(rowPower_rk e J).pIdeal,rowPower_pIdeal e⟩

end InfinitaryCombinatorics.SetIdeal
