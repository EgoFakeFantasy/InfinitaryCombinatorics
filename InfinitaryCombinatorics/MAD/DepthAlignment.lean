import InfinitaryCombinatorics.Invariants.Classical
import InfinitaryCombinatorics.MAD.VietorisFI
import InfinitaryCombinatorics.MAD.UltraPseudo

/-!
# Aligning simultaneous depth bounds below the dominating number

For each finite family, iterate a nondecreasing envelope starting at the
argument of the diagonal function. This absorbs any finite initial segment
on which the proposed bounds on successive depths may have failed.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants

namespace DepthAlignment

variable {ι : Type} (h : ι → ℕ → ℕ)

private def envelope (F : Finset ι) (a : ℕ) : ℕ → ℕ
  | 0 => a
  | j+1 => max a (F.sup fun b => (Finset.range (envelope F a j + 2)).sup (h b))

private theorem envelope_start (F : Finset ι) (a j : ℕ) :
    a ≤ envelope h F a j := by
  cases j with
  | zero => exact le_rfl
  | succ j => exact le_max_left _ _

private theorem failure_bound {l : ℕ → ℕ} (mono : StrictMono l) {F : Finset ι}
    (fin : {i | ∀ b ∈ F, h b (l i + 1) ≤ l (i+1)}.Finite) :
    EventuallyLE l (fun n => envelope h F n n) := by
  obtain ⟨N,cap⟩ := fin.bddAbove
  refine ⟨l (N+1),fun n hn => ?_⟩
  suffices bound : ∀ j, l j ≤ envelope h F n j from bound n
  intro j
  induction j with
  | zero => exact (mono.monotone (Nat.zero_le _)).trans hn
  | succ j ih =>
    by_cases le : j ≤ N
    · exact ((mono.monotone (Nat.succ_le_succ le)).trans hn).trans (envelope_start h F n _)
    have fail : ¬ ∀ b ∈ F, h b (l j + 1) ≤ l (j+1) := fun ok => le (cap ok)
    push Not at fail
    obtain ⟨b,hb,lt⟩ := fail
    rw [envelope]
    refine lt.le.trans (le_max_of_le_right ?_)
    exact le_trans (Finset.le_sup (f := h b) (Finset.mem_range.mpr
      (show l j + 1 < envelope h F n j + 2 by omega)))
      (Finset.le_sup (f := fun b => (Finset.range (envelope h F n j + 2)).sup (h b)) hb)

/-- Each finite set of requirements holds at infinitely many gaps of one sequence. -/
theorem simultaneous (size : #ι < dominatingNumber) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ F : Finset ι,
      {i | ∀ b ∈ F, h b (l i + 1) ≤ l (i+1)}.Infinite := by
  have small : #(Finset ι) < dominatingNumber := by
    rcases finite_or_infinite ι with fin | inf
    · let _ := Fintype.ofFinite ι
      exact (mk_lt_aleph0 _).trans (aleph0_lt_boundingNumber.trans_le bounding_le_dominating)
    rwa [mk_finset_of_infinite]
  let d (F : Finset ι) (n : ℕ) := envelope h F n n
  obtain ⟨g,hg⟩ := small_not_dominating (D := range d) (mk_range_le.trans_lt small)
  let l : ℕ → ℕ := Nat.rec (g 0) (fun i m => max (m + 1) (g (i+1)))
  have mono : StrictMono l := strictMono_nat_of_lt_succ fun i =>
    (Nat.lt_succ_self (l i)).trans_le (le_max_left _ _)
  have bound : EventuallyLE g l := ⟨0,fun i _ => by
    cases i with
    | zero => exact le_rfl
    | succ _ => exact le_max_right _ _⟩
  exact ⟨l,mono,fun F fin =>
    hg _ (mem_range_self F) (bound.trans (failure_bound h mono fin))⟩

/-- One free ultrafilter witnesses the gap inequalities simultaneously. -/
theorem exists_free (size : #ι < dominatingNumber) :
    ∃ l : ℕ → ℕ, StrictMono l ∧
      ∃ q : FreeUltra, ∀ b, {i | h b (l i + 1) ≤ l (i+1)} ∈ q.val := by
  classical
  obtain ⟨l,mono,good⟩ := simultaneous h size
  let T (b : ι) := {i | h b (l i + 1) ≤ l (i+1)}
  have cent : R0.Centered (T '' univ) := by
    intro F sub fin _
    obtain ⟨B,_,hb,rfl⟩ := fin.exists_subset_finite_image_eq sub
    refine (good hb.toFinset).mono ?_
    intro i hi
    refine mem_iInter₂.mpr ?_
    rintro _ ⟨b,m,rfl⟩
    exact hi b (hb.mem_toFinset.mpr m)
  obtain ⟨p,hp,large⟩ := centered_free_extension cent
  exact ⟨l,mono,⟨p,hp⟩,fun b => large _ (mem_image_of_mem _ (mem_univ b))⟩

end DepthAlignment
end InfinitaryCombinatorics.MADTheory
