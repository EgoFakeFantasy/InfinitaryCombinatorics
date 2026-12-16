import InfinitaryCombinatorics.PCF.OrdinaryGapTransfer
import InfinitaryCombinatorics.PCF.PacketBlockGate
import InfinitaryCombinatorics.PCF.GeneratorReadoutTest
import InfinitaryCombinatorics.PCF.LawThinning

/-!
# Cross-thinning a countable family of two-way tail tests
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

/-- Intervals of any prescribed finite length, arbitrarily far out. -/
def ThickAxis (M : Set ℕ) : Prop :=
  ∀ k : ℕ, ∃ b ≥ k, ∀ r ≤ k, b+r ∈ M

/-- Neither of the two section-wise limits alone says anything about
a fast diagonal. Restrict *both* axes. On the resulting thick mesh
each test has one threshold valid on the whole rectangle. -/
theorem thick_cross_thinning (P : ℕ → ℕ → ℕ → Prop)
    (h : ∀ q, ∃ b, ∀ x ≥ b, ∃ d, ∀ y ≥ d, P q x y ∧ P q y x) :
    ∃ M N, ThickAxis M ∧ ThickAxis N ∧
      ∀ q, ∃ a, ∀ x ∈ M, a ≤ x → ∀ y ∈ N, a ≤ y → P q x y := by
  classical
  choose b hb using h
  have hh (q x) : ∃ d, b q ≤ x → ∀ y ≥ d, P q x y ∧ P q y x := by
    by_cases hx : b q ≤ x
    · obtain ⟨d,hd⟩ := hb q x hx
      exact ⟨d,fun _ => hd⟩
    exact ⟨0,fun h' => (hx h').elim⟩
  choose f hf using hh
  let F (t : ℕ) := max t ((Finset.range (t+1)).sup
    (fun q => (Finset.range (t+1)).sup (f q))) + 1
  have hF (t) : t < F t := Nat.lt_succ_of_le (le_max_left _ _)
  have hf' {q x t : ℕ} (hq : q ≤ t) (hx : x ≤ t) : f q x < F t := by
    apply Nat.lt_succ_of_le
    refine le_trans ?_ (le_max_right _ _)
    exact le_trans (Finset.le_sup (f := f q) (Finset.mem_range.mpr (Nat.lt_succ_of_le hx)))
      (Finset.le_sup (f := fun q => (Finset.range (t+1)).sup (f q))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hq)))
  let s : ℕ → ℕ := Nat.rec 0 fun i u => F (u + i)
  have hs (j) : s (j+1) = F (s j+j) := rfl
  have hsm : StrictMono s := strictMono_nat_of_lt_succ fun j =>
    lt_of_le_of_lt (Nat.le_add_right _ _) ((hF _).trans_eq (hs j).symm)
  let X (r : ℕ) := {x | ∃ i : ℕ, s (2*i+r) ≤ x ∧ x ≤ s (2*i+r)+(2*i+r)}
  have ht (r) : ThickAxis (X r) := by
    intro k
    refine ⟨s (2*k+r),le_trans (by omega : k ≤ 2*k+r) (hsm.id_le _),?_⟩
    intro z hz
    exact ⟨k,Nat.le_add_right _ _,Nat.add_le_add_left (by omega) _⟩
  refine ⟨X 0,X 1,ht 0,ht 1,fun q => ⟨max q (b q),?_⟩⟩
  have hv {x y i j : ℕ} (hxy : i < j) (hl : max q (b q) ≤ x)
      (hx : x ≤ s i+i) (hy : s j ≤ y) : P q x y ∧ P q y x := by
    have hxy' := hf' ((le_of_max_le_left hl).trans hx) hx
    exact hf _ _ (le_of_max_le_right hl) _
      (hxy'.le.trans ((hs i).symm.le.trans ((hsm.monotone hxy).trans hy)))
  rintro x ⟨i,hi,hi'⟩ hx y ⟨j,hj,hj'⟩ hy
  rcases lt_or_gt_of_ne (by omega : 2*i+0 ≠ 2*j+1) with hlt|hlt
  · exact (hv hlt hx hi' hj).1
  exact (hv hlt hy hj' hi).2

end InfinitaryCombinatorics.PCF
