import InfinitaryCombinatorics.Forcing.MadBranchCodes

/-!
# Branch MAD families detect the addition of a real

Brendle–Yatabe's branch example and Theorem 2.4.5, in local Boolean
form. The implication from destruction only needs maximality. For the
other implication use the Sacks trace, not a new forcing construction.
-/
namespace InfinitaryCombinatorics.Forcing.BranchCodes
open Set Cardinal MADTheory MADTheory.BranchFans
open Sacks (Destroys Fresh)

variable {B : Type} [CompleteBooleanAlgebra B] {p : B} {A : Set (Set ℕ)}

def AddsReal (p : B) : Prop :=
  ∃ u : ℕ → Bool → B, PartitionName u ∧ Fresh u p

/-- The reverse implication requires maximality, but does not require
any branches. A name orthogonal to all old members codes a new real. -/
theorem addsReal_of_destroys (ha : MAD A)
    (h : Destroys (generatedIdeal A) p) : AddsReal p := by
  obtain ⟨w,hw,miss⟩ := h
  let u : ℕ → Bool → B := fun n b => if b then w n else (w n)ᶜ
  refine ⟨u,⟨fun n => top_unique ((sup_compl_eq_top (x := w n)).ge.trans
    (sup_le (le_iSup (u n) true) (le_iSup (u n) false))),?_⟩,?_⟩
  · intro i a b ne
    cases a <;> cases b <;> simp [u] at ne ⊢
  intro x
  rw [le_compl_iff_disjoint_right,disjoint_iff]
  by_contra ne
  let q := p ⊓ (⨅ i, u i (x i))
  let s := {i | x i = true}
  have high (i : ℕ) (hi : i ∈ s) : q ≤ w i := by
    have l : q ≤ u i (x i) := inf_le_right.trans (iInf_le _ i)
    simpa [u,show x i = true from hi] using l
  have large : s.Infinite := by
    apply infinite_of_forall_exists_gt
    intro n
    obtain ⟨j,hj⟩ := compatible_piece (show q ≠ ⊥ from ne)
      (inf_le_left.trans (hw.trans (iInf_le _ (n+1))))
    obtain ⟨l,pos⟩ := positive_inf_join hj
    refine ⟨j,?_,l⟩
    change x j = true
    by_contra neg
    have h : q ≤ u j (x j) := inf_le_right.trans (iInf_le _ j)
    have k : q ≤ (w j)ᶜ := by simpa [u,neg] using h
    exact pos (disjoint_iff.mp (le_compl_iff_disjoint_right.mp k))
  obtain ⟨a,m,hit⟩ := ha.2 _ large
  have low : q ≤ finiteOn w a := inf_le_left.trans (miss a (inIdeal_of_mem m))
  rw [finiteOn_eq] at low
  have yes : q ≤ meetValue w a := by
    refine le_iInf fun n => ?_
    obtain ⟨i,hi,gt⟩ := hit.exists_gt n
    refine le_iSup_of_le i (le_iSup_of_le gt.le ?_)
    simpa [checkSubset,hi.2] using high i hi.1
  exact ne (bot_unique ((le_inf low yes).trans_eq compl_inf_eq_bot))

theorem iff_of_trace (ha : MAD A)
    (red : SetIdeal.Katetov (generatedIdeal A) Sacks.trace) :
    Destroys (generatedIdeal A) p ↔ AddsReal p := by
  refine ⟨addsReal_of_destroys ha,?_⟩
  rintro ⟨u,hu,fresh⟩
  exact Sacks.from_new_real (generated_admissible ha.1) red hu fresh

theorem iff_of_borel (ha : MAD A) {Y : Set Sacks.Space}
    (sub : Y ⊆ adCodes A) (hY : MeasurableSet Y) (big : ¬ Y.Countable) :
    Destroys (generatedIdeal A) p ↔ AddsReal p :=
  iff_of_trace ha (borel ha.1.2 sub hY big)

theorem destroys_iff (ha : MAD A) (sub : branches ⊆ A) :
    Destroys (generatedIdeal A) p ↔ AddsReal p :=
  iff_of_trace ha (branches_reduction ha.1.2 sub)

theorem sacks_destroys (ha : MAD A) (sub : branches ⊆ A) :
    Destroys (generatedIdeal A) (⊤ : Sacks.Algebra) :=
  (destroys_iff ha sub).mpr ⟨Sacks.digit,Sacks.branch,fun x => by
    rw [Sacks.new_real,compl_bot]⟩

theorem zfc :
    ∃ A, MAD A ∧ #A = 𝔠 ∧ ¬ PlusRamsey A ∧
      ∀ (B : Type) [CompleteBooleanAlgebra B] (p : B),
        Destroys (generatedIdeal A) p ↔ AddsReal p := by
  obtain ⟨A,ha,sz,h,_,sub⟩ := zfc_example
  exact ⟨A,ha,sz,h,fun _ _ _ => destroys_iff ha sub⟩

end InfinitaryCombinatorics.Forcing.BranchCodes
