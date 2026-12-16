import InfinitaryCombinatorics.Forcing.Boolean.Cover
import InfinitaryCombinatorics.Forcing.Boolean.Truth
import InfinitaryCombinatorics.Forcing.BaireNames

/-! Eventual domination as a bounded formula of the Project language.
The assignment supplies the graph of the first real, the strict upper
region of the second real and the family of tails. No slot contains
the Boolean value of eventual domination. -/

noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC.SetTheory.Definitional.Project
universe u

section Bounded
variable {B I : Type u} [CompleteBooleanAlgebra B] {n : Nat}

/-- An arbitrary witness may be a mixture of several entries of the family. -/
theorem exists_family (ρ : Assignment B n) (p : Formula 1 (n+1)) (f : I → Name B) :
    (⨆ x, Name.mem x (family f) ⊓ value (ρ.push x) p) =
      ⨆ i, value (ρ.push (f i)) p := by
  apply le_antisymm
  · refine iSup_le fun x => ?_
    rw [mem_family, iSup_inf_eq]
    exact iSup_le fun i => le_iSup_of_le i (body_congr ρ p x (f i))
  · refine iSup_le fun i => le_iSup_of_le (f i) (le_inf ?_ le_rfl)
    rw [mem_family]
    exact le_iSup_of_le i (by simp)

theorem forall_family (ρ : Assignment B n) (p : Formula 1 (n+1)) (f : I → Name B) :
    (⨅ x, Name.mem x (family f) ⇨ value (ρ.push x) p) =
      ⨅ i, value (ρ.push (f i)) p := by
  apply le_antisymm
  · refine le_iInf fun i => (iInf_le _ (f i)).trans ?_
    have ht : Name.mem (f i) (family f) = ⊤ := by
      rw [mem_family]
      exact top_unique (le_iSup_of_le i (by simp))
    rw [ht, top_himp]
  · refine le_iInf fun x => le_himp_iff.mpr ?_
    rw [mem_family, inf_iSup_eq]
    refine iSup_le fun i => ?_
    rw [inf_comm, Name.symm x (f i)]
    exact (inf_le_inf_left _ (iInf_le _ i)).trans (body_congr ρ p (f i) x)

end Bounded

namespace Eventually
variable {B : Type} [CompleteBooleanAlgebra B]

/-- The tag (n,a) belongs to this name exactly when w(n) < a. -/
def above (w : ℕ → ℕ → B) : Name B :=
  Name.subset fun p : ℕ × ℕ => ⨆ b, ⨆ _ : ¬ p.2 ≤ b, w p.1 b

def tail (B : Type) [CompleteBooleanAlgebra B] (k : ℕ) : Name B :=
  family fun p : {p : ℕ × ℕ // k ≤ p.1} => Name.tag p.val

def params (v w : ℕ → ℕ → B) : Assignment B 3 :=
  (args (Name.subset fun p : ℕ × ℕ => v p.1 p.2) (above w)).push (family (tail B))

/-- x cannot belong to both the graph of v and the region above w. -/
def safe : Formula 1 5 :=
  .neg (.conj (.mem (.bound 0) (.bound 3)) (.mem (.bound 0) (.bound 4)))

def onTail : Formula 1 4 :=
  .forallE (.imp (.mem (.bound 0) (.bound 1)) safe)

def formula : Formula 1 3 :=
  .existsE (.conj (.mem (.bound 0) (.bound 1)) onTail)

theorem tail_value (v w : ℕ → ℕ → B) (k : ℕ) :
    value ((params v w).push (tail B k)) onTail =
      ⨅ n ≥ k, relationValue (· ≤ ·) (v n) (w n) := by
  let ρ := (params v w).push (tail B k)
  let f := fun p : {p : ℕ × ℕ // k ≤ p.1} => Name.tag (B := B) p.val
  change (⨅ x, Name.mem x (family f) ⇨ value (ρ.push x) safe) = _
  rw [forall_family]
  change (⨅ p : {p : ℕ × ℕ // k ≤ p.1},
    (Name.mem (Name.tag p.val) (Name.subset fun q : ℕ × ℕ => v q.1 q.2) ⊓
      Name.mem (Name.tag p.val) (above w))ᶜ) = _
  simp only [above, Name.mem_subset, inf_iSup_eq, compl_iSup, relationValue]
  exact le_antisymm
    (le_iInf fun n => le_iInf fun hn => le_iInf fun a =>
      iInf_le _ (⟨(n,a),hn⟩ : {p : ℕ × ℕ // k ≤ p.1}))
    (le_iInf fun p => (iInf_le _ p.val.1).trans
      ((iInf_le _ p.property).trans (iInf_le _ p.val.2)))

/-- The equality holds even before imposing the partition laws. -/
theorem formula_value (v w : ℕ → ℕ → B) :
    value (params v w) formula = leStar v w := by
  change (⨆ t, Name.mem t (family (tail B)) ⊓ value ((params v w).push t) onTail) = _
  rw [exists_family]
  exact iSup_congr (tail_value v w)

end Eventually
end InfinitaryCombinatorics.Forcing.Boolean
