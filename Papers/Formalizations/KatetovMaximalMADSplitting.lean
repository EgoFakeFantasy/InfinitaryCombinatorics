import Formalizations.KatetovMaximalMADSplitting.Construction
import Formalizations.KatetovMaximalMADSplitting.FinalRecursionSize
import InfinitaryCombinatorics.MAD.Abundance
import InfinitaryCombinatorics.Forcing.CohenSplitting

/-!
# Katětov-maximal MAD families from the splitting number

The two existence results are separate: the countable-label tree uses
`s = aleph₁`, and the small-active-map tree uses `s = b`. Both constructions
use actual finite-error increasing-map monoids, reduced images, sparse
selection and a continuum-long recursion. These are Katětov maximal
families, not Katětov greatest (top) families.

The Cohen-name endpoint is provided by the native Boolean forcing library,
and the final corollary below makes the fresh-coordinate support criterion
explicit. It does not assert an arbitrary-model syntactic internalization
of the entire host combinatorial proof.
-/

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set Cardinal MADTheory SetIdeal Invariants
open scoped InfinitaryCombinatorics.Forcing

def Conclusion (A : Set (Set ℕ)) : Prop :=
  MAD A ∧ CompletelySeparable A ∧ WeaklyTight A ∧ KatetovUniform A ∧
    KatetovMaximal A ∧ #A = 𝔠


/-- The manuscript's single-member witness formulation of weak tightness,
derived from the native finite-ideal-cover formulation. -/
theorem weaklyTight_member_witness {A : Set (Set ℕ)} (hA : WeaklyTight A)
    (X : ℕ → Set ℕ) (hX : ∀ n, ¬ InIdeal A (X n)) :
    ∃ a ∈ A, {n | (X n ∩ a).Infinite}.Infinite := by
  classical
  obtain ⟨B,hB,hHit⟩ := hA.2 X hX
  obtain ⟨F,hF,hFA,hcover⟩ := hB
  by_contra! h
  have hAll : (⋃ a ∈ F,{n | (X n ∩ a).Infinite}).Finite :=
    hF.biUnion (fun a ha => h a (hFA ha))
  apply hHit
  apply hAll.subset
  intro n hn
  by_contra hh
  have hFin : (⋃ a ∈ F, X n ∩ a).Finite :=
    hF.biUnion (fun a ha => not_infinite.mp (fun he => hh (mem_iUnion₂.mpr ⟨a,ha,he⟩)))
  apply hn
  exact (hFin.union hcover).subset (fun z hz => by
    by_cases hm : z ∈ ⋃ a ∈ F,a
    · obtain ⟨a,ha,hza⟩ := mem_iUnion₂.mp hm
      exact Or.inl (mem_iUnion₂.mpr ⟨a,ha,hz.1,hza⟩)
    · exact Or.inr ⟨hz.2,hm⟩)

theorem conclusion_of_recursion {E : SIndex → Set ℕ}
    {addOk : Stage E → Stage E → Prop} (S : StepInterface E addOk)
    (B : RecursionBudget E addOk) : ∃ A, Conclusion A := by
  obtain ⟨A,hcard,hcs,hwt,hu,hm⟩ := continuum_recursion_endpoint S B
  exact ⟨A,hcs.mad,hcs,hwt,hu,hm,hcard⟩

/-- Main theorem, with no bounding-number or continuum-regularity assumption. -/
theorem katetov_maximal_of_s_eq_aleph_one (hs : R0.splittingNumber = ℵ₁) :
    ∃ A : Set (Set ℕ), Conclusion A := by
  obtain ⟨E,Epos,Ecol⟩ := joint_splitters
  exact conclusion_of_recursion (countableStepInterface hs Epos Ecol)
    (fixedBudget E ℵ₀ le_rfl aleph0_lt_continuum)

/-- Supplement, including the genuinely wider case s = b < c. When s = c,
regularity of b supplies the needed limit-stage budget. -/
theorem katetov_maximal_of_s_eq_b (hsb : R0.splittingNumber = boundingNumber) :
    ∃ A : Set (Set ℕ), Conclusion A := by
  obtain ⟨E,hE⟩ := wholeBlockBank_of_b_eq_s hsb.symm
  have hs : R0.splittingNumber ≤ 𝔠 := by simpa only [two_power_aleph0] using splittingNumber_le_continuum
  rcases hs.lt_or_eq with hlt|heq
  · exact conclusion_of_recursion (highStepInterface_LE hsb.symm hE)
      (fixedBudget E R0.splittingNumber aleph0_lt_splittingNumber.le hlt)
  · have hreg : (𝔠 : Cardinal.{0}).IsRegular := (hsb.symm.trans heq) ▸ boundingNumber_regular
    have hStep : StepInterface E (fun b a => b.CardAddedLT a 𝔠) := by
      simpa only [← heq] using highStepInterface hsb.symm hE
    exact conclusion_of_recursion hStep (regularBudget E hreg)

/-- The direct statement of the main existence theorem. -/
theorem exists_katetov_maximal_splitting (h : R0.splittingNumber = ℵ₁ ∨
    R0.splittingNumber = boundingNumber) :
    ∃ A : Set (Set ℕ), MAD A ∧ CompletelySeparable A ∧ WeaklyTight A ∧
      KatetovUniform A ∧ KatetovMaximal A ∧ #A = 𝔠 := by
  rcases h with hs|hs
  · exact katetov_maximal_of_s_eq_aleph_one hs
  · exact katetov_maximal_of_s_eq_b hs

/-- The support criterion used in an ordinary finite-condition Cohen extension:
only countably many coordinates fail to split any particular infinite set. -/
theorem splitting_eq_aleph_one_of_countable_exceptions {I : Type} (hI : ℵ₁ ≤ #I)
    (r : I → Set ℕ) (h : ∀ X : Set ℕ, X.Infinite → {i | ¬ R0.Splits (r i) X}.Countable) :
    R0.splittingNumber = ℵ₁ := by
  obtain ⟨S,hS,miss⟩ := Forcing.Cohen.one_outside hI
  have hsplit : R0.Splitting (r '' S) := by
    intro X hX
    obtain ⟨i,hi,hgood⟩ := miss _ (h X hX)
    exact ⟨r i,mem_image_of_mem r hi,not_not.mp hgood⟩
  exact le_antisymm ((R0.splittingNumber_le hsplit).trans (mk_image_le.trans hS))
    (aleph_one_le_iff.mpr aleph0_lt_splittingNumber)

/-- The direct combinatorial consequence of the Cohen support criterion,
with the full simultaneous conclusion rather than just existence. -/
theorem katetov_maximal_of_countable_exceptions {I : Type} (hI : ℵ₁ ≤ #I)
    (r : I → Set ℕ) (h : ∀ X : Set ℕ, X.Infinite → {i | ¬ R0.Splits (r i) X}.Countable) :
    ∃ A : Set (Set ℕ), Conclusion A :=
  katetov_maximal_of_s_eq_aleph_one (splitting_eq_aleph_one_of_countable_exceptions hI r h)

/-- The specific native Cohen Boolean-name support theorem, on the actual
finite-condition completion, not a hand-supplied abstract assertion. -/
theorem cohen_name_countable_exceptions {I : Type} {v : ℕ → Forcing.Cohen.Algebra I}
    (hv : Forcing.InfiniteName v) :
    {i | Forcing.splits v (Forcing.Cohen.splitter i) ≠ ⊤}.Countable :=
  Forcing.Cohen.few_unsplit hv

theorem cohen_splitting_value {I : Type} (hI : ℵ₁ ≤ #I) :
    Forcing.DominatingValue Forcing.InfiniteName (fun _ => True)
      (Forcing.splits (B := Forcing.Cohen.Algebra I)) ℵ₁ :=
  Forcing.Cohen.splitting hI

end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
