import Formalizations.UniversalNull.CutRange
import Formalizations.UniversalNull.RandomExt
import Formalizations.UniversalNull.BudgetSum
import Formalizations.UniversalNull.FiniteCoordinates

/-! Read the common random input as a bit name. Its cylinder tests lie
in the range of every lower algebra after simultaneous random extension. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Ω : Type u} [LinearOrder Ω]
variable {p q : Prep s Ω} {v : p.Q} {B : Completion (Joint s Ω)}
variable {Q R : Type u} [CompleteBooleanAlgebra Q] [CompleteBooleanAlgebra R]

variable (μ : Measure Bits) [IsProbabilityMeasure μ]

def wordBit (n : ℕ) : Set Bits := {x | x n = true}

theorem wordBit_meas (n : ℕ) : MeasurableSet (wordBit n) :=
  (measurableSet_singleton true).preimage (show Measurable (fun x : Bits => x n) from measurable_pi_apply n)

def inputWord (A : Type u) [CompleteBooleanAlgebra A] (n : ℕ) : Extension μ A :=
  inputEvent μ A (wordBit n)

theorem inputWord_rebase (i : CompleteLatticeHom Q R) (n : ℕ) :
    rebase μ i (inputWord μ Q n) = inputWord μ R n :=
  rebase_test i (wordBit_meas n)

theorem inputWord_low {G : Routes I} (D : Diagram s G Q) (i) (m : G.main i) (n : ℕ) :
    inputWord μ Q n ∈ (D.random μ).Low i m := by
  refine ⟨inputWord μ _ n,?_⟩
  change rebase μ (D.top i m).map (rebase μ (D.cut i).low.map (inputWord μ _ n)) = _
  rw [inputWord_rebase,inputWord_rebase]

theorem inputWord_eq (n : ℕ) :
    inputWord μ Q n = joint (μ := μ) (A := Q) (measurable_snd (wordBit_meas n)) :=
  inputEvent_eq (wordBit_meas n)

theorem inputWord_test (w : Point (Extension μ Q)) (n : ℕ) :
    w (inputEvent μ Q {y | y n = pointName (inputWord μ Q) w n}) := by
  by_cases h : w (inputWord μ Q n)
  · rw [(pointName_bit _ _ _).mpr h]
    exact h
  have e : pointName (inputWord μ Q) w n = false := by simp [pointName,h]
  have f : {y : Bits | y n = false} = (wordBit n)ᶜ := by
    ext y
    simp [wordBit]
  rw [e,f]
  have b : inputEvent μ Q (wordBit n)ᶜ = (inputWord μ Q n)ᶜ := by
    rw [inputWord_eq]
    exact inputEvent_eq (wordBit_meas n).compl
  rw [b,map_compl']
  exact h

theorem inputWord_window (W : Window) :
    inWindow (inputWord μ Q) W ≤ inputEvent μ Q (W : Set Bits) := by
  apply (trace_le _ _).mp
  rw [trace_window]
  intro w h
  let x := pointName (inputWord μ Q) w
  obtain ⟨k,r⟩ := prefix_in_window (show x ∈ W from h)
  let T (j : ℕ) := {y : Bits | y j = x j}
  have m (j) : MeasurableSet (T j) :=
    (measurable_pi_apply j) (measurableSet_singleton _)
  have a (n : ℕ) : w (inputEvent μ Q (prefixCell n x : Set Bits)) := by
    induction n with
    | zero =>
      have e : (prefixCell 0 x : Set Bits) = T 0 := by
        ext y
        exact mem_prefixCell.trans ⟨fun z => z 0 le_rfl,
          fun z j l => (Nat.eq_zero_of_le_zero l).symm ▸ z⟩
      rw [e]
      exact inputWord_test μ w 0
    | succ n ih =>
      have le : inputEvent μ Q (prefixCell n x : Set Bits) ⊓ inputEvent μ Q (T (n+1)) ≤
          inputEvent μ Q (prefixCell (n+1) x : Set Bits) := by
        apply (present μ Q).le_iff_le.mp
        rw [InfHomClass.map_inf,inputEvent_eq (prefixCell n x).isClopen.isOpen.measurableSet,
          inputEvent_eq (m _),inputEvent_eq (prefixCell (n+1) x).isClopen.isOpen.measurableSet]
        apply Eventually.of_forall
        intro z hz
        apply mem_prefixCell.mpr
        intro j l
        rcases Nat.eq_or_lt_of_le l with e|e
        · exact e.symm ▸ hz.2
        exact mem_prefixCell.mp hz.1 j (Nat.le_of_lt_succ e)
      exact (trace_le _ _).mpr le (show w (_ ⊓ _) by
        rw [InfHomClass.map_inf]
        exact ⟨ih,inputWord_test μ w _⟩)
  refine (trace_le _ _).mpr ?_ (a k)
  apply (present μ Q).le_iff_le.mp
  rw [inputEvent_eq (prefixCell k x).isClopen.isOpen.measurableSet,
    inputEvent_eq W.isClopen.isOpen.measurableSet]
  exact Eventually.of_forall fun z b =>
    r z.2 (funext fun i => mem_prefixCell.mp b i.val (Nat.le_of_lt i.isLt))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
