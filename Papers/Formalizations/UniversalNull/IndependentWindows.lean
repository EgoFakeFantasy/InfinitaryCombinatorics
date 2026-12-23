import Formalizations.UniversalNull.UniversalUnions

/-! For the ordinary ideal use countably many disjoint blocks of
coordinates. Each copy of the same clopen event has the original
probability. Avoiding a finite family has geometrically small mass. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]
open Relative
variable {i : CompleteLatticeHom M N} {H : ℕ → ℕ → N}


variable {μ : Measure Bits} {b : WindowBound M} {x : Point M}

open ProbabilityTheory
variable (ρ : Measure Bool) [IsProbabilityMeasure ρ]

theorem budget_pos (j : ℕ) : 0 < budget j :=
  ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num)) _

theorem positive_window (μ : Measure Bits) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (j : ℕ) : ∃ V : Window, 0 < μ (V : Set Bits) ∧ μ (V : Set Bits) ≤ budget j := by
  letI := countable_windows
  let I := {V : Window // μ (V : Set Bits) ≤ budget j}
  by_contra! h
  have n : μ (⋃ i : I, (i.val : Set Bits)) = 0 := measure_iUnion_null fun i =>
    nonpos_iff_eq_zero.mp (le_of_not_gt fun l => (h i.val l).not_ge i.property)
  have e : (⋃ i : I, (i.val : Set Bits)) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨V,l,t⟩ := small_window (μ := μ) x j
    exact mem_iUnion.mpr ⟨⟨V,t⟩,l⟩
  rw [e,measure_univ] at n
  exact one_ne_zero n

def bitRow (k : ℕ) (x : Bits) : Bits := fun n => x (Nat.pair k n)

theorem bitRow_cont (k : ℕ) : Continuous (bitRow k) := continuous_pi fun _ => continuous_apply _

def rowWindow (V : Window) (k : ℕ) : Window :=
  ⟨bitRow k ⁻¹' (V : Set Bits),V.isClopen.preimage (bitRow_cont k)⟩

theorem bitRow_law (k : ℕ) : (bits ρ).map (bitRow k) = bits ρ :=
  bits_map ρ (f := Nat.pair k) fun _ _ e => (Nat.pair_eq_pair.mp e).2

theorem row_mass (V : Window) (k : ℕ) :
    bits ρ (rowWindow V k : Set Bits) = bits ρ (V : Set Bits) := by
  exact (Measure.map_apply (bitRow_cont k).measurable V.isClopen.isOpen.measurableSet).symm.trans
    (congrArg (fun μ : Measure Bits => μ (V : Set Bits)) (bitRow_law ρ k))

def skipRows (V : Window) (s : Finset ℕ) : Set Bits :=
  {x | ∀ j ∈ s, bitRow j x ∉ V}

theorem row_indep (s : Finset ℕ) (k : ℕ) (h : k ∉ s) :
    IndepFun (bitRow k) (fun x (j : s) => bitRow j x) (bits ρ) := by
  let S := {i : ℕ | i.unpair.1 = k}
  have a (n) : Nat.pair k n ∈ S := by simp [S]
  have b (j : s) (n) : Nat.pair j n ∈ Sᶜ := by
    have l : j.val ≠ k := fun g => h (g ▸ j.property)
    simp [S,l]
  have p := (bits_indep ρ).indepFun_set S Sᶜ disjoint_compl_right (fun i => measurable_pi_apply i)
  exact p.comp (φ := fun u n => u ⟨Nat.pair k n,a n⟩)
    (ψ := fun u (j : s) n => u ⟨Nat.pair j n,b j n⟩)
    (Measurable.of_eval fun _ => measurable_pi_apply _)
    (Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _)

theorem skipRows_mass (V : Window) (s : Finset ℕ) :
    bits ρ (skipRows V s) = (bits ρ (V : Set Bits)ᶜ) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [skipRows]
  | @insert k s h ih =>
    let U := ⋂ j : s, {g : s → Bits | g j ∉ V}
    have e : MeasurableSet U := MeasurableSet.iInter fun j =>
      ((measurable_pi_apply j : Measurable (fun f : s → Bits => f j))
        V.isClopen.isClosed.measurableSet).compl
    have p : (fun x (j : s) => bitRow j x) ⁻¹' U = skipRows V s := by
      ext x
      simp [U,skipRows]
    have y : skipRows V (insert k s) = bitRow k ⁻¹' (V : Set Bits)ᶜ ∩ skipRows V s := by
      ext x
      simp [skipRows]
    have r := (row_indep ρ s k h).measure_inter_preimage_eq_mul _ U
      V.isClopen.isClosed.measurableSet.compl e
    rw [p,ih,← Measure.map_apply (bitRow_cont k).measurable
      V.isClopen.isClosed.measurableSet.compl,bitRow_law] at r
    rw [y,r,Finset.card_insert_of_notMem h,pow_succ']

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
