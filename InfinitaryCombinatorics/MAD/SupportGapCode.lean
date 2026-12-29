import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Gap coordinates for infinite supports

List the occupied coordinates in increasing order. The initial coordinate
and the numbers of intervening zeros give arbitrary Baire sequences.
Reading a gap needs the prefix through its right endpoint. In the other
direction, deciding the bit at m needs at most the first m + 1 gaps.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Filter Topology

/-- Binary sequences with finite support. -/
def FiniteOnes : Set (ℕ → Bool) := {x | {n | x n = true}.Finite}

theorem countable_finiteOnes : FiniteOnes.Countable := by
  let f (x : ℕ → Bool) := {n | x n = true}
  have inj : Function.Injective f := by
    intro x y h
    funext n
    exact Bool.eq_iff_iff.mpr (Set.ext_iff.mp h n)
  have sub : FiniteOnes ⊆ f ⁻¹' {t | (t : Set ℕ).Finite} := fun _ h => h
  exact ((Set.Countable.ofPred_finite (α := ℕ)).preimage inj).mono sub

namespace GapCode

private abbrev Source := {x : ℕ → Bool // {n | x n = true}.Infinite}

private noncomputable def pos (x : Source) : ℕ → ℕ :=
  Nat.nth (fun n => x.val n = true)

private theorem pos_strict (x : Source) : StrictMono (pos x) :=
  Nat.nth_strictMono (p := fun n => x.val n = true) x.property

private theorem range_pos (x : Source) : range (pos x) = {n | x.val n = true} :=
  Nat.range_nth_of_infinite (p := fun n => x.val n = true) x.property

private noncomputable def gaps (x : Source) : ℕ → ℕ
  | 0 => pos x 0
  | n + 1 => pos x (n + 1) - (pos x n + 1)

private def steps (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => s 0
  | n + 1 => steps s n + 1 + s (n + 1)

private theorem steps_strict (s : ℕ → ℕ) : StrictMono (steps s) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [steps]
  omega

private noncomputable def restore (s : ℕ → ℕ) : Source := by
  classical
  refine ⟨fun m => decide (m ∈ range (steps s)),?_⟩
  simp only [decide_eq_true_eq, ofPred_mem_eq]
  exact infinite_range_of_injective (steps_strict s).injective

private theorem restore_true (s : ℕ → ℕ) (m : ℕ) :
    (restore s).val m = true ↔ m ∈ range (steps s) := by
  classical
  simp [restore]

private theorem pos_restore (s : ℕ → ℕ) : pos (restore s) = steps s := by
  apply ((pos_strict _).range_inj_of_wellFoundedLT (steps_strict s)).mp
  rw [range_pos]
  ext m
  exact restore_true s m

private theorem steps_gaps (x : Source) : steps (gaps x) = pos x := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [steps,ih,gaps]
    have h : pos x n < pos x (n + 1) := pos_strict x (Nat.lt_succ_self n)
    omega

private theorem restore_gaps (x : Source) : restore (gaps x) = x := by
  apply Subtype.ext
  funext m
  rw [Bool.eq_iff_iff]
  simp only [restore_true,steps_gaps,range_pos,mem_ofPred_eq]

private theorem gaps_restore (s : ℕ → ℕ) : gaps (restore s) = s := by
  funext n
  cases n with
  | zero => rw [gaps,pos_restore,steps]
  | succ n =>
    simp only [gaps,pos_restore,steps]
    omega

private theorem agree_prefix {X A : Type} [TopologicalSpace X] [TopologicalSpace A]
    [DiscreteTopology A] {u : X → ℕ → A} (hu : Continuous u) (x : X) (m : ℕ) :
    ∀ᶠ y in 𝓝 x, ∀ i ≤ m, u y i = u x i := by
  change ∀ᶠ y in 𝓝 x, ∀ i ∈ Iic m, u y i = u x i
  apply (eventually_all_finite (finite_Iic m)).mpr
  intro i _
  have hc : Continuous (fun y => u y i) := continuous_pi_iff.mp hu i
  exact hc.continuousAt.eventually
    ((isOpen_discrete ({u x i} : Set A)).eventually_mem (mem_singleton _))

private theorem pos_locally_constant (x : Source) (k : ℕ) :
    ∀ᶠ y in 𝓝 x, pos y k = pos x k := by
  refine (agree_prefix (u := fun z : Source => z.val) continuous_subtypeVal x (pos x k)).mono ?_
  intro y h
  have hit : y.val (pos x k) = true := (h _ le_rfl).trans
    (Nat.nth_mem_of_infinite (p := fun i => x.val i = true) x.property k)
  have count : Nat.count (fun i => y.val i = true) (pos x k) = k := by
    calc
      _ = Nat.count (fun i => x.val i = true) (pos x k) := by
        rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
        apply congrArg Finset.card
        apply Finset.filter_congr
        intro i hi
        rw [h i (Finset.mem_range.mp hi).le]
      _ = k := Nat.count_nth_of_infinite (p := fun i => x.val i = true) x.property k
  have hp := Nat.nth_count (p := fun i => y.val i = true) (n := pos x k) hit
  rw [count] at hp
  exact hp

private theorem continuous_gaps : Continuous gaps := by
  refine continuous_pi fun k => continuous_iff_continuousAt.mpr fun x => ?_
  apply tendsto_nhds_of_eventually_eq
  cases k with
  | zero => exact pos_locally_constant x 0
  | succ n =>
    refine ((pos_locally_constant x n).and (pos_locally_constant x (n + 1))).mono ?_
    intro y h
    simp only [gaps,h.1,h.2]

private theorem steps_congr {s t : ℕ → ℕ} {m : ℕ} (h : ∀ i ≤ m, s i = t i)
    (j : ℕ) (hj : j ≤ m) : steps s j = steps t j := by
  induction j with
  | zero => exact h 0 hj
  | succ j ih =>
    simp only [steps,ih (Nat.le_of_succ_le hj),h _ hj]

private theorem continuous_restore : Continuous restore := by
  have hc : Continuous (fun s => (restore s).val) := by
    refine continuous_pi fun m => continuous_iff_continuousAt.mpr fun s => ?_
    apply tendsto_nhds_of_eventually_eq
    refine (agree_prefix (u := fun t : ℕ → ℕ => t) continuous_id s m).mono ?_
    intro t h
    rw [Bool.eq_iff_iff,restore_true,restore_true]
    constructor
    · rintro ⟨i,hi⟩
      have le : i ≤ m := ((steps_strict t).id_le i).trans hi.le
      exact ⟨i,(steps_congr h i le).symm.trans hi⟩
    · rintro ⟨i,hi⟩
      have le : i ≤ m := ((steps_strict s).id_le i).trans hi.le
      exact ⟨i,(steps_congr h i le).trans hi⟩
  exact hc.subtype_mk (fun s => (restore s).property)

end GapCode

/-- The subspace of Cantor space consisting of infinite supports is
homeomorphic to Baire space via the numbers of zeros before successive ones. -/
noncomputable def supportGapHomeomorph :
    {x : ℕ → Bool // {n | x n = true}.Infinite} ≃ₜ (ℕ → ℕ) where
  toFun := GapCode.gaps
  invFun := GapCode.restore
  left_inv := GapCode.restore_gaps
  right_inv := GapCode.gaps_restore
  continuous_toFun := GapCode.continuous_gaps
  continuous_invFun := GapCode.continuous_restore

/-- Continuous bijection for transporting compact partitions to Baire space. -/
theorem nonempty_gap_code :
    ∃ f : {x : ℕ → Bool // {n | x n = true}.Infinite} → (ℕ → ℕ),
      Continuous f ∧ Function.Bijective f :=
  ⟨supportGapHomeomorph,supportGapHomeomorph.continuous,supportGapHomeomorph.bijective⟩

end InfinitaryCombinatorics.MADTheory
