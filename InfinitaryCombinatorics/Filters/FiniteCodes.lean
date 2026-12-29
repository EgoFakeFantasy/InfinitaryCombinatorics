import InfinitaryCombinatorics.Filters.Borel
import InfinitaryCombinatorics.Invariants.Category

/-! Continuous reduction of a countable union of closed subsets of
Cantor space to the codes of the finite-set ideal. -/

namespace InfinitaryCombinatorics.SetIdeal
open Set

/-- Output a bit the first time a prefix excludes all closed pieces
through some index i. Waiting until at least stage i makes these times
unbounded on every point outside the union. -/
theorem continuous_reduction_finiteSet (F : ℕ → Set (ℕ → Bool)) (h : ∀ n, IsClosed (F n)) :
    ∃ g : (ℕ → Bool) → ℕ → Bool, Continuous g ∧
      ∀ x, g x ∈ codes (PcfProject.Ideal.finiteSet ℕ) ↔ x ∈ ⋃ n, F n := by
  classical
  let U (i : ℕ) := ⋂ k ∈ Finset.range (i+1), (F k)ᶜ
  have op (i : ℕ) : IsOpen (U i) :=
    isOpen_biInter_finset fun k _ => (h k).isOpen_compl
  let D (x : ℕ → Bool) (i n : ℕ) := i ≤ n ∧ PiNat.cylinder x n ⊆ U i
  let first (x : ℕ → Bool) (i : ℕ) := {n | D x i n ∧ ∀ m < n, ¬ D x i m}
  let g (x : ℕ → Bool) (n : ℕ) := decide (∃ i, n ∈ first x i)
  have bit (x n) : g x n = true ↔ ∃ i, n ∈ first x i := by simp [g]
  refine ⟨g,continuous_pi (fun n => ?_),fun x => ?_⟩
  · apply continuous_def.mpr
    intro V _
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    refine ⟨PiNat.cylinder x n,?_,PiNat.isOpen_cylinder _ _ _,PiNat.self_mem_cylinder _ _⟩
    intro y hy
    have same (i m : ℕ) (hm : m ≤ n) : D y i m ↔ D x i m := by
      have eq : PiNat.cylinder y m = PiNat.cylinder x m := by
        ext z
        exact ⟨fun hz j hj => (hz j hj).trans (hy j (hj.trans_le hm)),
          fun hz j hj => (hz j hj).trans (hy j (hj.trans_le hm)).symm⟩
      unfold D
      rw [eq]
    have e : g y n = g x n := by
      rw [Bool.eq_iff_iff,bit,bit]
      exact exists_congr fun i => and_congr (same i n le_rfl)
        (forall_congr' fun m => imp_congr_right fun hm => not_congr (same i m hm.le))
    change g y n ∈ V
    rw [e]
    exact hx
  · change {n | g x n = true}.Finite ↔ _
    constructor
    · intro hf
      by_contra hx
      obtain ⟨b,hb⟩ := hf.bddAbove
      have m : x ∈ U (b+1) :=
        mem_iInter₂.mpr fun k _ hk => hx (mem_iUnion.mpr ⟨k,hk⟩)
      obtain ⟨d,hd⟩ := Invariants.Cichon.cylinder_inside (op _) m
      have ex : ∃ n, D x (b+1) n :=
        ⟨max d (b+1),le_max_right _ _,(PiNat.cylinder_anti x (le_max_left _ _)).trans hd⟩
      have out : g x (Nat.find ex) = true :=
        (bit _ _).mpr ⟨b+1,Nat.find_spec ex,fun _ hj => Nat.find_min ex hj⟩
      exact (Nat.not_succ_le_self b) ((Nat.find_spec ex).1.trans (hb out))
    · intro hx
      obtain ⟨k,hk⟩ := mem_iUnion.mp hx
      have fin (i : ℕ) : (first x i).Finite := by
        apply Set.Subsingleton.finite
        rintro n ⟨hn,mn⟩ p ⟨hp,mp⟩
        exact le_antisymm (le_of_not_gt fun l => mn _ l hp) (le_of_not_gt fun l => mp _ l hn)
      apply ((finite_lt_nat k).biUnion (fun i _ => fin i)).subset
      intro n hn
      obtain ⟨i,hi⟩ := (bit x n).mp hn
      have lt : i < k := by
        apply lt_of_not_ge
        intro le
        have m : x ∈ U i := hi.1.2 (PiNat.self_mem_cylinder x n)
        exact mem_iInter₂.mp m k (Finset.mem_range.mpr (Nat.lt_succ_of_le le)) hk
      exact mem_iUnion₂.mpr ⟨i,lt,hi⟩

end InfinitaryCombinatorics.SetIdeal
