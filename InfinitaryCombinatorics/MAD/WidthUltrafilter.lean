import InfinitaryCombinatorics.MAD.ColumnLimits
import InfinitaryCombinatorics.MAD.ModuloConvergence

/-!
# Positive column limits in a countably compact part of the remainder

One free ultrafilter on the row indices yields all column limits.
A cluster point of those limits sees arbitrarily many columns together
on a single row. Avoiding the first n fibers at stage n ensures that
each column escapes to infinity, even if the blocks overlap.
-/

namespace InfinitaryCombinatorics.FreeUltra
open Set SetIdeal Filter Topology

variable {U : Set FreeUltra}
variable {C : ℕ → Set ℕ} {B : Set ℕ}

/-- Small fibers suffice, with no finiteness or local finiteness
assumption on the blocks and no preliminary thinning of B. -/
theorem width_cluster_of_small_fibers (hc : IsCountablyCompact U)
    (dense : ∀ s : Set ℕ, s.Infinite → ∃ t ⊆ s, t.Infinite ∧ shadow t ⊆ U)
    (p : ℕ → ℕ) (pos : Positive (blockWidth C) B)
    (fibers : ∀ b, (blockWidth C).Small (· ∈ (B ∩ p ⁻¹' {b} : Set ℕ))) :
    ∃ q ∈ U, ∀ V ∈ q.val, Positive (blockWidth C) (B ∩ p ⁻¹' V) := by
  let R (n : ℕ) := {z ∈ B | n ≤ p z}
  have large (n : ℕ) : Positive (blockWidth C) (R n) := by
    have low := ((blockWidth C).finset_small_iff (Finset.range n)
      (fun b z => z ∈ B ∧ p z = b)).mpr (fun b _ => fibers b)
    intro small
    apply pos
    apply (blockWidth C).subset_small ((blockWidth C).union_small low small)
    intro z hz
    rcases lt_or_ge (p z) n with lt | ge
    · exact Or.inl ⟨p z,Finset.mem_range.mpr lt,hz,rfl⟩
    exact Or.inr ⟨hz,ge⟩
  have room (n : ℕ) : ∃ k, (Iic n).encard ≤ (R n ∩ C k).encard := by
    by_contra! narrow
    exact large n ⟨(Iic n).ncard,fun k => (narrow k).le.trans_eq (finite_Iic n).cast_ncard_eq.symm⟩
  choose k wide using room
  choose w into inj using fun n => (finite_Iic n).exists_injOn_of_encard_le (wide n)
  let f (i n : ℕ) := p (w n i)
  have esc (i) : Tendsto (f i) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ⟨max i b,fun n hn => ?_⟩
    have mem : w n i ∈ R n ∩ C (k n) := into n ((le_max_left _ _).trans hn)
    exact ((le_max_right _ _).trans hn).trans mem.1.2
  obtain ⟨r,v,inside,read⟩ := simultaneous_maps dense f esc
  obtain ⟨q,hq,hits⟩ := sequence_cluster hc v inside
  refine ⟨q,hq,?_⟩
  rintro V hV ⟨m,bound⟩
  obtain ⟨F,sub,fin,card⟩ := (hits V hV).exists_subset_ncard_eq (m+1)
  have common : {n | ∀ i ∈ F, f i n ∈ V} ∈ r.val :=
    (eventually_all_finite fin).mpr fun i hi => (read i V).mp (sub hi)
  obtain ⟨b,hb⟩ := fin.bddAbove
  obtain ⟨n,hn,late⟩ := (infinite (p := r) common).exists_gt b
  have inc : F ⊆ Iic n := fun _ hi => (hb hi).trans late.le
  have maps : MapsTo (w n) F ((B ∩ p ⁻¹' V) ∩ C (k n)) := by
    intro i hi
    have mem : w n i ∈ R n ∩ C (k n) := into n (inc hi)
    exact ⟨⟨mem.1.1,hn i hi⟩,mem.2⟩
  have le := (encard_le_encard_of_injOn maps ((inj n).mono inc)).trans (bound (k n))
  rw [← fin.cast_ncard_eq,card,Nat.cast_le] at le
  exact Nat.not_succ_le_self m le

theorem width_cluster (hc : IsCountablyCompact U)
    (dense : ∀ s : Set ℕ, s.Infinite → ∃ t ⊆ s, t.Infinite ∧ shadow t ⊆ U)
    (p : ℕ → ℕ) (pos : Positive (blockWidth C) B)
    (fin : ∀ b, (B ∩ p ⁻¹' {b}).Finite) :
    ∃ q ∈ U, ∀ V ∈ q.val, Positive (blockWidth C) (B ∩ p ⁻¹' V) := by
  have proper : (blockWidth C).IsProper := fun sm =>
    pos ((blockWidth C).subset_small sm fun _ _ => trivial)
  exact width_cluster_of_small_fibers hc dense p pos
    (fun b => (blockWidth_admissible proper).finite_small (fin b))

end InfinitaryCombinatorics.FreeUltra
