import InfinitaryCombinatorics.MAD.BlockWidth

/-!
# Combining finite selections without interference on a block

A request can depend on the stage. It only has to be realizable
outside each prescribed finite set. The recursion uses disjoint
intervals of block indices, so the blocks themselves may overlap.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal

theorem exists_large_sdiff {D : ℕ → Set ℕ} (hp : (blockWidth D).IsProper)
    (k : ℕ) {F : Set ℕ} (fin : F.Finite) : ∃ i, (k : ENat) < (D i \ F).encard := by
  by_contra! h
  have rest : (blockWidth D).Small (· ∈ Fᶜ) := by
    refine ⟨k,fun n => ?_⟩
    change (Fᶜ ∩ D n).encard ≤ (k : ENat)
    rw [inter_comm]
    exact h n
  apply hp
  exact (blockWidth D).subset_small
    ((blockWidth D).union_small ((blockWidth_admissible hp).finite_small fin) rest)
      fun i _ => em (i ∈ F)

theorem assemble_blocks {C : ℕ → Set ℕ} (hc : ∀ n, (C n).Finite)
    (hl : ∀ i, {n | i ∈ C n}.Finite) (P : ℕ → Set ℕ → Prop)
    (step : ∀ k : ℕ, ∀ F : Set ℕ, F.Finite →
      ∃ W : Set ℕ, W.Finite ∧ Disjoint W F ∧ P k W) :
    ∃ S : ℕ → Set ℕ, (∀ k, P k (S k)) ∧ ∀ n, ∃ i, ((⋃ j, S j) ∩ C n) ⊆ S i := by
  have next (k t : ℕ) : ∃ (W : Set ℕ) (d : ℕ), P k W ∧ t ≤ d ∧
      ∀ n, (W ∩ C n).Nonempty → t < n ∧ n ≤ d := by
    obtain ⟨W,fin,disj,pass⟩ := step k (⋃ n ∈ Iic t, C n)
      ((finite_Iic t).biUnion fun n _ => hc n)
    have bdd : (⋃ i ∈ W, {n | i ∈ C n}).Finite := fin.biUnion fun i _ => hl i
    obtain ⟨d,hd⟩ := bdd.bddAbove
    refine ⟨W,max t d,pass,le_max_left _ _,?_⟩
    rintro n ⟨x,hx,hn⟩
    exact ⟨lt_of_not_ge fun le => disjoint_left.mp disj hx (mem_iUnion₂.mpr ⟨n,le,hn⟩),
      (hd (mem_iUnion₂.mpr ⟨x,hx,hn⟩)).trans (le_max_right _ _)⟩
  choose W d pass grow contacts using next
  let p : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 d
  have mono : Monotone p := monotone_nat_of_le_succ fun m => grow m (p m)
  let V (m : ℕ) := W m (p m)
  have band {m n : ℕ} (hit : (V m ∩ C n).Nonempty) : p m < n ∧ n ≤ p (m + 1) :=
    contacts m (p m) n hit
  have unique {i j n : ℕ} (hi : (V i ∩ C n).Nonempty) (hj : (V j ∩ C n).Nonempty) :
      i = j := by
    rcases lt_trichotomy i j with lt|eq|gt
    · exact ((band hj).1.not_ge ((band hi).2.trans (mono (Nat.succ_le_of_lt lt)))).elim
    · exact eq
    · exact ((band hi).1.not_ge ((band hj).2.trans (mono (Nat.succ_le_of_lt gt)))).elim
  refine ⟨V,fun k => pass k (p k),fun n => ?_⟩
  by_cases hit : ((⋃ j, V j) ∩ C n).Nonempty
  · obtain ⟨x,hx,hxn⟩ := hit
    obtain ⟨i,hx⟩ := mem_iUnion.mp hx
    refine ⟨i,?_⟩
    rintro y ⟨hy,hyn⟩
    obtain ⟨j,hy⟩ := mem_iUnion.mp hy
    have eq := unique (i := i) (j := j) (n := n) ⟨x,hx,hxn⟩ ⟨y,hy,hyn⟩
    exact eq.symm ▸ hy
  · exact ⟨0,fun _ h => (hit ⟨_,h⟩).elim⟩

end InfinitaryCombinatorics.MADTheory
