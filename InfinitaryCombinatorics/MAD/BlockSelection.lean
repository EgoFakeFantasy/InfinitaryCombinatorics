import InfinitaryCombinatorics.MAD.BlockPresentation
import Mathlib.Data.Nat.Pairing

/-!
# Separating positive sets for a locally finite family of blocks

At stage (i,k) choose a piece of T i failing test k on a block, avoiding
all blocks up to the previous cutoff. Local finiteness bounds the indices
of every block that meets these points. The resulting intervals of indices
are disjoint, even when the original blocks overlap.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal

variable {J : SetIdeal ℕ} {C : ℕ → Set ℕ} {B : ℕ → ℕ → Set ℕ → Prop}

private theorem fresh_piece (h : BlockPresentation J C B) (hj : Admissible J)
    {s : Set ℕ} (hs : Positive J s) (k t : ℕ) :
    ∃ (W : Set ℕ) (b d : ℕ), W ⊆ s ∧ W ⊆ C b ∧ ¬ B k b W ∧ t ≤ d ∧
      ∀ n, (W ∩ C n).Nonempty → t < n ∧ n ≤ d := by
  let U := ⋃ n ∈ Iic t, C n
  have fin : U.Finite := (finite_Iic t).biUnion fun n _ => h.finite n
  have ex : ∃ b, ¬ B k b ((s \ U) ∩ C b) := by
    by_contra! pass
    have rest := (h.small (s \ U)).mpr ⟨k,pass⟩
    apply hs
    apply J.subset_small (J.union_small (hj.finite_small fin) rest)
    exact fun _ hx => or_iff_not_imp_left.mpr fun hn => ⟨hx,hn⟩
  obtain ⟨b,hb⟩ := ex
  let W := (s \ U) ∩ C b
  have fw : W.Finite := (h.finite b).subset inter_subset_right
  have bounded : (⋃ x ∈ W, {n | x ∈ C n}).Finite := fw.biUnion fun x _ => h.locallyFinite x
  obtain ⟨d,hd⟩ := bounded.bddAbove
  refine ⟨W,b,max t d,fun _ h => h.1.1,inter_subset_right,hb,le_max_left _ _,?_⟩
  rintro n ⟨x,hx,hn⟩
  exact ⟨lt_of_not_ge fun le => hx.1.2 (mem_iUnion₂.mpr ⟨n,le,hn⟩),
    (hd (mem_iUnion₂.mpr ⟨x,hx,hn⟩)).trans (le_max_right _ _)⟩

/-- Thin countably many positive sets simultaneously so that each block
meets at most one selected row. Pairwise disjointness of blocks is unnecessary. -/
theorem separate_block_traces (h : BlockPresentation J C B) (hj : Admissible J)
    (T : ℕ → Set ℕ) (hp : ∀ i, Positive J (T i)) :
    ∃ S : ℕ → Set ℕ, (∀ i, S i ⊆ T i) ∧ (∀ i, Positive J (S i)) ∧
      ∀ n, ∃ i, ((⋃ j, S j) ∩ C n) ⊆ S i := by
  choose W b d sub block wide grow contacts using fun (m t : ℕ) =>
    fresh_piece h hj (hp (Nat.unpair m).1) (Nat.unpair m).2 t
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
  let S (i : ℕ) := ⋃ k, V (Nat.pair i k)
  refine ⟨S,?_,?_,?_⟩
  · intro i
    apply iUnion_subset
    intro k
    simpa only [Nat.unpair_pair] using sub (Nat.pair i k) (p (Nat.pair i k))
  · intro i hs
    obtain ⟨k,hk⟩ := (h.small (S i)).mp hs
    let m := Nat.pair i k
    have large : ¬ B k (b m (p m)) (V m) := by
      simpa only [m,V,Nat.unpair_pair] using wide m (p m)
    have inside : V m ⊆ S i ∩ C (b m (p m)) :=
      fun _ hx => ⟨mem_iUnion.mpr ⟨k,hx⟩,block m (p m) hx⟩
    exact large (h.down inside (hk _))
  · intro n
    by_cases hit : ((⋃ j, S j) ∩ C n).Nonempty
    · obtain ⟨x,hx,hxn⟩ := hit
      obtain ⟨i,hx⟩ := mem_iUnion.mp hx
      obtain ⟨k,hx⟩ := mem_iUnion.mp hx
      refine ⟨i,?_⟩
      rintro y ⟨hy,hyn⟩
      obtain ⟨j,hy⟩ := mem_iUnion.mp hy
      obtain ⟨l,hy⟩ := mem_iUnion.mp hy
      have eq := unique (i := Nat.pair i k) (j := Nat.pair j l) (n := n)
        ⟨x,hx,hxn⟩ ⟨y,hy,hyn⟩
      exact mem_iUnion.mpr ⟨k,by rw [eq]; exact hy⟩
    · exact ⟨0,fun _ h => (hit ⟨_,h⟩).elim⟩

end InfinitaryCombinatorics.MADTheory
