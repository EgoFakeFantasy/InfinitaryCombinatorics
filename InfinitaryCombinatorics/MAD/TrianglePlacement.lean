import InfinitaryCombinatorics.MAD.StableWidths
import InfinitaryCombinatorics.MAD.TriangularMaximum
import InfinitaryCombinatorics.Invariants.Splitting

/-!
# Placing a triangular array in disjoint rows

The column sets either prescribe distinct locations within each row
or all equal a common set with unbounded widths. In both cases the
row maps combine into one injection on the coded triangle.
-/

namespace InfinitaryCombinatorics.MADTheory.BlockRows
open Set SetIdeal

private theorem assemble_triangle {C : ℕ → Set ℕ} {r : ℕ → ℕ}
    (dis : Pairwise (fun i j => Disjoint (C i) (C j))) (mono : StrictMono r)
    (B : ℕ → Set ℕ) (f : ℕ → ℕ → ℕ)
    (lands : ∀ k i : ℕ, i ≤ k → f k i ∈ B i ∩ C (r k))
    (inj : ∀ k, InjOn (f k) (Iic k)) :
    ∃ u : ℕ → ℕ, (∀ k i : ℕ, i ≤ k → u (Nat.pair k i) ∈ B i ∩ C (r k)) ∧
      (⋃ k, Triangular.C k).InjOn u := by
  let u (n : ℕ) := f n.unpair.1 n.unpair.2
  have eval (k i) : u (Nat.pair k i) = f k i := by simp [u]
  refine ⟨u,fun k i hi => by rw [eval]; exact lands k i hi,?_⟩
  intro x hx y hy eq
  obtain ⟨k,i,hi,rfl⟩ := mem_iUnion.mp hx
  obtain ⟨l,j,hj,rfl⟩ := mem_iUnion.mp hy
  rw [eval,eval] at eq
  have same : k = l := by
    apply mono.injective
    by_contra ne
    exact disjoint_left.mp (dis ne) (lands k i hi).2 (eq.symm ▸ (lands l j hj).2)
  subst l
  exact congrArg (Nat.pair k) (inj k hi hj eq)

/-- Retain a row meeting all the first k+1 column sets at stage k. -/
theorem place_triangle {C B : ℕ → Set ℕ} {D : Set ℕ}
    (dis : Pairwise (fun i j => Disjoint (C i) (C j)))
    (apart : Pairwise (fun i j => Disjoint (B i) (B j)))
    (inf : D.Infinite) (hit : ∀ i, {n ∈ D | ¬ (B i ∩ C n).Nonempty}.Finite) :
    ∃ (r : ℕ → ℕ) (u : ℕ → ℕ), StrictMono r ∧ (∀ k, r k ∈ D) ∧
      (∀ k i : ℕ, i ≤ k → u (Nat.pair k i) ∈ B i ∩ C (r k)) ∧
      (⋃ k, Triangular.C k).InjOn u := by
  let T (k : ℕ) := D \ ⋃ i ∈ Iic k, {n ∈ D | ¬ (B i ∩ C n).Nonempty}
  have many (k) : (T k).Infinite := inf.sdiff ((finite_Iic k).biUnion fun i _ => hit i)
  let r := Invariants.risingSelector T many
  have mono : StrictMono r := Invariants.risingSelector_strictMono T many
  have good (k) : r k ∈ T k := Invariants.risingSelector_mem T many k
  have room (k i : ℕ) (hi : i ≤ k) : ∃ x, x ∈ B i ∩ C (r k) :=
    Classical.byContradiction fun miss =>
      (good k).2 (mem_iUnion₂.mpr ⟨i,hi,(good k).1,miss⟩)
  choose! f lands using room
  have inj (k) : InjOn (f k) (Iic k) := by
    intro i hi j hj eq
    by_contra ne
    exact disjoint_left.mp (apart ne) (lands k i hi).1 (eq.symm ▸ (lands k j hj).1)
  obtain ⟨u,into,one⟩ := assemble_triangle dis mono B f lands inj
  exact ⟨r,u,mono,fun k => (good k).1,into,one⟩

/-- A bounded number of wide rows would bound every width, since each
of the exceptional rows is finite. -/
theorem place_wide {C : ℕ → Set ℕ} {Y : Set ℕ}
    (hc : ∀ n, (C n).Finite) (dis : Pairwise (fun i j => Disjoint (C i) (C j)))
    (pos : Positive (blockWidth C) Y) :
    ∃ (r : ℕ → ℕ) (u : ℕ → ℕ), StrictMono r ∧
      (∀ k i : ℕ, i ≤ k → u (Nat.pair k i) ∈ Y ∩ C (r k)) ∧
      (⋃ k, Triangular.C k).InjOn u := by
  let T (k : ℕ) := {n | (Iic k).encard ≤ (Y ∩ C n).encard}
  have many (k) : (T k).Infinite := by
    intro fin
    let U := Iic k ∪ ⋃ n ∈ T k, C n
    have small : U.Finite := (finite_Iic k).union (fin.biUnion fun n _ => hc n)
    obtain ⟨b,hb⟩ := small.exists_encard_eq_coe
    apply pos
    refine ⟨b,fun n => ?_⟩
    change (Y ∩ C n).encard ≤ (b : ENat)
    refine le_trans ?_ hb.le
    by_cases hn : n ∈ T k
    · exact encard_le_encard fun _ h => Or.inr (mem_iUnion₂.mpr ⟨n,hn,h.2⟩)
    have narrow : ¬ (Iic k).encard ≤ (Y ∩ C n).encard := hn
    exact (lt_of_not_ge narrow).le.trans
      (encard_le_encard (show Iic k ⊆ U from subset_union_left))
  let r := Invariants.risingSelector T many
  have mono : StrictMono r := Invariants.risingSelector_strictMono T many
  have room (k) : (Iic k).encard ≤ (Y ∩ C (r k)).encard :=
    Invariants.risingSelector_mem T many k
  choose f into inj using fun k => (finite_Iic k).exists_injOn_of_encard_le (room k)
  obtain ⟨u,lands,one⟩ := assemble_triangle dis mono (fun _ => Y) f
    (fun k _ hi => into k hi) inj
  exact ⟨r,u,mono,lands,one⟩

end InfinitaryCombinatorics.MADTheory.BlockRows
