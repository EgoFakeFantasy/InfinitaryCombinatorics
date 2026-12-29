import InfinitaryCombinatorics.MAD.BlockRows
import InfinitaryCombinatorics.MAD.TraceRestriction

/-!
# Separating images of rows

Only finitely many rows have images meeting the image of a fixed row.
Choose each new row beyond all those conflicts for the preceding row.
The increasing enumeration then keeps every earlier separation.
-/

namespace InfinitaryCombinatorics.MADTheory.BlockRows
open Set SetIdeal

theorem thin_block_images {p : ℕ → ℕ} {C : ℕ → Set ℕ} {D : Set ℕ}
    (hp : FiniteToOne p) (hc : ∀ n, (C n).Finite) (hl : ∀ x, {n | x ∈ C n}.Finite)
    (inf : D.Infinite) :
    ∃ E ⊆ D, E.Infinite ∧ E.Pairwise (fun i j => Disjoint (p '' C i) (p '' C j)) := by
  have step (i : ℕ) : ∃ j ∈ D, i < j ∧ ∀ k ≥ j, Disjoint (p '' C i) (p '' C k) := by
    have fin : (⋃ x ∈ p ⁻¹' (p '' C i), {n | x ∈ C n}).Finite :=
      (hp _ ((hc i).image p)).biUnion fun x _ => hl x
    obtain ⟨b,bound⟩ := fin.bddAbove
    obtain ⟨j,hj,lt⟩ : ∃ j ∈ D, max i b < j := by
      by_contra! h
      exact inf ((finite_Iic (max i b)).subset fun n hn => h n hn)
    refine ⟨j,hj,(le_max_left i b).trans_lt lt,fun k hk => disjoint_left.mpr ?_⟩
    rintro _ hit ⟨x,hx,rfl⟩
    have le : k ≤ b := bound (mem_iUnion₂.mpr ⟨x,hit,hx⟩)
    exact lt.not_ge (hk.trans (le.trans (le_max_right _ _)))
  choose g mem grow sep using step
  obtain ⟨a,ha⟩ := inf.nonempty
  let f : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) a (fun _ => g)
  have mono : StrictMono f := strictMono_nat_of_lt_succ fun i => grow (f i)
  have apart {i j : ℕ} (lt : i < j) : Disjoint (p '' C (f i)) (p '' C (f j)) :=
    sep (f i) (f j) (mono.monotone (Nat.succ_le_of_lt lt))
  refine ⟨range f,?_,infinite_range_of_injective mono.injective,?_⟩
  · rintro _ ⟨i,rfl⟩
    cases i with
    | zero => exact ha
    | succ i => exact mem (f i)
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
  rcases lt_or_gt_of_ne (show i ≠ j from fun eq => ne (congrArg f eq)) with lt | gt
  · exact apart lt
  exact (apart gt).symm

/-- When the row images are disjoint, injectivity can be checked one row at a time. -/
theorem injOn_of_rows {p : ℕ → ℕ} {C : ℕ → Set ℕ} {D W : Set ℕ}
    (dis : D.Pairwise (fun i j => Disjoint (p '' C i) (p '' C j)))
    (inj : ∀ i ∈ D, (W ∩ C i).InjOn p) : (domain C W D).InjOn p := by
  intro x hx y hy eq
  obtain ⟨i,hi,xi⟩ := mem_iUnion₂.mp hx.2
  obtain ⟨j,hj,yj⟩ := mem_iUnion₂.mp hy.2
  have same : i = j := by
    by_contra ne
    exact disjoint_left.mp (dis hi hj ne) (mem_image_of_mem p xi) ⟨y,yj,eq.symm⟩
  subst j
  exact inj i hi ⟨hx.1,xi⟩ ⟨hy.1,yj⟩ eq

end InfinitaryCombinatorics.MADTheory.BlockRows
