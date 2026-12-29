import InfinitaryCombinatorics.MAD.BlockRows
import InfinitaryCombinatorics.MAD.PositiveDiagonal

/-!
# Residual width by diagonalization

Choose a new member on each successive thinning. A pseudointersection
retains the growth of all chosen members, and every finite deletion
leaves at least one of them. Local finiteness confines its overlap with
the deleted members to finitely many rows.
-/

namespace InfinitaryCombinatorics.MADTheory.BlockRows
open Set

/-- The row predicate is only used during the recursion. The diagonal
need not itself satisfy it. -/
theorem residual_diagonal {A : Set (Set ℕ)} {C : ℕ → Set ℕ} {Y D : Set ℕ}
    {P : Set ℕ → Prop} (ha : ADFamily A) (hc : ∀ n, (C n).Finite)
    (hl : ∀ i, {n | i ∈ C n}.Finite) (start : P D) (inf : ∀ d, P d → d.Infinite)
    (step : ∀ d, P d → ∀ F : Set (Set ℕ), F.Finite → F ⊆ A →
      ∃ e ∈ A \ F, ∃ u ⊆ d, P u ∧ grows C (Y ∩ e) u) :
    ∃ S ⊆ D, S.Infinite ∧ Residual C A Y S := by
  let Z := {d : Set ℕ // P d} × {F : Set (Set ℕ) // F.Finite ∧ F ⊆ A}
  choose e fresh u sub ok wide using fun s : Z =>
    step s.1.val s.1.property s.2.val s.2.property.1 s.2.property.2
  let advance (s : Z) : Z :=
    (⟨u s,ok s⟩,⟨insert (e s) s.2.val,s.2.property.1.insert _,
      insert_subset (fresh s).1 s.2.property.2⟩)
  let init : Z := (⟨D,start⟩,⟨∅,finite_empty,empty_subset _⟩)
  let run : ℕ → Z := Nat.rec (motive := fun _ => Z) init (fun _ s => advance s)
  let Q (n : ℕ) := (run n).1.val
  let H (n : ℕ) := (run n).2.val
  let f (n : ℕ) := e (run n)
  have anti : Antitone Q := antitone_nat_of_succ_le fun n => sub (run n)
  have inc : Monotone H := monotone_nat_of_le_succ fun n => subset_insert (f n) (H n)
  have old {i j : ℕ} (lt : i < j) : f i ∈ H j :=
    inc (Nat.succ_le_of_lt lt) (show f i ∈ H (i+1) from mem_insert (f i) (H i))
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact (fresh (run j)).2 (show f j ∈ H j from eq ▸ old lt)
    exact (fresh (run i)).2 (show f i ∈ H i from eq.symm ▸ old gt)
  obtain ⟨b,bi,pseudo⟩ := diagonal_infinite anti (fun n => inf _ (run n).1.property)
  refine ⟨b ∩ D,inter_subset_right,((AlmostSubset.refl b).inter (pseudo 0)).infinite bi,?_⟩
  intro F fin inside r
  obtain ⟨_,⟨j,rfl⟩,out⟩ := (infinite_range_of_injective inj).exists_notMem_finite fin
  have hit : (f j ∩ ⋃₀ F).Finite :=
    TBE.MADSlicing.finite_inter_sUnion (TBE.ad_iff.mpr ha) fin inside (fresh (run j)).1 out
  have bad : (⋃ i ∈ f j ∩ ⋃₀ F, {n | i ∈ C n}).Finite := hit.biUnion fun i _ => hl i
  have gain : grows C (Y ∩ f j) (Q (j+1)) := wide (run j)
  apply (((pseudo (j+1)).union (gain r)).union bad).subset
  rintro n ⟨⟨hn,_⟩,small⟩
  apply or_iff_not_imp_right.mpr
  intro clean
  by_cases h : n ∈ Q (j+1)
  · have incl : Y ∩ f j ∩ C n ⊆ (Y \ ⋃₀ F) ∩ C n := fun i hi =>
      ⟨⟨hi.1.1,fun t => clean (mem_iUnion₂.mpr ⟨i,⟨hi.1.2,t⟩,hi.2⟩)⟩,hi.2⟩
    exact Or.inr ⟨h,(ncard_le_ncard incl ((hc n).subset inter_subset_right)).trans small⟩
  exact Or.inl ⟨hn,h⟩

end InfinitaryCombinatorics.MADTheory.BlockRows
