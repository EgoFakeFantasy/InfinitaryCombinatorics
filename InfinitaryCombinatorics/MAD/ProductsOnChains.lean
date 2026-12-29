import InfinitaryCombinatorics.MAD.ColumnLimits
import InfinitaryCombinatorics.MAD.ClosedGDeltaChain
import InfinitaryCombinatorics.MAD.TriangleProductPoint
import InfinitaryCombinatorics.MAD.TriangleReduction

/-!
# Product points in countably compact unions of chain loci

Given a placement of the triangle, choose one inner ultrafilter for all
columns. A cluster point supplies a single chain. The sets of columns
visiting its levels decrease and are infinite, so one outer ultrafilter
accounts for every level.
-/

namespace InfinitaryCombinatorics.FreeUltra
open Set SetIdeal Filter

private theorem column_tendsto {g : ℕ → ℕ} (inj : Triangular.support.InjOn g)
    (i : ℕ) : Tendsto (fun k => g (Nat.pair k i)) atTop atTop := by
  let f (k : ℕ) := g (Nat.pair k i)
  have mem {k : ℕ} (h : i ≤ k) : Nat.pair k i ∈ Triangular.support :=
    mem_iUnion.mpr ⟨k,i,h,rfl⟩
  apply tendsto_atTop_atTop.mpr
  intro b
  have fin : {k | i ≤ k ∧ f k < b}.Finite :=
    (finite_Iio b).of_injOn (f := f) (fun _ h => h.2) fun _ h _ h' eq =>
      (Nat.pair_eq_pair.mp (inj (mem h.1) (mem h'.1) eq)).1
  obtain ⟨c,upper⟩ := fin.bddAbove
  refine ⟨max i (c+1),fun n hn => le_of_not_gt fun bad => ?_⟩
  exact Nat.not_succ_le_self c (((le_max_right _ _).trans hn).trans
    (upper ⟨(le_max_left _ _).trans hn,bad⟩))

variable {ι : Type*} {A : ι → ℕ → Set ℕ}

/-- Only the tail of each column needs to escape to infinity. -/
theorem product_on_escaping_columns (dec : ∀ i, Antitone (A i))
    (hd : Dense (⋃ i, chainLocus (A i))) (hc : IsCountablyCompact (⋃ i, chainLocus (A i)))
    {g : ℕ → ℕ} (esc : ∀ i, Tendsto (fun k => g (Nat.pair k i)) atTop atTop) :
    ∃ (i : ι) (u v : FreeUltra), ∀ n, g ⁻¹' A i n ∈ (productPoint u v).val := by
  have thin (s : Set ℕ) (inf : s.Infinite) :
      ∃ t ⊆ s, t.Infinite ∧ shadow t ⊆ ⋃ i, chainLocus (A i) := by
    obtain ⟨t,sub,many,i,inc⟩ := dense_iUnion_shadow hd
      (fun _ => isClosed_chainLocus _) (fun _ => isGδ_chainLocus _) s inf
    exact ⟨t,sub,many,inc.trans (subset_iUnion (fun j => chainLocus (A j)) i)⟩
  obtain ⟨v,r,inside,read⟩ := simultaneous_maps thin (fun i k => g (Nat.pair k i)) esc
  obtain ⟨q,hq,hits⟩ := sequence_cluster hc r inside
  obtain ⟨i,all⟩ := mem_iUnion.mp hq
  let T (n : ℕ) := {j | A i n ∈ (r j).val}
  have anti : Antitone T := fun _ _ le _ h => Filter.mem_of_superset h (dec i le)
  obtain ⟨u,hu⟩ := chainLocus_nonempty anti (fun n => hits _ (all n))
  refine ⟨i,u,v,fun n => (mem_productPoint u v _).mpr ?_⟩
  exact (u.val : Filter ℕ).sets_of_superset (hu n) fun j hj => (read j _).mp hj

theorem product_on_triangle (dec : ∀ i, Antitone (A i))
    (hd : Dense (⋃ i, chainLocus (A i))) (hc : IsCountablyCompact (⋃ i, chainLocus (A i)))
    {g : ℕ → ℕ} (inj : Triangular.support.InjOn g) :
    ∃ (i : ι) (u v : FreeUltra), ∀ n, g ⁻¹' A i n ∈ (productPoint u v).val :=
  product_on_escaping_columns dec hd hc (column_tendsto inj)

theorem exists_productPoint (dec : ∀ i, Antitone (A i))
    (hd : Dense (⋃ i, chainLocus (A i))) (hc : IsCountablyCompact (⋃ i, chainLocus (A i))) :
    ∃ u v : FreeUltra, productPoint u v ∈ ⋃ i, chainLocus (A i) := by
  obtain ⟨i,u,v,all⟩ := product_on_triangle dec hd hc Function.injective_id.injOn
  exact ⟨u,v,mem_iUnion.mpr ⟨i,all⟩⟩

end InfinitaryCombinatorics.FreeUltra
