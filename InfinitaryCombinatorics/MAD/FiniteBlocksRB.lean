import InfinitaryCombinatorics.MAD.FSigmaDiagonal
import InfinitaryCombinatorics.Filters.Points

/-!
# Finite blocks for an admissible Fσ ideal

Each interval contains witnesses to the first finitely many positivity
tests. Thus every union of infinitely many intervals is positive.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set

theorem FSigma.fin_rb {J : SetIdeal ℕ} (h : FSigma J) (ha : Admissible J) :
    RudinBlass (PcfProject.Ideal.finiteSet ℕ) J := by
  obtain ⟨F,hF⟩ := h.blockers
  have pos (m : ℕ) : Positive J (Ici m) := by
    intro hs
    exact ha.1 (J.subset_small (J.union_small (ha.finite_small (finite_lt_nat m)) hs)
      (fun k _ => lt_or_ge k m))
  choose t ht lo using fun m i => (hF _).mp (pos m) i
  have step (n m : ℕ) : ∃ l : ℕ, m < l ∧ ∀ i ≤ n, ∀ k ∈ t m i, k < l := by
    obtain ⟨b,hb⟩ := ((finite_Iic n).biUnion (fun i _ => (t m i).finite_toSet)).bddAbove
    refine ⟨max m b + 1,Nat.lt_succ_of_le (le_max_left _ _),fun i hi k hk => ?_⟩
    exact Nat.lt_succ_of_le ((hb (mem_iUnion₂.mpr ⟨i,hi,hk⟩)).trans (le_max_right _ _))
  choose nextCut hn using step
  let p : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 nextCut
  have inc : StrictMono p := strictMono_nat_of_lt_succ fun n => (hn n (p n)).1
  have ex (k : ℕ) : ∃ n, k < p (n+1) := ⟨k,(Nat.lt_succ_self _).trans_le (inc.id_le _)⟩
  let f (k : ℕ) := Nat.find (ex k)
  have bound (k : ℕ) : k < p (f k + 1) := Nat.find_spec (ex k)
  have fin : FiniteToOne f := by
    apply (finiteToOne_iff _).mpr
    intro n
    apply (finite_lt_nat (p (n+1))).subset
    intro k hk
    exact (show f k = n from hk) ▸ bound k
  refine ⟨f,fin,PcfProject.Ideal.ext fun s => ⟨fun hs => ?_,
    fun hs => ha.finite_small (fin {i | s i} hs)⟩⟩
  change {i | s i}.Finite
  by_contra hi
  refine ((hF (f ⁻¹' {i | s i})).mpr ?_) hs
  intro i
  obtain ⟨n,hn',hin⟩ := (show {i | s i}.Infinite from hi).exists_gt i
  refine ⟨t (p n) i,ht _ _,fun k hk => ?_⟩
  have up : k < p (n+1) := (hn n (p n)).2 i hin.le k hk
  have eq : f k = n := le_antisymm (Nat.find_min' (ex k) up) (le_of_not_gt fun lt =>
    ((bound k).trans_le (inc.monotone (Nat.succ_le_of_lt lt))).not_ge (lo _ _ hk))
  exact show s (f k) from eq.symm ▸ hn'

end InfinitaryCombinatorics.SetIdeal
