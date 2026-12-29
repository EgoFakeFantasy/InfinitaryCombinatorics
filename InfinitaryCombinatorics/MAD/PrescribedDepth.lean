import InfinitaryCombinatorics.MAD.FiniteDomination
import InfinitaryCombinatorics.MAD.SelectorTree

/-!
# Aligning the tree at a prescribed free ultrafilter

Choose the even or the odd coordinates of a rapidly increasing sequence.
At each level, at most one of these two subsequences can have a previous
coordinate whose finite list of bounds has not yet been met.
-/

namespace InfinitaryCombinatorics.MADTheory
open Cardinal Filter Set Invariants

namespace DepthAlignment

/-- The schedule can be chosen after fixing the ultrafilter. -/
theorem sparse_coordinates (q : FreeUltra) (f : ℕ → ℕ) :
    ∃ l : ℕ → ℕ, StrictMono l ∧
      ∀ᶠ k in (q.val : Filter ℕ), ∀ i, l i < k → ∀ j ≤ l i, f j ≤ k := by
  let v : ℕ → ℕ := Nat.rec 0
    (fun _ m => max (m + 1) ((Finset.range (m+1)).sup f))
  have mono : StrictMono v := strictMono_nat_of_lt_succ fun n =>
    (Nat.lt_succ_self (v n)).trans_le (le_max_left _ _)
  have next (i j : ℕ) (le : j ≤ v i) : f j ≤ v (i+1) :=
    (Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le le))).trans
      (le_max_right _ _)
  have earlier (i m k : ℕ) (lt : i < m) (hm : v m < k) :
      ∀ j ≤ v i, f j ≤ k :=
    fun j le => ((next i j le).trans (mono.monotone (Nat.succ_le_of_lt lt))).trans hm.le
  let good := {k | ∀ i, v (2*i) < k → ∀ j ≤ v (2*i), f j ≤ k}
  rcases q.val.mem_or_compl_mem good with h | h
  · exact ⟨fun i => v (2*i),fun _ _ lt => mono (by omega),h⟩
  refine ⟨fun i => v (2*i+1),fun i j lt => mono (show 2*i+1 < 2*j+1 by omega),?_⟩
  have bad : ∀ᶠ k in (q.val : Filter ℕ), k ∉ good := h
  refine bad.mono fun k hk i hi => ?_
  change ¬ ∀ m, v (2*m) < k → ∀ j ≤ v (2*m), f j ≤ k at hk
  push Not at hk
  obtain ⟨m,hm,j,le,miss⟩ := hk
  have late : ¬ 2*m < 2*i+1 := fun hlt => miss.not_ge (earlier (2*m) (2*i+1) k hlt hi j le)
  exact earlier (2*i+1) (2*m) k (by omega) hm

/-- Every old split below the level k lies before a depth at which the
given requirement is already valid. No monotonicity of h is required. -/
theorem prescribed {ι : Type} (q : FreeUltra) (h : ι → ℕ → ℕ)
    (size : #ι < covDfin) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ b,
      ∀ᶠ k in (q.val : Filter ℕ), ∃ j, h b j ≤ k ∧ ∀ i, l i < k → l i < j := by
  obtain ⟨f,gap⟩ := gaps_of_lt_covDfin (fun _ => q) h size
  obtain ⟨l,mono,good⟩ := sparse_coordinates q f
  refine ⟨l,mono,fun b => ?_⟩
  have hit : ∀ᶠ k in (q.val : Filter ℕ), ∃ j, h b j ≤ k ∧ k < f j := gap b
  filter_upwards [good,hit] with k ok hk
  obtain ⟨j,le,lt⟩ := hk
  exact ⟨j,le,fun i hi => lt_of_not_ge fun hji => lt.not_ge (ok i hi j hji)⟩

end DepthAlignment

namespace SelectorTree

variable {C : FinSequence ℕ} {U A : Set (Set ℕ)} (T : SelectorTree C U)

/-- Alignment also works for any specified small family of old members.
The family may be selected after the level ultrafilter q is known. -/
theorem align_fixed (inc : U ⊆ A) (ha : ADFamily A) (q : FreeUltra)
    {G : Set (Set ℕ)} (sub : G ⊆ A) (size : #G < covDfin) :
    ∃ l : ℕ → ℕ, StrictMono l ∧
      ∀ x : ℕ → Bool, {j | x j = true}.Infinite → {j | x j = true} ⊆ range l →
        ∀ b ∈ G, T.select x ⁻¹' b ∉ q.val := by
  choose h good using fun (b : G) j => T.depth_bound inc ha (sub b.property) j
  obtain ⟨l,mono,align⟩ := DepthAlignment.prescribed q h size
  refine ⟨l,mono,?_⟩
  intro x inf sparse b hb hit
  have large : ∀ᶠ k in (q.val : Filter ℕ), T.select x k ∈ b := hit
  have away := (T.eventually_center_ne inf b).filter_mono q.property
  obtain ⟨k,⟨mem,ne⟩,j,le,below⟩ := ((large.and away).and (align ⟨b,hb⟩)).exists
  have incl : ones x k ⊆ Finset.range j := by
    intro m hm
    obtain ⟨lt,trueAt⟩ := mem_ones.mp hm
    obtain ⟨i,rfl⟩ := sparse trueAt
    exact Finset.mem_range.mpr (below i lt)
  have dis := good ⟨b,hb⟩ j k le _ incl ne
  exact disjoint_left.mp dis (T.select_block x k) ⟨T.select_center x k,mem⟩

end SelectorTree
end InfinitaryCombinatorics.MADTheory
