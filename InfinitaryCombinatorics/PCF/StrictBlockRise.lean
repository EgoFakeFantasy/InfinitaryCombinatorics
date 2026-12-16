import InfinitaryCombinatorics.PCF.StrictBlockLadder

/-!
# Preserving the two inequalities after the common countable thinning
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}
  {D : Set (Iio i)} {a d : ℕ} {S : Set (Point δ)}

/-- The upper comparison is **recomputed** on the ladder. In
particular this does not use any putative monotonicity of the map
from the original high readings to their ladder readings. -/
theorem FullRowsOn.strict_ladder (p : FullRowsOn k U i a τ)
    (h : CutRowData k μ G C) (q : TracePlateau k μ G T d)
    (ha : d ≤ a) (hU : CutLaw T i U) (hi : Order.cof (Iio i) = ℵ₀) :
    ∃ e c, StrictBlockLadder k T i a e c := by
  choose r hr hv hl using fun n => p.2.2 (a+n) (Nat.le_add_right a n)
  let β : ℕ → Cardinal.{u}
    | 0 => τ
    | n+1 => r n
  have ht (n) : HasTrueCofinality (frame (fun l => horizontalRow k (aboveSlot a n l) l) U)
      (length (β n)) := by
    cases n with
    | zero => exact p.1
    | succ n => exact hv n
  have hg := hU.gap_of_above h p.1
    ((Order.succ_le_of_lt (lt_omegaStep _)).trans_lt ((lt_omegaStep _).trans p.2.1))
  obtain ⟨e,c,w,hc,hrep⟩ := hU.square_representations
    (M := fun _ _ => True) h hi (fun _ => U.eventually_of_forall (fun _ => trivial)) ht hg
  have he : omegaStep (omegaStep (k i)) ≤ omegaSquareStep (k i) :=
    le_ciSup (f := fun n : ℕ => omegaStep^[n] (k i)) Cardinal.bddAbove_of_small 2
  obtain ⟨Z,hZ,hz⟩ := exists_ultrafilterDual_ideal_extending _
    (Ideal.finiteSet_isProper (I := ℕ) |>.pushforward e)
  have hcut : CutLaw T i Z :=
    ⟨hZ,hz _ ((Ideal.finiteSet ℕ).eventually_of_forall w.sites),fun t ht => hz _ (w.finalSeg t ht)⟩
  refine ⟨e,c,w,(hc 0).2.elim (fun h' => p.2.1.trans_eq h'.symm) (fun h' => he.trans_lt h'),
    fun n => ⟨?_,?_⟩,hrep⟩
  · exact (hc (n+1)).2.elim (fun h' => (hl n).trans_eq h'.symm)
      (fun h' => (finStep_lt_omegaStep _ _).le.trans (he.trans h'.le))
  · exact q.pure_le_terminal h.aleph h.size h.system hcut (w.stable Z hZ hz 0)
      (ha.trans (Nat.le_add_right a n)) (w.stable Z hZ hz (n+1))

end InfinitaryCombinatorics.PCF
