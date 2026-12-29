import InfinitaryCombinatorics.MAD.SupportGapCode
import InfinitaryCombinatorics.Invariants.Groupwise
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Perfect

/-!
# Sparse Cantor subspaces above a Baire sequence

Keep only a prescribed sequence of coordinates. Adding a single late bit
approximates every finite support by distinct finite supports. Spacing the
coordinates according to prefix maxima makes the gap bounds valid for every
infinite subsequence, even if it skips arbitrarily many allowed coordinates.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Filter Topology Invariants

private def supportedOn (p : ℕ → ℕ) : Set (ℕ → Bool) :=
  {x | ∀ i, x i = true → i ∈ range p}

private theorem supportedOn_compact (p : ℕ → ℕ) : IsCompact (supportedOn p) := by
  have he : supportedOn p = ⋂ i, {x : ℕ → Bool | x i = true → i ∈ range p} := by
    ext x
    simp only [supportedOn,mem_ofPred_eq,mem_iInter]
  rw [he]
  apply IsClosed.isCompact
  refine isClosed_iInter fun i => ?_
  exact (isClosed_discrete {b : Bool | b = true → i ∈ range p}).preimage
    (continuous_apply (A := fun _ : ℕ => Bool) i)

private theorem supportedOn_preperfect {p : ℕ → ℕ} (hp : StrictMono p) :
    Preperfect (supportedOn p ∩ FiniteOnes) := by
  rw [preperfect_iff_nhds]
  intro x hx U hU
  have fin : {i | x i = true}.Finite := hx.2
  obtain ⟨b,hb⟩ := fin.bddAbove
  let y (n i : ℕ) := if i = p n then true else x i
  have conv : Tendsto y atTop (𝓝 x) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_nhds_of_eventually_eq ?_
    exact (eventually_gt_atTop i).mono fun n hn =>
      ite_eq_right (ne_of_lt (hn.trans_le (hp.id_le n)))
  have inside : ∀ᶠ n in atTop, y n ∈ U :=
    conv.eventually (show ∀ᶠ z in 𝓝 x, z ∈ U from hU)
  obtain ⟨n,hu,hn⟩ := (inside.and (eventually_gt_atTop b)).exists
  have old (i : ℕ) (hi : y n i = true) (ne : i ≠ p n) : x i = true :=
    (show y n i = x i from ite_eq_right ne).symm.trans hi
  refine ⟨y n,⟨hu,?_,?_⟩,?_⟩
  · intro i hi
    by_cases e : i = p n
    · exact ⟨n,e.symm⟩
    exact hx.1 i (old i hi e)
  · apply (fin.insert (p n)).subset
    intro i hi
    by_cases e : i = p n
    · exact Or.inl e
    exact Or.inr (old i hi e)
  · intro he
    have hit : x (p n) = true := by rw [← he]; simp [y]
    exact hn.not_ge ((hp.id_le n).trans (hb hit))

/-- Every prescribed pointwise gap bound holds throughout the infinite-support
part of a compact set whose finite supports are nonempty and dense-in-themselves. -/
theorem exists_sparse_cantor (h : ℕ → ℕ) :
    ∃ K : Set (ℕ → Bool), IsCompact K ∧ (K ∩ FiniteOnes).Nonempty ∧
      Preperfect (K ∩ FiniteOnes) ∧
      ∀ x : {x : ℕ → Bool // {n | x n = true}.Infinite},
        x.val ∈ K → ∀ n, h n ≤ supportGapHomeomorph x n := by
  obtain ⟨p,hp,start,gap⟩ := thin_gaps (Ici_infinite (h 0))
    (fun m => m + (Finset.range (m + 2)).sup h)
  refine ⟨supportedOn p,supportedOn_compact p,?_,supportedOn_preperfect hp,?_⟩
  · exact ⟨fun _ => false,by simp [supportedOn,FiniteOnes]⟩
  intro x hx n
  let a := Nat.nth (fun i => x.val i = true)
  have ha : StrictMono a := Nat.nth_strictMono (p := fun i => x.val i = true) x.property
  have sub (k : ℕ) : a k ∈ range p :=
    hx _ (Nat.nth_mem_of_infinite (p := fun i => x.val i = true) x.property k)
  cases n with
  | zero =>
    change h 0 ≤ a 0
    exact start (sub 0)
  | succ n =>
    change h (n + 1) ≤ a (n + 1) - (a n + 1)
    obtain ⟨i,hi⟩ := sub n
    obtain ⟨j,hj⟩ := sub (n + 1)
    have ij : i < j := hp.lt_iff_lt.mp (by rw [hi,hj]; exact ha (Nat.lt_succ_self n))
    have step : a n + (Finset.range (a n + 2)).sup h < a (n + 1) := by
      rw [← hi,← hj]
      exact (gap i).trans_le (hp.monotone (Nat.succ_le_of_lt ij))
    have le : n ≤ a n := ha.id_le n
    have bound : h (n + 1) ≤ (Finset.range (a n + 2)).sup h :=
      Finset.le_sup (f := h) (Finset.mem_range.mpr (by omega))
    omega

end InfinitaryCombinatorics.MADTheory
