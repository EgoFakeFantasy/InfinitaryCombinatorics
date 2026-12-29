import InfinitaryCombinatorics.Invariants.Splitting
import Mathlib.Order.PiLex
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Orienting a countable crowded subspace of Cantor space

For each point, prefix length and direction, reserve a fresh coordinate
at which another point first differs. A single coordinatewise involution
then puts that neighbor on the requested side in lexicographic order.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Topology

variable {X : Type} [TopologicalSpace X]

/-- The possible first differences with x after its first n bits. -/
private def splitLevels (f : X → ℕ → Bool) (x : X) (n : ℕ) : Set ℕ :=
  {m | n ≤ m ∧ ∃ y : X, (∀ i < m, f x i = f y i) ∧ f x m ≠ f y m}

private theorem splitLevels_infinite {f : X → ℕ → Bool} (e : IsEmbedding f)
    (crowded : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U → ∃ y ∈ U, y ≠ x)
    (x : X) (n : ℕ) : (splitLevels f x n).Infinite := by
  intro fin
  obtain ⟨b,hb⟩ := fin.bddAbove
  let l := max n (b + 1)
  obtain ⟨y,hy,ne⟩ := crowded x (f ⁻¹' PiNat.cylinder (f x) l)
    ((PiNat.isOpen_cylinder _ _ _).preimage e.continuous) (PiNat.self_mem_cylinder _ _)
  have hne : f y ≠ f x := e.injective.ne ne
  have hi := (PiNat.mem_cylinder_iff_le_firstDiff hne l).mp hy
  have hit : PiNat.firstDiff (f y) (f x) ∈ splitLevels f x n :=
    ⟨(le_max_left _ _).trans hi,y,fun _ h => (PiNat.apply_eq_of_lt_firstDiff h).symm,
      (PiNat.apply_firstDiff_ne hne).symm⟩
  exact Nat.not_succ_le_self b ((le_max_right _ _).trans (hi.trans (hb hit)))

private theorem toggle_embedding (mask : ℕ → Bool) :
    IsEmbedding (fun z : ℕ → Bool => fun i => xor (z i) (mask i)) := by
  let t (z : ℕ → Bool) (i : ℕ) := xor (z i) (mask i)
  have cont : Continuous t := by
    refine continuous_pi fun i => ?_
    exact (continuous_of_discreteTopology (f := fun b : Bool => xor b (mask i))).comp
      (continuous_apply (A := fun _ : ℕ => Bool) i)
  have inv : Function.LeftInverse t t := by
    intro z
    funext i
    change xor (xor (z i) (mask i)) (mask i) = z i
    cases z i <;> cases mask i <;> rfl
  exact inv.isEmbedding cont cont

private theorem toggle_pair (a b c : Bool) (h : a ≠ b) :
    xor a (xor a c) = c ∧ xor b (xor a c) = !c := by
  cases a <;> cases b <;> cases c <;> first | exact ⟨rfl,rfl⟩ | exact (h rfl).elim

/-- Every prefix neighborhood contains points strictly below and strictly
above its center in the lexicographic order of the new embedding. -/
theorem orient_cantor [Countable X] [Nonempty X] {f : X → ℕ → Bool} (e : IsEmbedding f)
    (crowded : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U → ∃ y ∈ U, y ≠ x) :
    ∃ g : X → ℕ → Bool, IsEmbedding g ∧ ∀ (x : X) (n : ℕ),
      (∃ y : X, (∀ i < n, g x i = g y i) ∧ toLex (g y) < toLex (g x)) ∧
      (∃ y : X, (∀ i < n, g x i = g y i) ∧ toLex (g x) < toLex (g y)) := by
  obtain ⟨q,hq⟩ := exists_surjective_nat (X × ℕ × Bool)
  let A (k : ℕ) := splitLevels f (q k).1 (q k).2.1
  have inf (k : ℕ) : (A k).Infinite := splitLevels_infinite e crowded _ _
  let r := Invariants.risingSelector A inf
  have inj : Function.Injective r := (Invariants.risingSelector_strictMono A inf).injective
  -- At the reserved bit the indicated point must have the requested value.
  let tag (k : ℕ) := xor (f (q k).1 (r k)) (q k).2.2
  let mask := Function.extend r tag (fun _ => false)
  let g (x : X) (i : ℕ) := xor (f x i) (mask i)
  have realize (x : X) (n : ℕ) (c : Bool) :
      ∃ (y : X) (m : ℕ), n ≤ m ∧ (∀ i < m, g x i = g y i) ∧
        g x m = c ∧ g y m = !c := by
    obtain ⟨k,hk⟩ := hq (x,n,c)
    have level : r k ∈ splitLevels f (q k).1 (q k).2.1 :=
      Invariants.risingSelector_mem A inf k
    rw [hk] at level
    obtain ⟨hn,y,same,diff⟩ := level
    have code : mask (r k) = xor (f x (r k)) c := by
      have h : mask (r k) = tag k := inj.extend_apply tag _ k
      unfold tag at h
      rw [hk] at h
      exact h
    refine ⟨y,r k,hn,fun i hi => congrArg (fun b => xor b (mask i)) (same i hi),?_⟩
    simp only [g,code]
    exact toggle_pair _ _ c diff
  refine ⟨g,(toggle_embedding mask).comp e,fun x n => ⟨?_,?_⟩⟩
  · obtain ⟨y,m,hm,same,hx,hy⟩ := realize x n true
    exact ⟨y,fun i hi => same i (hi.trans_le hm),m,fun i hi => (same i hi).symm,
      Bool.lt_iff.mpr ⟨hy,hx⟩⟩
  · obtain ⟨y,m,hm,same,hx,hy⟩ := realize x n false
    exact ⟨y,fun i hi => same i (hi.trans_le hm),m,same,Bool.lt_iff.mpr ⟨hx,hy⟩⟩

end InfinitaryCombinatorics.MADTheory
