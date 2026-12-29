import InfinitaryCombinatorics.MAD.PositivePackets
import InfinitaryCombinatorics.MAD.Spectrum
import InfinitaryCombinatorics.MAD.OmegaStar

/-!
# Avoidance of locally finite rows

Thin positive packets until the sets of rows they meet are disjoint.
Each free ultrafilter can then rule out at most one of continuum many
almost disjoint choices of packet indices.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Filter Cardinal SetIdeal

/-- Simultaneous avoidance for countably many disjoint finite blocks. -/
theorem avoid_disjoint_blocks {U : Set FreeUltra} (few : #U < 𝔠)
    (L : ℕ → Set ℕ) (fin : ∀ n, (L n).Finite)
    (pair : Pairwise fun i j => Disjoint (L i) (L j)) :
    ∃ S : Set ℕ, S.Infinite ∧ ∀ p ∈ U, (⋃ n ∈ S, L n) ∉ p.val := by
  obtain ⟨M,hm,card⟩ := spectrum_max.1
  let B (s : Set ℕ) := ⋃ i ∈ s, L i
  by_contra fail
  have bad (s : M) : ∃ p : U, B s.val ∈ p.val.val := by
    by_contra none
    exact fail ⟨s.val,hm.1.2.1 _ s.property,fun p hp hit => none ⟨⟨p,hp⟩,hit⟩⟩
  choose q hq using bad
  have inj : Function.Injective q := by
    intro s t eq
    by_contra ne
    have ht : B t.val ∈ (q s).val.val := by rw [eq]; exact hq t
    have hits : B s.val ∩ B t.val ∈ (q s).val.val :=
      inter_mem (f := ((q s).val.val : Filter ℕ)) (hq s) ht
    apply FreeUltra.infinite (p := (q s).val) hits
    have small := hm.1.2.2 _ s.property _ t.property (fun e => ne (Subtype.ext e))
    apply (small.biUnion fun i _ => fin i).subset
    intro n hn
    obtain ⟨i,hi,mi⟩ := mem_iUnion₂.mp hn.1
    obtain ⟨j,hj,mj⟩ := mem_iUnion₂.mp hn.2
    have same : i = j := by
      by_contra h
      exact disjoint_left.mp (pair h) mi mj
    subst j
    exact mem_iUnion₂.mpr ⟨i,⟨hi,hj⟩,mi⟩
  exact few.not_ge (card.ge.trans (mk_le_of_injective inj))

/-- A positive refinement disjoint from almost every row as measured by
each ultrafilter in the prescribed family. -/
theorem ADMod.avoid_locally_finite_rows {J : SetIdeal ℕ} {A : Set (Set ℕ)}
    {Y : Set ℕ} (ha : ADMod J A) (hj : Admissible J) (fs : FSigma J)
    (pos : Positive (generatedMod J A) Y) {U : Set FreeUltra} (few : #U < 𝔠)
    (C : ℕ → Set ℕ) (cf : ∀ n, (C n).Finite) (loc : ∀ x, {k | x ∈ C k}.Finite) :
    ∃ X ⊆ Y, Positive (generatedMod J A) X ∧
      ∀ p ∈ U, ∀ᶠ k in (p.val : Filter ℕ), Disjoint X (C k) := by
  let avoid (n : ℕ) := ⋃ k ∈ Iio n, C k
  obtain ⟨P,spec,large⟩ := ha.positive_packets hj fs pos avoid
    (fun n => (finite_Iio n).biUnion fun k _ => cf k)
  let L (n : ℕ) := ⋃ x ∈ P n, {k | x ∈ C k}
  have fin (n : ℕ) : (L n).Finite := (spec n).1.biUnion fun x _ => loc x
  have low {n k : ℕ} (hit : k ∈ L n) : n ≤ k := by
    obtain ⟨x,hx,hk⟩ := mem_iUnion₂.mp hit
    exact le_of_not_gt fun lt => ((spec n).2 hx).2 (mem_iUnion₂.mpr ⟨k,lt,hk⟩)
  have bound (n : ℕ) : ∃ m : ℕ, ∀ k ∈ L n, k ≤ m := (fin n).bddAbove
  choose m hm using bound
  let r : ℕ → ℕ := Nat.rec 0 (fun _ a => max (a + 1) (m a + 1))
  have mono : StrictMono r := strictMono_nat_of_lt_succ fun i =>
    (Nat.lt_succ_self (r i)).trans_le (le_max_left _ _)
  have dis (i j : ℕ) (lt : i < j) : Disjoint (L (r i)) (L (r j)) := by
    refine disjoint_left.mpr fun k hi hj' => ?_
    have late : m (r i) < r (i + 1) :=
      (Nat.lt_succ_self _).trans_le (le_max_right _ _)
    exact late.not_ge ((mono.monotone (show i + 1 ≤ j from lt)).trans ((low hj').trans (hm _ _ hi)))
  have pair : Pairwise (fun i j => Disjoint (L (r i)) (L (r j))) :=
    fun i j ne => (lt_or_gt_of_ne ne).elim (dis i j) (fun h => (dis j i h).symm)
  obtain ⟨T,inf,out⟩ := avoid_disjoint_blocks few (fun i => L (r i)) (fun i => fin (r i)) pair
  refine ⟨⋃ n ∈ r '' T, P n,?_,large (r '' T) (inf.image mono.injective.injOn),?_⟩
  · intro x hx
    obtain ⟨n,_,hn⟩ := mem_iUnion₂.mp hx
    exact ((spec n).2 hn).1
  intro p hp
  have miss : ∀ᶠ k in (p.val : Filter ℕ), k ∉ ⋃ i ∈ T, L (r i) :=
    Ultrafilter.compl_mem_iff_notMem.mpr (out p hp)
  refine miss.mono fun k hk => disjoint_left.mpr fun x hx hxc => hk ?_
  obtain ⟨_,⟨i,hi,rfl⟩,hxi⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨i,hi,mem_iUnion₂.mpr ⟨x,hxi,hxc⟩⟩

end InfinitaryCombinatorics.MADTheory
