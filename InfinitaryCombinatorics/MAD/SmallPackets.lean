import InfinitaryCombinatorics.MAD.DenseSmall
import InfinitaryCombinatorics.MAD.ArbitraryWidth
import InfinitaryCombinatorics.MAD.TraceRestriction

/-!
# Bounded finite witnesses and tall P-ideals

At each of countably many tests the required witnesses have a uniform
size bound, which can grow with the test. Tallness thins a sequence of
witnesses at one test. The P-ideal property handles all the tests at once.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set MADTheory

/-- The size bound is per test, independent of the positive set. -/
def BoundedBlockers (J : SetIdeal ℕ) : Prop :=
  ∃ F : ℕ → Set (Finset ℕ), (∀ n, ∃ r : ℕ, ∀ t ∈ F n, t.card ≤ r) ∧
    ∀ s : Set ℕ, Positive J s ↔ ∀ n, ∃ t ∈ F n, (t : Set ℕ) ⊆ s

variable {J L : SetIdeal ℕ}

theorem BoundedBlockers.fsigma (h : BoundedBlockers J) : FSigma J := by
  obtain ⟨F,_,test⟩ := h
  let U (t : Finset ℕ) := ⋂ i ∈ (t : Set ℕ), {x : ℕ → Bool | x i = true}
  have op (t : Finset ℕ) : IsOpen (U t) := t.finite_toSet.isOpen_biInter fun i _ =>
    (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply (A := fun _ : ℕ => Bool) i)
  refine ⟨fun n => (⋃ t ∈ F n, U t)ᶜ,
    fun _ => (isOpen_iUnion fun t => isOpen_iUnion fun _ => op t).isClosed_compl,?_⟩
  ext x
  apply not_iff_not.mp
  change Positive J {i | x i = true} ↔ _
  rw [test]
  constructor
  · intro hs code
    obtain ⟨n,out⟩ := mem_iUnion.mp code
    obtain ⟨t,mem,sub⟩ := hs n
    exact out (mem_iUnion₂.mpr ⟨t,mem,mem_iInter₂.mpr fun _ m => sub m⟩)
  intro outside n
  have hx : x ∈ ⋃ t ∈ F n, U t :=
    by_contra fun miss => outside (mem_iUnion.mpr ⟨n,miss⟩)
  obtain ⟨t,mem,all⟩ := mem_iUnion₂.mp hx
  exact ⟨t,mem,fun i hi => mem_iInter₂.mp all i hi⟩

theorem blockWidth_boundedBlockers (C : ℕ → Set ℕ) : BoundedBlockers (blockWidth C) := by
  let F (k : ℕ) := {t : Finset ℕ | t.card = k+1 ∧ ∃ n, (t : Set ℕ) ⊆ C n}
  refine ⟨F,fun k => ⟨k+1,fun _ ht => ht.1.le⟩,fun s => ?_⟩
  change (¬ ∃ k : ℕ, ∀ n, (s ∩ C n).encard ≤ (k : ENat)) ↔ _
  push Not
  apply forall_congr'
  intro k
  constructor
  · rintro ⟨n,lt⟩
    rw [← ENat.natCast_add_one_le_iff,← Nat.cast_succ] at lt
    obtain ⟨T,sub,card⟩ := exists_subset_encard_eq lt
    have ht := finite_of_encard_eq_coe card
    refine ⟨ht.toFinset,⟨?_,n,?_⟩,?_⟩
    · rw [ht.encard_eq_coe_toFinset_card,Nat.cast_inj] at card
      exact card
    · rw [Finite.coe_toFinset]
      exact sub.trans inter_subset_right
    rw [Finite.coe_toFinset]
    exact sub.trans inter_subset_left
  rintro ⟨t,⟨card,n,inc⟩,sub⟩
  refine ⟨n,lt_of_lt_of_le ?_ (encard_le_encard (subset_inter sub inc))⟩
  rw [encard_coe_eq_coe_finsetCard,card,Nat.cast_lt]
  exact Nat.lt_succ_self _

private theorem small_values (hl : Admissible L) (ht : Tall L)
    {D : Set ℕ} (inf : D.Infinite) (f : ℕ → ℕ) :
    ∃ E ⊆ D, E.Infinite ∧ L.Small (· ∈ f '' E) := by
  rcases (f '' D).finite_or_infinite with fin | many
  · exact ⟨D,Subset.rfl,inf,hl.finite_small fin⟩
  obtain ⟨S,sub,live,sm⟩ := ht _ many
  refine ⟨D ∩ f ⁻¹' S,inter_subset_left,?_,L.subset_small sm ?_⟩
  · intro fin
    refine live ((fin.image f).subset ?_)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := sub hy
    exact ⟨x,⟨hx,hy⟩,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  exact hx.2

/-- Every infinite set of indices has an infinite subset on which the
whole union of bounded finite packets is small. -/
theorem Tall.small_packets (ht : Tall L) (hl : Admissible L) {D : Set ℕ}
    (inf : D.Infinite) (P : ℕ → Finset ℕ) {r : ℕ} (bound : ∀ n, (P n).card ≤ r) :
    ∃ E ⊆ D, E.Infinite ∧ L.Small (· ∈ ⋃ n ∈ E, (P n : Set ℕ)) := by
  induction r generalizing P with
  | zero =>
    refine ⟨D,Subset.rfl,inf,L.subset_small L.empty_small ?_⟩
    intro x hx
    obtain ⟨n,_,xn⟩ := mem_iUnion₂.mp hx
    have ne : (P n).Nonempty := ⟨x,xn⟩
    exact ((Nat.not_lt_zero _) ((Finset.card_pos.mpr ne).trans_le (bound n))).elim
  | succ r ih =>
    have pick (n) : ∃ x : ℕ, (P n).Nonempty → x ∈ P n := by
      by_cases non : (P n).Nonempty
      · exact ⟨non.choose,fun _ => non.choose_spec⟩
      exact ⟨0,fun m => (non m).elim⟩
    choose x mem using pick
    let Q (n) := (P n).erase (x n)
    have cap (n) : (Q n).card ≤ r := by
      by_cases non : (P n).Nonempty
      · exact Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem (mem n non)).trans_le (bound n))
      simp [Q,Finset.not_nonempty_iff_eq_empty.mp non]
    obtain ⟨T,inc,many,small⟩ := ih Q cap
    obtain ⟨E,sub,live,sm⟩ := small_values hl ht many x
    refine ⟨E,sub.trans inc,live,L.subset_small (L.union_small small sm) ?_⟩
    intro y hy
    obtain ⟨n,hn,yn⟩ := mem_iUnion₂.mp hy
    by_cases same : y = x n
    · exact Or.inr ⟨n,hn,same.symm⟩
    exact Or.inl (mem_iUnion₂.mpr ⟨n,sub hn,Finset.mem_erase.mpr ⟨same,yn⟩⟩)

/-- The map may have infinite fibres. If the image of a finite cut is
already sufficient, there is no need to build an escaping sequence. -/
theorem BoundedBlockers.dense_image (test : BoundedBlockers J)
    (hl : Admissible L) (ht : Tall L) (hp : PIdeal L) (p : ℕ → ℕ) :
    DenseSmall J (L.restrictAlong p) := by
  intro X pos
  by_contra miss
  have avoid (n : ℕ) : Positive J (X \ p ⁻¹' Iio n) := by
    intro sm
    have live : Positive J (X ∩ p ⁻¹' Iio n) := by
      intro bad
      apply pos
      exact J.subset_small (J.union_small bad sm) fun x hx =>
        (Classical.em (p x < n)).imp (fun m => ⟨hx,m⟩) (fun m => ⟨hx,m⟩)
    exact miss ⟨_,inter_subset_left,live,(small_restrictAlong_iff _ _ _).mpr
      (hl.finite_small ((finite_Iio n).subset
        ((image_mono inter_subset_right).trans (image_preimage_subset _ _))))⟩
  obtain ⟨F,bounded,hF⟩ := test
  choose t mem sub using fun k n => (hF _).mp (avoid n) k
  have thin (k) : ∃ D : Set ℕ, D.Infinite ∧
      L.Small (· ∈ ⋃ n ∈ D, ((t k n).image p : Set ℕ)) := by
    obtain ⟨r,b⟩ := bounded k
    obtain ⟨D,_,inf,sm⟩ := ht.small_packets hl infinite_univ
      (fun n => (t k n).image p) (r := r) fun n =>
        Finset.card_image_le.trans (b _ (mem k n))
    exact ⟨D,inf,sm⟩
  choose D many small using thin
  obtain ⟨S,sm,cover⟩ := hp
    (fun k => ⋃ n ∈ D k, ((t k n).image p : Set ℕ)) small
  refine miss ⟨X ∩ p ⁻¹' S,inter_subset_left,(hF _).mpr ?_,
    (small_restrictAlong_iff _ _ _).mpr (L.subset_small sm
      fun _ m => image_preimage_subset _ _ (image_mono inter_subset_right m))⟩
  intro k
  have few : ((⋃ n ∈ D k, ((t k n).image p : Set ℕ)) \ S).Finite := cover k
  obtain ⟨N,cap⟩ := few.bddAbove
  obtain ⟨n,hn,late⟩ := (many k).exists_gt N
  refine ⟨t k n,mem k n,fun x hx => ⟨(sub k n hx).1,?_⟩⟩
  by_contra out
  have le : n ≤ p x := le_of_not_gt (sub k n hx).2
  apply late.not_ge
  refine le.trans (cap ?_)
  exact ⟨mem_iUnion₂.mpr ⟨n,hn,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩,out⟩

theorem BoundedBlockers.not_katetov (test : BoundedBlockers J)
    (hj : Admissible J) (hl : Admissible L) (ht : Tall L) (hp : PIdeal L) :
    ¬ Katetov L J := by
  rintro ⟨p,map⟩
  obtain ⟨Y,_,pos,sm⟩ := test.dense_image hl ht hp p univ hj.1
  exact pos (J.subset_small (map _ ((small_restrictAlong_iff _ _ _).mp sm))
    fun _ m => mem_image_of_mem _ m)

end InfinitaryCombinatorics.SetIdeal
