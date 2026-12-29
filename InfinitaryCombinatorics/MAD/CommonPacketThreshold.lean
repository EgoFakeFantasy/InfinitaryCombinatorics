import InfinitaryCombinatorics.MAD.CommonChainBound
import InfinitaryCombinatorics.Invariants.Groupwise
import InfinitaryCombinatorics.Invariants.CategoryBounds

/-!
# The cutoff for positive unions along every infinite subsequence

An eventual bound on packet costs yields a single pseudointersection
and a common finite-to-one projection there. In particular the same
finite pieces work for every infinite set of indices. The first failure
is 𝔟 even along a prescribed chain of infinite sets.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set Cardinal Invariants
open PcfProject.Ideal (finiteSet)
variable {I : Type} {D : ℕ → Set ℕ} {K : I → SetIdeal ℕ}

def ProjectsAlong (K : I → SetIdeal ℕ) (D : ℕ → Set ℕ) : Prop :=
  ∃ Z ⊆ D 0, (∀ n, AlmostSubset Z (D n)) ∧ ∃ q : ℕ → ℕ,
    FiniteToOne q ∧ ∀ i, ((K i).localize (· ∈ Z)).pushforward q = finiteSet ℕ

theorem common_projection_along (dec : Antitone D) (size : #I < boundingNumber)
    (ad : ∀ i, Admissible (K i)) (packs : ∀ i, DiagonalPackets (K i) D) :
    ProjectsAlong K D := by
  choose P spec live using packs
  choose g bound using fun i n => (spec i n).1.bddAbove
  obtain ⟨f,dom⟩ := Cichon.bound_family size g
  obtain ⟨a,inc,_,gap⟩ := thin_gaps (infinite_univ : (Set.univ : Set ℕ).Infinite) f
  let Z := chainCut D (fun n => f n + 1)
  have sub : Z ⊆ D 0 := by
    intro x hx
    obtain ⟨n,m,_⟩ := mem_iUnion.mp hx
    exact dec (Nat.zero_le _) m
  have ex (k : ℕ) : ∃ n, k < a (n+1) := ⟨k,(Nat.lt_succ_self _).trans_le (inc.id_le _)⟩
  let q (k : ℕ) := Nat.find (ex k)
  have right (k : ℕ) : k < a (q k + 1) := Nat.find_spec (ex k)
  have read (n k : ℕ) (lo : a n ≤ k) (hi : k < a (n+1)) : q k = n :=
    le_antisymm (Nat.find_min' (ex k) hi) (le_of_not_gt fun lt =>
      ((right k).trans_le (inc.monotone (Nat.succ_le_of_lt lt))).not_ge lo)
  have fq : FiniteToOne q := by
    apply (finiteToOne_iff _).mpr
    intro n
    exact (finite_Iio (a (n+1))).subset fun k h => (show q k = n from h) ▸ right k
  refine ⟨Z,sub,(chainPIdeal_small D _).mp (chainCut_small dec _),q,fq,fun i => ?_⟩
  refine PcfProject.Ideal.ext fun S => ⟨fun sm => ?_,fun h =>
    (K i).subset_small ((ad i).finite_small (fq {n | S n} h)) fun _ m => m.1⟩
  change {n | S n}.Finite
  by_contra inf
  change {n | S n}.Infinite at inf
  obtain ⟨N,tail⟩ := dom i
  have many := (inf.sdiff (finite_Iio N)).image inc.injective.injOn
  apply live i _ many
  apply (K i).subset_small sm
  intro x hx
  obtain ⟨_,⟨n,hn,rfl⟩,m⟩ := mem_iUnion₂.mp hx
  obtain ⟨mem,lo⟩ := (spec i (a n)).2 m
  have late : N ≤ n := le_of_not_gt hn.2
  have le := (bound i (a n) m).trans (tail _ (late.trans (inc.id_le n)))
  exact ⟨(show S (q x) by rw [read n x lo (le.trans_lt (gap n))]; exact hn.1),
    mem_iUnion.mpr ⟨a n,mem,Nat.lt_succ_of_le le⟩⟩

theorem projection_threshold_along (dec : Antitone D) (inf : ∀ n, (D n).Infinite) :
    IsLeast {κ : Cardinal.{0} | ∃ (I : Type) (K : I → SetIdeal ℕ), #I = κ ∧
      (∀ i, Admissible (K i) ∧ FSigma (K i) ∧ ¬ Tall (K i) ∧
        ∀ n, Positive (K i) (D n)) ∧ ¬ ProjectsAlong K D} boundingNumber := by
  constructor
  · choose y mem high using fun n k => (inf n).exists_gt k
    let e : ℕ → ℕ := Nat.rec (y 0 0) (fun n k => y (n+1) k)
    have inc : StrictMono e := strictMono_nat_of_lt_succ fun n => high (n+1) (e n)
    have row (n) : e n ∈ D n := by
      cases n with
      | zero => exact mem 0 0
      | succ n => exact mem (n+1) (e n)
    obtain ⟨f,mono,_,unb⟩ := increasing_unbounded_family
    let x (i : boundingNumber.ord.ToType) (n : ℕ) := e (f i n + n)
    have strict (i) : StrictMono (x i) :=
      fun _ _ lt => inc (add_lt_add_of_le_of_lt (mono i lt.le) lt)
    have many (i n) : (D n ∩ range (x i)).Infinite := by
      intro h
      obtain ⟨M,cap⟩ := h.bddAbove
      let j := max n M + 1
      have first : n ≤ j := (le_max_left n M).trans (Nat.le_succ _)
      have last : M < j := (le_max_right n M).trans_lt (Nat.lt_succ_self _)
      exact (last.trans_le ((strict i).id_le j)).not_ge (cap
        ⟨dec (first.trans (Nat.le_add_left _ _)) (row _),mem_range_self j⟩)
    let J (i) := (finiteSet ℕ).localize (· ∈ range (x i))
    refine ⟨_,J,mk_ord_toType _,fun i => finite_trace_along (many i),?_⟩
    rintro ⟨Z,_,_,q,fq,test⟩
    obtain ⟨g,bound⟩ := fq.bound_cofinite_images
    obtain ⟨i,large⟩ := unb g
    have cofin : ((range (q ∘ x i))ᶜ).Finite := by
      change (finiteSet ℕ).Small (· ∈ (range (q ∘ x i))ᶜ)
      rw [← test i]
      change ((q ⁻¹' (range (q ∘ x i))ᶜ ∩ Z) ∩ range (x i)).Finite
      apply (finite_empty : (∅ : Set ℕ).Finite).subset
      rintro _ ⟨⟨out,_⟩,n,rfl⟩
      exact (out ⟨n,rfl⟩).elim
    obtain ⟨N,tail⟩ := bound _ (strict i) cofin
    obtain ⟨n,lt,late⟩ := large.exists_gt N
    exact (show g n < f i n from lt).not_ge
      (((Nat.le_add_right _ _).trans (inc.id_le _)).trans (tail n late.le))
  rintro κ ⟨I,K,rfl,ok,bad⟩
  exact le_of_not_gt fun lt => bad (common_projection_along dec lt
    (fun i => (ok i).1) (fun i =>
      (ok i).2.1.diagonal_packets (ok i).1 dec (ok i).2.2.2))

end InfinitaryCombinatorics.SetIdeal
