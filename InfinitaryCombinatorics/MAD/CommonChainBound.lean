import InfinitaryCombinatorics.MAD.DiagonalPackets
import InfinitaryCombinatorics.MAD.CommonProjectionBound

/-!
# Simultaneous positivity along a decreasing chain

The least number of tests that can forbid a common positive
pseudointersection is 𝔡 for every chain with infinitely many points
lost beyond each level. Already restrictions of Fin suffice.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set Cardinal Invariants
open PcfProject.Ideal (finiteSet)
variable {I : Type} {D : ℕ → Set ℕ} {K : I → SetIdeal ℕ}

theorem frequent_bound (g : I → ℕ → ℕ) (size : #I < dominatingNumber) :
    ∃ f : ℕ → ℕ, ∀ i, {n | g i n < f n}.Infinite := by
  obtain ⟨f,bad⟩ := small_not_dominating ((mk_range_le (f := g)).trans_lt size)
  refine ⟨f,fun i fin => bad _ (mem_range_self i) ?_⟩
  obtain ⟨m,cap⟩ := fin.bddAbove
  exact ⟨m+1,fun n le => le_of_not_gt fun h => (Nat.not_succ_le_self m) (le.trans (cap h))⟩

theorem common_chain_cut (size : #I < dominatingNumber)
    (packs : ∀ i, DiagonalPackets (K i) D) :
    ∃ f : ℕ → ℕ, ∀ i, Positive (K i) (chainCut D f) := by
  choose P spec live using packs
  choose g bound using fun i n => (spec i n).1.bddAbove
  obtain ⟨f,hit⟩ := frequent_bound g size
  refine ⟨f,fun i small => live i _ (hit i) ?_⟩
  apply (K i).subset_small small
  intro x hx
  obtain ⟨n,lt,m⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion.mpr ⟨n,((spec i n).2 m).1,(bound i n m).trans_lt lt⟩

theorem common_diagonal (dec : Antitone D) (size : #I < dominatingNumber)
    (packs : ∀ i, DiagonalPackets (K i) D) :
    ∃ Z ⊆ D 0, (∀ n, AlmostSubset Z (D n)) ∧ ∀ i, Positive (K i) Z := by
  obtain ⟨f,pos⟩ := common_chain_cut size packs
  refine ⟨chainCut D f,?_,(chainPIdeal_small D _).mp (chainCut_small dec f),pos⟩
  intro x hx
  obtain ⟨n,m,_⟩ := mem_iUnion.mp hx
  exact dec (Nat.zero_le _) m

theorem finite_trace_along {X : Set ℕ} (inf : ∀ n, (D n ∩ X).Infinite) :
    let J := (finiteSet ℕ).localize (· ∈ X)
    Admissible J ∧ FSigma J ∧ ¬ Tall J ∧ ∀ n, Positive J (D n) := by
  have large : X.Infinite := (inf 0).mono inter_subset_right
  refine ⟨⟨fun h => large ((show {a : ℕ | True ∧ a ∈ X}.Finite from h).subset
    fun _ ha => ⟨trivial,ha⟩),fun a => (finite_singleton a).subset fun _ ha => ha.1⟩,
    finiteSet_localize_fsigma _,?_,inf⟩
  intro tall
  obtain ⟨S,sub,many,sm⟩ := tall _ large
  exact many ((show (S ∩ X).Finite from sm).subset fun _ h => ⟨h,sub h⟩)

/-- Select one point above the indicated bound in every loss.
Every level contains a tail of each range. -/
theorem no_common_diagonal_at_d (dec : Antitone D)
    (gap : ∀ n, ∃ m > n, (D n \ D m).Infinite) :
    ∃ (I : Type) (J : I → SetIdeal ℕ), #I = dominatingNumber ∧
      (∀ i, Admissible (J i) ∧ FSigma (J i) ∧ ¬ Tall (J i) ∧
        ∀ n, Positive (J i) (D n)) ∧
      ¬ ∃ Z, (∀ n, AlmostSubset Z (D n)) ∧ ∀ i, Positive (J i) Z := by
  obtain ⟨F,dom,card⟩ := exists_minimum_dominating
  choose m _ loss using gap
  choose x hit high using fun (i : F) n => (loss n).exists_gt (max n (i.val n))
  let J (i : F) := (finiteSet ℕ).localize (· ∈ range (x i))
  have inf (i : F) (n : ℕ) : (D n ∩ range (x i)).Infinite := by
    intro fin
    obtain ⟨M,u⟩ := fin.bddAbove
    let k := max n M
    exact (high i k).not_ge ((u ⟨dec (le_max_left n M) (hit i k).1,mem_range_self k⟩).trans
      ((le_max_right n M).trans (le_max_left _ _)))
  refine ⟨F,J,card,fun i => ?_,?_⟩
  · exact finite_trace_along (inf i)
  rintro ⟨Z,almost,pos⟩
  choose g cap using fun n => (show (Z \ D (m n)).Finite from almost (m n)).bddAbove
  obtain ⟨f,hf,N,late⟩ := dom g
  let i : F := ⟨f,hf⟩
  apply pos i
  change (Z ∩ range (x i)).Finite
  apply ((finite_Iio N).image (x i)).subset
  rintro _ ⟨z,n,rfl⟩
  refine ⟨n,show n < N from lt_of_not_ge fun ge => (high i n).not_ge ?_,rfl⟩
  exact ((cap n ⟨z,(hit i n).2⟩).trans (late n ge)).trans (le_max_right _ _)

theorem diagonal_threshold (dec : Antitone D)
    (gap : ∀ n, ∃ m > n, (D n \ D m).Infinite) :
    IsLeast {κ : Cardinal.{0} | ∃ (I : Type) (K : I → SetIdeal ℕ), #I = κ ∧
      (∀ i, DiagonalPackets (K i) D) ∧
      ¬ ∃ Z, (∀ n, AlmostSubset Z (D n)) ∧ ∀ i, Positive (K i) Z} dominatingNumber := by
  obtain ⟨I,J,card,ok,fail⟩ := no_common_diagonal_at_d dec gap
  refine ⟨⟨I,J,card,fun i =>
    (ok i).2.1.diagonal_packets (ok i).1 dec (ok i).2.2.2,fail⟩,?_⟩
  rintro κ ⟨I,K,rfl,packs,miss⟩
  apply le_of_not_gt
  intro lt
  obtain ⟨Z,_,sub,live⟩ := common_diagonal dec lt packs
  exact miss ⟨Z,sub,live⟩

end InfinitaryCombinatorics.SetIdeal
