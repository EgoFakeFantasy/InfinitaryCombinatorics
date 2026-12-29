import InfinitaryCombinatorics.MAD.RichIntervals
import InfinitaryCombinatorics.MAD.ModuloConstruction
import InfinitaryCombinatorics.MAD.FrechetFSigma

/-!
# Partitions positive for several ideals

The interval argument supplies a common partition below min(𝔡,𝔯).
When every ideal is non-tall, the reaping bound on its own suffices.
Restrictions of Fin already give obstructions at the reaping number.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set Cardinal Invariants MADTheory
variable {I : Type}

theorem common_partition_of_fsigma (J : I → SetIdeal ℕ)
    (d : #I < dominatingNumber) (r : #I < reapingNumber)
    (ad : ∀ i, Admissible (J i)) (fs : ∀ i, FSigma (J i)) :
    ∃ c : ℕ → ℕ, ∀ i n, Positive (J i) (c ⁻¹' {n}) := by
  choose F test using fun i => (fs i).blockers
  have tail (i : I) (m : ℕ) : Positive (J i) (Ici m) := by
    intro small
    exact (ad i).1 ((J i).subset_small
      ((J i).union_small ((ad i).finite_small (finite_lt_nat m)) small) (fun k _ => lt_or_ge k m))
  choose t mem lo using fun (p : I × ℕ) m => (test p.1 _).mp (tail p.1 m) p.2
  choose g upper using fun p m => (t p m).finite_toSet.bddAbove
  have card {κ : Cardinal.{0}} (size : #I < κ) (inf : ℵ₀ < κ) : #(I × ℕ) < κ := by
    simp only [mk_prod,lift_id,mk_nat]
    exact mul_lt_of_lt inf.le size inf
  obtain ⟨c,rich⟩ := rich_intervals_of_lt g
    (card d (aleph0_lt_boundingNumber.trans_le bounding_le_dominating))
    (card r aleph0_lt_reaping)
  refine ⟨c,fun i n => (test i _).mpr fun k => ?_⟩
  obtain ⟨m,_,hit⟩ := rich (i,k) n 0
  exact ⟨t (i,k) m,mem (i,k) m,fun x hx => hit x (lo (i,k) m hx) (upper (i,k) m hx)⟩

end InfinitaryCombinatorics.SetIdeal

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants SetIdeal
open PcfProject.Ideal (finiteSet)
variable {I : Type} {J : I → SetIdeal ℕ}

theorem common_seed_of_partition (ad : ∀ i, Admissible (J i))
    (part : ∃ c : ℕ → ℕ, ∀ i n, Positive (J i) (c ⁻¹' {n})) :
    ∃ B : Set (Set ℕ), B.Countable ∧ R0.AlmostDisjoint B ∧ ∀ i, ADMod (J i) B := by
  cases isEmpty_or_nonempty I with
  | inl empty =>
    obtain ⟨B,hb,cnt⟩ := countable_seed
    exact ⟨B,cnt,hb,fun i => isEmptyElim i⟩
  | inr ne =>
    obtain ⟨i⟩ := ne
    obtain ⟨c,pos⟩ := part
    let Y (n : ℕ) := c ⁻¹' {n}
    have inf (n) : (Y n).Infinite := (pos i n).infinite (ad i)
    have inj : Function.Injective Y := by
      intro n m eq
      obtain ⟨x,hx⟩ := (inf n).nonempty
      exact (show c x = n from hx).symm.trans (show c x = m from eq.subset hx)
    have ha : ADFamily (range Y) := by
      constructor
      · exact forall_mem_range.mpr inf
      rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩ diff
      apply (finite_empty : (∅ : Set ℕ).Finite).subset
      rintro x ⟨hn,hm⟩
      exact (diff (congrArg Y ((show c x = n from hn).symm.trans hm))).elim
    refine ⟨range Y,countable_range _,⟨infinite_range_of_injective inj,ha⟩,fun j => ?_⟩
    exact ⟨forall_mem_range.mpr (pos j),
      fun _ hm _ hn diff => (ad j).finite_small (ha.2 _ hm _ hn diff)⟩

theorem common_fsigma_seed_of_lt (J : I → SetIdeal ℕ)
    (d : #I < dominatingNumber) (r : #I < reapingNumber)
    (ad : ∀ i, Admissible (J i)) (fs : ∀ i, FSigma (J i)) :
    ∃ B : Set (Set ℕ), B.Countable ∧ R0.AlmostDisjoint B ∧ ∀ i, ADMod (J i) B :=
  common_seed_of_partition ad (common_partition_of_fsigma J d r ad fs)

/-- Two distinct members already suffice for the obstruction. -/
theorem split_of_two_common_members {B : Set (Set ℕ)} (two : B.Nontrivial)
    (live : ∀ i, ADMod (J i) B) :
    ∃ S : Set ℕ, ∀ i, Positive (J i) S ∧ Positive (J i) Sᶜ := by
  obtain ⟨a,ha,b,hb,ne⟩ := two
  refine ⟨a,fun i => ⟨(live i).1 _ ha,fun small => ?_⟩⟩
  apply (live i).1 _ hb
  apply (J i).subset_small ((J i).union_small small ((live i).2 _ ha _ hb ne))
  intro x hx
  by_cases h : x ∈ a
  · exact Or.inr ⟨h,hx⟩
  exact Or.inl h

/-- Localized copies of Fin attain the upper bound even for the
two-color problem, so the bound for non-tall families is exact. -/
theorem no_common_split_at_reaping :
    ∃ (I : Type) (J : I → SetIdeal ℕ), #I = reapingNumber ∧
      (∀ i, Admissible (J i) ∧ FSigma (J i) ∧ ¬ Tall (J i)) ∧
      ¬ ∃ S : Set ℕ, ∀ i, Positive (J i) S ∧ Positive (J i) Sᶜ := by
  obtain ⟨A,bad,card⟩ := exists_minimum_unreaped
  let K (i : A) := (finiteSet ℕ).localize (· ∈ i.val)
  refine ⟨A,K,card,fun i => ⟨⟨?_,?_⟩,finiteSet_localize_fsigma _,?_⟩,?_⟩
  · intro small
    exact bad.1 _ i.property ((show {x : ℕ | True ∧ x ∈ i.val}.Finite from small).subset
      fun _ hx => ⟨trivial,hx⟩)
  · intro n
    exact (finite_singleton n).subset fun _ h => h.1
  · intro tall
    obtain ⟨t,sub,inf,small⟩ := tall _ (bad.1 _ i.property)
    exact inf ((show (t ∩ i.val).Finite from small).subset fun _ hx => ⟨hx,sub hx⟩)
  rintro ⟨S,pos⟩
  obtain ⟨a,ha,miss⟩ := bad.2 S
  obtain ⟨left,right⟩ := pos ⟨a,ha⟩
  apply miss
  exact ⟨fun small => left (small.subset fun _ hx => ⟨hx.2,hx.1⟩),
    fun small => right (small.subset fun _ hx => ⟨hx.2,hx.1⟩)⟩

end InfinitaryCombinatorics.MADTheory
