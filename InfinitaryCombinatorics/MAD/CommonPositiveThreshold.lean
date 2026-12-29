import InfinitaryCombinatorics.MAD.BranchPackets

/-!
# Sharp failure of two simultaneous diagonals

The losses of a fixed chain witness the dominating obstruction.
An unreaped family transferred to one infinite diagonal witnesses
the splitting obstruction. Thus two almost disjoint answers already
have the same universal threshold as a Cantor family.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set Cardinal Invariants MADTheory
open PcfProject.Ideal (finiteSet)

variable {D : ℕ → Set ℕ}

/-- Even if every level has to be positive, the reaping obstruction
can be arranged along any prescribed decreasing chain of infinite sets. -/
theorem no_common_split_along_chain (dec : Antitone D) (inf : ∀ n, (D n).Infinite) :
    ∃ (I : Type) (J : I → SetIdeal ℕ), #I = reapingNumber ∧
      (∀ i, Admissible (J i) ∧ FSigma (J i) ∧ ¬ Tall (J i) ∧
        ∀ n, Positive (J i) (D n)) ∧
      ¬ ∃ S, ∀ i, Positive (J i) S ∧ Positive (J i) Sᶜ := by
  obtain ⟨A,bad,card⟩ := exists_minimum_unreaped
  choose x mem high using fun n => (inf n).exists_gt n
  let J (a : A) := (finiteSet ℕ).localize (· ∈ x '' a.val)
  have many (a : A) (n : ℕ) : (D n ∩ x '' a.val).Infinite := by
    intro fin
    obtain ⟨m,u⟩ := fin.bddAbove
    obtain ⟨k,mk,late⟩ := (bad.1 _ a.property).exists_gt (max n m)
    have lo := (le_max_left _ _).trans late.le
    have hi := (le_max_right _ _).trans_lt late
    exact (hi.trans (high k)).not_ge (u ⟨dec lo (mem k),mem_image_of_mem x mk⟩)
  refine ⟨A,J,card,fun i => ?_,?_⟩
  · exact finite_trace_along (many i)
  rintro ⟨S,both⟩
  obtain ⟨a,ha,miss⟩ := bad.2 (x ⁻¹' S)
  obtain ⟨left,right⟩ := both ⟨a,ha⟩
  apply miss
  constructor
  · intro fin
    apply left
    change (S ∩ x '' a).Finite
    apply (fin.image x).subset
    rintro _ ⟨m,k,hk,rfl⟩
    exact ⟨k,⟨hk,m⟩,rfl⟩
  intro fin
  apply right
  change (Sᶜ ∩ x '' a).Finite
  apply (fin.image x).subset
  rintro _ ⟨m,k,hk,rfl⟩
  exact ⟨k,⟨hk,m⟩,rfl⟩

def TwoDiagonals {I : Type} (K : I → SetIdeal ℕ) (D : ℕ → Set ℕ) : Prop :=
  ∃ X Y : Set ℕ, (X ∩ Y).Finite ∧ (∀ n, AlmostSubset X (D n)) ∧
    (∀ n, AlmostSubset Y (D n)) ∧ ∀ i, Positive (K i) X ∧ Positive (K i) Y

theorem two_diagonals {I : Type} {K : I → SetIdeal ℕ}
    (dec : Antitone D) (size : #I < min dominatingNumber reapingNumber)
    (packs : ∀ i, DiagonalPackets (K i) D) : TwoDiagonals K D := by
  obtain ⟨W,h⟩ := simultaneous_choices dec size packs (fun _ => Bool)
  refine ⟨_,_,h.finite_inter (fun _ => true) (fun _ => false) (by simp),
    (h.diagonal dec _).2,(h.diagonal dec _).2,fun i => ⟨h.live _ i,h.live _ i⟩⟩

theorem TwoDiagonals.split {I : Type} {K : I → SetIdeal ℕ}
    (both : TwoDiagonals K D) (ad : ∀ i, Admissible (K i)) :
    ∃ S, ∀ i, Positive (K i) S ∧ Positive (K i) Sᶜ := by
  obtain ⟨X,Y,fin,_,_,p⟩ := both
  refine ⟨X,fun i => ⟨(p i).1,fun h => (p i).2 ?_⟩⟩
  apply (K i).subset_small ((K i).union_small h ((ad i).finite_small fin))
  intro x m
  by_cases a : x ∈ X
  · exact Or.inr ⟨a,m⟩
  exact Or.inl a

theorem two_diagonal_threshold (dec : Antitone D)
    (gap : ∀ n, ∃ m > n, (D n \ D m).Infinite) :
    IsLeast {κ : Cardinal.{0} | ∃ (I : Type) (K : I → SetIdeal ℕ), #I = κ ∧
      (∀ i, Admissible (K i) ∧ FSigma (K i) ∧ ¬ Tall (K i) ∧
        ∀ n, Positive (K i) (D n)) ∧ ¬ TwoDiagonals K D}
      (min dominatingNumber reapingNumber) := by
  constructor
  · rcases le_total dominatingNumber reapingNumber with le|le
    · obtain ⟨I,K,card,good,bad⟩ := no_common_diagonal_at_d dec gap
      refine ⟨I,K,card.trans (min_eq_left le).symm,good,?_⟩
      rintro ⟨X,_,_,sub,_,p⟩
      exact bad ⟨X,sub,fun i => (p i).1⟩
    have inf (n) : (D n).Infinite := by
      obtain ⟨_,_,many⟩ := gap n
      exact many.mono sdiff_subset
    obtain ⟨I,K,card,good,bad⟩ := no_common_split_along_chain dec inf
    exact ⟨I,K,card.trans (min_eq_right le).symm,good,fun h =>
      bad (h.split fun i => (good i).1)⟩
  rintro κ ⟨I,K,rfl,good,bad⟩
  exact le_of_not_gt fun lt => bad (two_diagonals dec lt fun i =>
    (good i).2.1.diagonal_packets (good i).1 dec (good i).2.2.2)

end InfinitaryCombinatorics.SetIdeal
