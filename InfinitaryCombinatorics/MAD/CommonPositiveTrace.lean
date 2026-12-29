import InfinitaryCombinatorics.MAD.CommonPositiveThreshold

/-!
# Common index sets for different positive domains

The domains, ideals, old families and finite-to-one maps may all vary.
Test positivity on a common decreasing sequence of index sets. Each
answer is one pseudointersection of the indices whose inverse image
is positive in every original domain at once.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Invariants Cardinal

variable {J : SetIdeal ℕ} {A : Set (Set ℕ)} {Y : Set ℕ} {D : ℕ → Set ℕ} {p : ℕ → ℕ}

/-- Positive index sets are tested by pullback inside Y. -/
def indexIdeal (K : SetIdeal ℕ) (p : ℕ → ℕ) (Y : Set ℕ) : SetIdeal ℕ :=
  (K.localize (· ∈ Y)).pushforward p

theorem indexIdeal_positive (K : SetIdeal ℕ) (p : ℕ → ℕ) (Y Z : Set ℕ) :
    Positive (indexIdeal K p Y) Z ↔ Positive K (Y ∩ p ⁻¹' Z) := by
  rw [inter_comm]
  exact Iff.rfl

theorem indexIdeal_admissible {K : SetIdeal ℕ} (ad : Admissible K)
    (hy : Positive K Y) (fin : FiniteToOne p) : Admissible (indexIdeal K p Y) := by
  refine ⟨fun h => hy (K.subset_small h fun _ m => ⟨trivial,m⟩),fun n => ?_⟩
  exact K.subset_small (ad.finite_small (fin _ (finite_singleton n))) fun _ m => m.1

/-- The fibres need only be small for the generated ideal. -/
theorem ADMod.index_packets (ha : ADMod J A) (hj : Admissible J) (fs : FSigma J)
    (fib : ∀ n, (generatedMod J A).Small (· ∈ p ⁻¹' Iio n))
    (dec : Antitone D) (pos : ∀ n, Positive (generatedMod J A) (Y ∩ p ⁻¹' D n)) :
    DiagonalPackets (indexIdeal (generatedMod J A) p Y) D := by
  let T (n) := (Y ∩ p ⁻¹' D n) \ p ⁻¹' Iio n
  have decr : Antitone T := by
    intro i j le x m
    exact ⟨⟨m.1.1,dec le m.1.2⟩,fun h => m.2 ((show p x < i from h).trans_le le)⟩
  have good (n) : Positive (generatedMod J A) (T n) := by
    intro h
    apply pos n
    apply (generatedMod J A).subset_small ((generatedMod J A).union_small (fib n) h)
    exact fun x m => (em (p x ∈ Iio n)).imp_right fun out => ⟨m,out⟩
  obtain ⟨P,inside,hit⟩ := ha.diagonal_packets hj fs decr good
  refine ⟨fun n => p '' P n,fun n => ⟨(inside n).1.image p,?_⟩,?_⟩
  · rintro _ ⟨x,m,rfl⟩
    have t := ((inside n).2 m).1
    exact ⟨t.1.2,mem_Ici.mpr (le_of_not_gt t.2)⟩
  intro S inf
  apply (indexIdeal_positive _ _ _ _).mpr
  intro small
  apply hit S inf
  apply (generatedMod J A).subset_small small
  intro x m
  obtain ⟨n,hn,t⟩ := mem_iUnion₂.mp m
  exact ⟨((inside n).2 t).1.1.1,mem_iUnion₂.mpr ⟨n,hn,mem_image_of_mem p t⟩⟩

variable {I : Type} (J : I → SetIdeal ℕ) (A : I → Set (Set ℕ))
    (Y : I → Set ℕ) (p : I → ℕ → ℕ)

/-- No upper bound on the sizes of the individual almost disjoint families. -/
theorem common_positive_trace (size : #I < dominatingNumber)
    (ad : ∀ i, Admissible (J i)) (fs : ∀ i, FSigma (J i)) (ha : ∀ i, ADMod (J i) (A i))
    (fib : ∀ i n, (generatedMod (J i) (A i)).Small (· ∈ p i ⁻¹' Iio n))
    (dec : Antitone D) (pos : ∀ i n, Positive (generatedMod (J i) (A i)) (Y i ∩ p i ⁻¹' D n)) :
    ∃ Z ⊆ D 0, (∀ n, AlmostSubset Z (D n)) ∧
      ∀ i, Positive (generatedMod (J i) (A i)) (Y i ∩ p i ⁻¹' Z) := by
  obtain ⟨Z,sub,almost,live⟩ := common_diagonal dec size
    (fun i => (ha i).index_packets (ad i) (fs i) (fib i) dec (pos i))
  exact ⟨Z,sub,almost,fun i => (indexIdeal_positive _ _ _ _).mp (live i)⟩

/-- Pairwise finite intersections hold both on the index space and
after lifting by each of the prescribed finite-to-one maps. -/
theorem continuum_positive_traces [Nonempty I] (size : #I < min dominatingNumber reapingNumber)
    (ad : ∀ i, Admissible (J i)) (fs : ∀ i, FSigma (J i)) (ha : ∀ i, ADMod (J i) (A i))
    (fin : ∀ i, FiniteToOne (p i))
    (dec : Antitone D) (pos : ∀ i n, Positive (generatedMod (J i) (A i)) (Y i ∩ p i ⁻¹' D n)) :
    ∃ B : Set (Set ℕ), #B = 𝔠 ∧ ADFamily B ∧
      (∀ Z ∈ B, Z ⊆ D 0 ∧ ∀ n, AlmostSubset Z (D n)) ∧
      ∀ i, (∀ Z ∈ B, Positive (generatedMod (J i) (A i)) (Y i ∩ p i ⁻¹' Z)) ∧
        ADFamily ((fun Z => Y i ∩ p i ⁻¹' Z) '' B) ∧
        #((fun Z => Y i ∩ p i ⁻¹' Z) '' B) = 𝔠 := by
  let K (i : I) := generatedMod (J i) (A i)
  have hy (i) : Positive (K i) (Y i) := fun h => pos i 0 ((K i).subset_small h fun _ m => m.1)
  have ok (i) : Admissible (K i) := generatedMod_admissible (ad i)
    (fun sm => hy i ((K i).subset_small sm fun _ _ => trivial))
  have fib (i n) : (K i).Small (· ∈ p i ⁻¹' Iio n) :=
    (ok i).finite_small (fin i _ (finite_Iio n))
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨B,card,ab,live⟩ := continuum_diagonals dec size
    (fun j => (ha j).index_packets (ad j) (fs j) (fib j) dec (pos j))
    ⟨i,indexIdeal_admissible (ok i) (hy i) (fin i)⟩
  refine ⟨B,card,ab,fun Z m => ⟨(live Z m).1,(live Z m).2.1⟩,fun j => ?_⟩
  let F (Z : Set ℕ) := Y j ∩ p j ⁻¹' Z
  have positive (Z) (m : Z ∈ B) : Positive (K j) (F Z) :=
    (indexIdeal_positive _ _ _ _).mp ((live Z m).2.2 j)
  have inf (Z) (m : Z ∈ B) : (F Z).Infinite := fun h => positive Z m ((ok j).finite_small h)
  have orth (Z) (m : Z ∈ B) (W) (n : W ∈ B) (ne : Z ≠ W) : (F Z ∩ F W).Finite :=
    (fin j _ (ab.2 Z m W n ne)).subset fun _ h => ⟨h.1.2,h.2.2⟩
  have inj : InjOn F B := by
    intro Z m W n eq
    by_contra ne
    exact inf W n (by simpa only [eq,inter_self] using orth Z m W n ne)
  refine ⟨positive,⟨?_,?_⟩,(mk_image_eq_of_injOn F B inj).trans card⟩
  · rintro _ ⟨Z,m,rfl⟩
    exact inf Z m
  rintro _ ⟨Z,m,rfl⟩ _ ⟨W,n,rfl⟩ ne
  exact orth Z m W n (fun e => ne (congrArg F e))

end InfinitaryCombinatorics.MADTheory
