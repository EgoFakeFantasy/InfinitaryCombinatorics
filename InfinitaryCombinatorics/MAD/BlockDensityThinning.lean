import InfinitaryCombinatorics.MAD.BlockDensity
import InfinitaryCombinatorics.MAD.PositiveDiagonal

/-!
# Almost all old members are thin on a common subsequence

Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936, Proposition 69.
We use a maximal finite tuple of simultaneously heavy members at each
reciprocal cutoff instead of a recursion of length ω₁. This part of
the argument works for an AD family without maximality.
-/

namespace InfinitaryCombinatorics.MADTheory.BlockDensity
open Set

variable {A : Set (Set ℕ)} {b : ℕ → Finset ℕ}

def together (b : ℕ → Finset ℕ) (d : ℕ) (F : Finset A) (I : Set ℕ) :=
  {i ∈ I | ∀ a ∈ F, i ∈ heavy b d a.val}

/-- Common heavy tuples have size at most d, even after restricting
to an arbitrary infinite set of rows. -/
theorem together_bound (ha : ADFamily A) (h : Grid b) {d : ℕ} {F : Finset A} {I : Set ℕ}
    (e : (together b d F I).Infinite) : F.card ≤ d := by
  classical
  let bad (a c : A) := {i | a ≠ c ∧ ∃ x ∈ b i, x ∈ a.val ∩ c.val}
  have fin (a c : A) : (bad a c).Finite := by
    by_cases z : a = c
    · simp [bad,z]
    exact (BlockSeq.touch h (ha.2 a a.property c c.property (mt Subtype.ext z))).subset
      (fun _ m => m.2)
  have small := F.finite_toSet.biUnion (fun a _ =>
    F.finite_toSet.biUnion (fun c _ => fin a c))
  obtain ⟨i,m,n⟩ := not_subset.mp (fun l => e (small.subset l))
  let f (a : A) := keep (b i) a.val
  have dis : (F : Set A).PairwiseDisjoint f := by
    intro a u c v z
    apply Finset.disjoint_left.mpr
    intro x p q
    exact n (mem_iUnion₂.mpr ⟨a,u,mem_iUnion₂.mpr ⟨c,v,z,x,
      (mem_keep.mp p).1,(mem_keep.mp p).2,(mem_keep.mp q).2⟩⟩)
  have cov : F.biUnion f ⊆ b i := by
    intro x p
    obtain ⟨_,_,t⟩ := Finset.mem_biUnion.mp p
    exact (mem_keep.mp t).1
  have bound : F.card * (b i).card ≤ d * (b i).card := by
    calc
      _ = ∑ _a ∈ F, (b i).card := by simp
      _ ≤ ∑ a ∈ F, d * (f a).card := Finset.sum_le_sum m.2
      _ = d * (F.biUnion f).card := by rw [Finset.card_biUnion dis,Finset.mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card cov)
  exact le_of_not_gt fun l => bound.not_gt (Nat.mul_lt_mul_of_pos_right l (h.pos i))

theorem thin_one (ha : ADFamily A) (h : Grid b) (d : ℕ)
    (I : Set ℕ) (hi : I.Infinite) :
    ∃ J ⊆ I, J.Infinite ∧ ∃ E ⊆ A, E.Finite ∧
      ∀ a ∈ A \ E, (J ∩ heavy b d a).Finite := by
  classical
  let K : Set ℕ := {n | ∃ F : Finset A, F.card = n ∧ (together b d F I).Infinite}
  have ne : K.Nonempty := ⟨0,∅,rfl,by simpa [together] using hi⟩
  have fin : K.Finite := by
    apply (finite_le_nat d).subset
    rintro _ ⟨F,rfl,e⟩
    exact together_bound ha h e
  obtain ⟨_,⟨F,rfl,u⟩,maximal⟩ := Set.exists_max_image K id fin ne
  refine ⟨together b d F I,fun _ m => m.1,u,Subtype.val '' (F : Set A),
    image_subset_iff.mpr (fun a _ => a.property),F.finite_toSet.image _,?_⟩
  rintro a ⟨ma,no⟩
  let y : A := ⟨a,ma⟩
  have m : y ∉ F := fun l => no ⟨y,l,rfl⟩
  by_contra bad
  have e : (together b d (insert y F) I).Infinite := by
    refine (show (together b d F I ∩ heavy b d a).Infinite from bad).mono ?_
    rintro i ⟨⟨p,q⟩,r⟩
    refine ⟨p,?_⟩
    intro z mz
    rcases Finset.mem_insert.mp mz with rfl | s
    · exact r
    exact q z s
  have l : (insert y F).card ≤ F.card := maximal _ ⟨_,rfl,e⟩
  rw [Finset.card_insert_of_notMem m] at l
  exact (Nat.not_succ_le_self _) l

theorem thin_all (ha : ADFamily A) (h : Grid b) :
    ∃ J : Set ℕ, J.Infinite ∧ ∃ E ⊆ A, E.Countable ∧
      ∀ a ∈ A \ E, ∀ d, (J ∩ heavy b d a).Finite := by
  let S := {I : Set ℕ // I.Infinite}
  have ex (d : ℕ) (I : S) : ∃ K : S, K.val ⊆ I.val ∧ ∃ E ⊆ A, E.Finite ∧
      ∀ a ∈ A \ E, (K.val ∩ heavy b d a).Finite := by
    obtain ⟨K,s,m,t⟩ := thin_one ha h d _ I.property
    exact ⟨⟨K,m⟩,s,t⟩
  choose f sub E sa fin good using ex
  let g (n : ℕ) : S := Nat.rec (⟨univ,infinite_univ⟩ : S) f n
  let Q (n) := (g n).val
  have dec : Antitone Q := antitone_nat_of_succ_le fun i => sub i (g i)
  obtain ⟨J,m,l⟩ := diagonal_infinite dec (fun i => (g i).property)
  refine ⟨J,m,⋃ i, E i (g i),iUnion_subset (fun i => sa i _),
    countable_iUnion (fun i => (fin i _).countable),?_⟩
  rintro a ⟨u,v⟩ d
  have s := good d (g d) a ⟨u,fun k => v (mem_iUnion.mpr ⟨d,k⟩)⟩
  apply ((show (J \ Q (d+1)).Finite from l (d+1)).union s).subset
  rintro i ⟨p,q⟩
  by_cases e : i ∈ Q (d+1)
  · exact Or.inr ⟨e,q⟩
  exact Or.inl ⟨p,e⟩

theorem Grid.comp (h : Grid b) {f : ℕ → ℕ} (m : StrictMono f) : Grid (b ∘ f) :=
  ⟨fun _ => Finset.finite_toSet _,fun i => BlockSeq.live h (f i),
    fun _ _ l => BlockSeq.sep h (m l)⟩

/-- Proposition 69 in subsequence form. -/
theorem common_sparse_subsequence (ha : ADFamily A) (h : Grid b) :
    ∃ f : ℕ → ℕ, ∃ m : StrictMono f, ∃ E ⊆ A, E.Countable ∧
      ∀ a ∈ A \ E, (ideal (b ∘ f) (h.comp m)).Small (· ∈ a) := by
  obtain ⟨J,m,E,s,c,hE⟩ := thin_all ha h
  let f := Nat.nth J.Mem
  have u : StrictMono f := Nat.nth_strictMono (p := (· ∈ J)) m
  refine ⟨f,u,E,s,c,fun a ma d => ?_⟩
  exact ((hE a ma d).preimage u.injective.injOn).subset fun i p =>
    ⟨Nat.nth_mem_of_infinite (p := (· ∈ J)) m i,p⟩

end InfinitaryCombinatorics.MADTheory.BlockDensity
