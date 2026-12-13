import InfinitaryCombinatorics.Principles.Stationary

/-! Coherent clubs and binary trees on a fixed well-order. Initial segments are
subsets of the ground order, so passing to a level needs no new ambient type. -/
namespace InfinitaryCombinatorics
open Set Cardinal
universe u
variable {X : Type u} [LinearOrder X]

def ClubBelow (s : Set X) (x : X) : Prop :=
  s ⊆ Iio x ∧ x ∈ PcfProject.StrictLimitPoints s ∧
    ∀ y < x, y ∈ PcfProject.StrictLimitPoints s → y ∈ s

def CoherentClubs (C : X → Set X) : Prop :=
  (∀ x ∈ PcfProject.StrictLimitPoints (univ : Set X), ClubBelow (C x) x) ∧
  ∀ x ∈ PcfProject.StrictLimitPoints (univ : Set X),
    ∀ y < x, y ∈ PcfProject.StrictLimitPoints (C x) → C y = C x ∩ Iio y

def Threads (C : X → Set X) (D : Set X) : Prop :=
  IsClub D ∧ ∀ x ∈ PcfProject.StrictLimitPoints D, C x = D ∩ Iio x

/-- Threadless coherent C-sequence. No extra bound on level order types. -/
def SquareOn (X : Type u) [LinearOrder X] : Prop :=
  ∃ C : X → Set X, CoherentClubs C ∧ ¬ ∃ D, Threads C D

theorem Threads.unique [WellFoundedLT X] [Nonempty X] [NoMaxOrder X]
    (hc : Order.cof X ≠ ℵ₀) {C : X → Set X} {D E : Set X}
    (hd : Threads C D) (he : Threads C E) : D = E := by
  have h := (PcfProject.strictLimitPoints_isClub hc hd.1.isCofinal).inter hc
    (PcfProject.strictLimitPoints_isClub hc he.1.isCofinal)
  ext x
  obtain ⟨y, hy⟩ := exists_gt x
  obtain ⟨z, ⟨hz, hw⟩, hyz⟩ := h.isCofinal y
  have heq := (hd.2 z hz).symm.trans (he.2 z hw)
  simpa only [mem_inter_iff, mem_Iio, hy.trans_le hyz, and_true] using Set.ext_iff.mp heq x

/-- Binary nodes are their supports, with height supplied by the level. -/
def BinaryTree (T : X → Set (Set X)) : Prop :=
  (∀ x, (T x).Nonempty) ∧ (∀ x, ∀ a ∈ T x, a ⊆ Iio x) ∧
  ∀ x y, x ≤ y → ∀ a ∈ T y, a ∩ Iio x ∈ T x

def BranchThrough (T : X → Set (Set X)) (b : Set X) : Prop :=
  ∀ x, b ∩ Iio x ∈ T x

theorem BinaryTree.branch_of_cofinal {T : X → Set (Set X)} (ht : BinaryTree T)
    {b : Set X} (h : IsCofinal {x | b ∩ Iio x ∈ T x}) : BranchThrough T b := by
  intro x
  obtain ⟨y,hy,hxy⟩ := h x
  have he : Iio y ∩ Iio x = Iio x := inter_eq_self_of_subset_right (Iio_subset_Iio hxy)
  simpa only [inter_assoc, he] using ht.2.2 x y hxy _ hy

/-- This property is restricted to binary trees as explicitly encoded above. -/
def BinaryTreeProperty (X : Type u) [LinearOrder X] : Prop :=
  ∀ T : X → Set (Set X), BinaryTree T → (∀ x, #(T x) < #X) → ∃ b, BranchThrough T b

def BinaryAronszajn (T : X → Set (Set X)) : Prop :=
  BinaryTree T ∧ (∀ x, #(T x) < #X) ∧ ¬ ∃ b, BranchThrough T b

theorem not_binaryTreeProperty_iff :
    ¬ BinaryTreeProperty X ↔ ∃ T : X → Set (Set X), BinaryAronszajn T := by
  constructor
  · intro hn
    by_contra he
    apply hn
    intro T ht hw
    exact Classical.byContradiction (fun h => he ⟨T, ht, hw, h⟩)
  · rintro ⟨T, ht, hw, hn⟩ hp
    exact hn (hp T ht hw)

end InfinitaryCombinatorics
