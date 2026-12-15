import InfinitaryCombinatorics.MAD.Extension

/-!
# Finite groupings of a MAD family

Each new row is the union of a nonempty finite block of old rows.
The blocks need not have the same cardinality. No choice of
representatives inside the old rows is required.
-/
namespace InfinitaryCombinatorics.MADTheory.Grouping
open Set

variable {A : Set (Set ℕ)} {Y : Type} (q : A → Y)

/-- Old rows with the same label form one block. -/
def block (y : Y) : Set ℕ := ⋃ a ∈ {a | q a = y}, a.val

def family := block q '' range q

theorem row_subset (a : A) : a.val ⊆ block q (q a) :=
  fun _ h => mem_iUnion₂.mpr ⟨a,rfl,h⟩

theorem block_infinite (ha : ADFamily A) {y} (hy : y ∈ range q) :
    (block q y).Infinite := by
  obtain ⟨a,rfl⟩ := hy
  exact (ha.1 _ a.property).mono (row_subset q a)

variable (fin : ∀ y, {a | q a = y}.Finite)
include fin

theorem separated (ha : ADFamily A) {y z} (h : y ≠ z) :
    (block q y ∩ block q z).Finite := by
  have one (a : A) (e : q a = y) : (a.val ∩ block q z).Finite := by
    refine ((fin z).biUnion (t := fun b : A => a.val ∩ b.val) ?_).subset ?_
    · intro b eb
      exact ha.2 _ a.property _ b.property fun w => h (e.symm.trans
        ((congrArg q (Subtype.ext w)).trans eb))
    rintro n ⟨m,u⟩
    obtain ⟨b,t,v⟩ := mem_iUnion₂.mp u
    exact mem_iUnion₂.mpr ⟨b,t,m,v⟩
  refine ((fin y).biUnion (t := fun a : A => a.val ∩ block q z) one).subset ?_
  rintro n ⟨u,m⟩
  obtain ⟨a,t,v⟩ := mem_iUnion₂.mp u
  exact mem_iUnion₂.mpr ⟨a,t,v,m⟩

theorem injOn (ha : ADFamily A) : InjOn (block q) (range q) := by
  intro y hy z _ e
  by_contra h
  exact block_infinite q ha hy (by simpa only [← e,inter_self] using separated q fin ha h)

/-- Each original row is included in a row of the new family. -/
theorem mad (ha : MAD A) : MAD (family q) := by
  have many : (range q).Infinite := by
    intro h
    have t := h.biUnion (t := fun y => {a | q a = y}) (fun y _ => fin y)
    haveI : Infinite A := ha.1.1.to_subtype
    exact infinite_univ (t.subset fun a _ => mem_iUnion₂.mpr ⟨q a,mem_range_self _,rfl⟩)
  refine ⟨⟨many.image (injOn q fin ha.1.2),?_,?_⟩,?_⟩
  · rintro _ ⟨y,m,rfl⟩
    exact block_infinite q ha.1.2 m
  · rintro _ ⟨y,_,rfl⟩ _ ⟨z,_,rfl⟩ h
    exact separated q fin ha.1.2 fun e => h (congrArg (block q) e)
  intro s hs
  obtain ⟨a,h,i⟩ := ha.2 _ hs
  exact ⟨_,mem_image_of_mem _ (mem_range_self (f := q) ⟨a,h⟩),
    by apply i.mono; exact fun _ u => ⟨u.1,row_subset q ⟨a,h⟩ u.2⟩⟩

end InfinitaryCombinatorics.MADTheory.Grouping
