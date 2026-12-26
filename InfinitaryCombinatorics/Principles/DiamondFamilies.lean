import InfinitaryCombinatorics.Principles.Guessing

/-! # Guessing by a sequence of small families

A family is indexed by a point i, and each of its members is a
subset of the strict initial segment. The model determines the legal
targets and clubs, the size comparison, and the available graphs.
The flag `both` requires the section of the club as a second guess.
For the full collections these predicates agree with the library's
list formulations, even at points with empty initial segment.
-/

namespace InfinitaryCombinatorics
open Set Cardinal
universe u
variable {X : Type u} [LinearOrder X]

def GuessesFamilies (both : Prop) (sets : Set X → Prop)
    (small : X → Set (Set X) → Prop) (D : X → Set (Set X)) : Prop :=
  (∀ i, small i (D i) ∧ ∀ y ∈ D i, y ⊆ Iio i) ∧
    ∀ A, sets A → ∃ C, sets C ∧ IsClub C ∧
      ∀ i ∈ C, A ∩ Iio i ∈ D i ∧ (both → C ∩ Iio i ∈ D i)

def FamilyDiamondRelative (both : Prop) (sets : Set X → Prop)
    (graphs : (X → Set (Set X)) → Prop) (small : X → Set (Set X) → Prop) : Prop :=
  ∃ D, graphs D ∧ GuessesFamilies both sets small D

namespace FamilyDiamondRelative
variable {both : Prop} {sets : Set X → Prop} {graphs : (X → Set (Set X)) → Prop}
    {small : X → Set (Set X) → Prop}

theorem lists (h : FamilyDiamondRelative both sets graphs small)
    (all : ∀ A, sets A) (width : ∀ i F, small i F → #F ≤ #(Iio i)) :
    ∃ d : X → X → Set X, (∀ i j, d i j ⊆ Iio i) ∧
      ∀ A : Set X, ∃ C, IsClub C ∧ ∀ i ∈ C,
        (∃ j < i, d i j = A ∩ Iio i) ∧ (both → ∃ j < i, d i j = C ∩ Iio i) := by
  obtain ⟨D,_,w,t⟩ := h
  let e (i : X) := Classical.choice (show Nonempty (D i ↪ Iio i) from width _ _ (w i).1)
  let d (i j : X) := {x | ∃ y : D i, (e i y).val = j ∧ x ∈ y.val}
  have get {i : X} {Y : Set X} (m : Y ∈ D i) : ∃ j < i, d i j = Y := by
    refine ⟨_,(e i ⟨Y,m⟩).property,?_⟩
    ext x
    constructor
    · rintro ⟨y,u,a⟩
      have eq : y = ⟨Y,m⟩ := (e i).injective (Subtype.ext u)
      subst y
      exact a
    exact fun a => ⟨⟨Y,m⟩,rfl,a⟩
  refine ⟨d,?_,?_⟩
  · rintro i j x ⟨y,_,a⟩
    exact (w i).2 y.val y.property a
  intro A
  obtain ⟨C,_,c,g⟩ := t _ (all A)
  exact ⟨C,c,fun i m => ⟨get (g i m).1,fun b => get ((g i m).2 b)⟩⟩

theorem of_lists (all : ∀ A, sets A) (gs : ∀ d, graphs d)
    (width : ∀ i (F : Set (Set X)), #F ≤ #(Iio i) → small i F)
    (d : X → X → Set X) (sub : ∀ i j, d i j ⊆ Iio i)
    (test : ∀ A : Set X, ∃ C, IsClub C ∧ ∀ i ∈ C,
      (∃ j < i, d i j = A ∩ Iio i) ∧ (both → ∃ j < i, d i j = C ∩ Iio i)) :
    FamilyDiamondRelative both sets graphs small := by
  let D (i : X) := range (fun j : Iio i => d i j.val)
  have put {i : X} {Y : Set X} (h : ∃ j < i, d i j = Y) : Y ∈ D i := by
    obtain ⟨j,m,rfl⟩ := h
    exact ⟨⟨j,m⟩,rfl⟩
  refine ⟨D,gs D,fun i => ⟨width _ _ mk_range_le,?_⟩,?_⟩
  · rintro _ ⟨j,rfl⟩
    exact sub _ _
  intro A _
  obtain ⟨C,c,g⟩ := test A
  exact ⟨C,all C,c,fun i m => ⟨put (g i m).1,fun b => put ((g i m).2 b)⟩⟩

variable [Nonempty X]

private theorem whole : Stationary (univ : Set X) := by
  intro C c
  obtain ⟨i,m,_⟩ := c.isCofinal (Classical.choice ‹Nonempty X›)
  exact ⟨i,mem_univ _,m⟩

theorem plus (h : FamilyDiamondRelative True sets graphs small)
    (all : ∀ A, sets A) (width : ∀ i F, small i F → #F ≤ #(Iio i)) :
    DiamondPlusOn (univ : Set X) := by
  obtain ⟨d,sd,test⟩ := h.lists all width
  refine ⟨whole,d,sd,fun A => ?_⟩
  obtain ⟨C,c,g⟩ := test A
  exact ⟨C,c,fun i m => ⟨(g _ m.2).1,(g _ m.2).2 trivial⟩⟩

theorem star (h : FamilyDiamondRelative False sets graphs small)
    (all : ∀ A, sets A) (width : ∀ i F, small i F → #F ≤ #(Iio i)) :
    DiamondStarOn (univ : Set X) := by
  obtain ⟨d,sd,test⟩ := h.lists all width
  refine ⟨whole,d,sd,fun A => ?_⟩
  obtain ⟨C,c,g⟩ := test A
  exact ⟨C,c,fun _ m => (g _ m.2).1⟩

theorem plus_iff (all : ∀ A, sets A) (gs : ∀ d, graphs d)
    (width : ∀ i F, small i F ↔ #F ≤ #(Iio i)) :
    FamilyDiamondRelative True sets graphs small ↔ DiamondPlusOn (univ : Set X) := by
  refine ⟨fun h => h.plus all (fun i F => (width i F).mp),?_⟩
  rintro ⟨_,d,s,t⟩
  apply of_lists all gs (fun i F => (width i F).mpr) d s
  intro A
  obtain ⟨C,c,g⟩ := t A
  exact ⟨C,c,fun i m => ⟨(g _ ⟨mem_univ _,m⟩).1,fun _ => (g _ ⟨mem_univ _,m⟩).2⟩⟩

theorem star_iff (all : ∀ A, sets A) (gs : ∀ d, graphs d)
    (width : ∀ i F, small i F ↔ #F ≤ #(Iio i)) :
    FamilyDiamondRelative False sets graphs small ↔ DiamondStarOn (univ : Set X) := by
  refine ⟨fun h => h.star all (fun i F => (width i F).mp),?_⟩
  rintro ⟨_,d,s,t⟩
  apply of_lists all gs (fun i F => (width i F).mpr) d s
  intro A
  obtain ⟨C,c,g⟩ := t A
  exact ⟨C,c,fun _ m => ⟨g _ ⟨mem_univ _,m⟩,False.elim⟩⟩

end FamilyDiamondRelative
end InfinitaryCombinatorics
