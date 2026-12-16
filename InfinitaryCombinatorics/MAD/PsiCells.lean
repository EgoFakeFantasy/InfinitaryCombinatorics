import InfinitaryCombinatorics.MAD.PsiNormal
import InfinitaryCombinatorics.MAD.PositiveDiagonal
import InfinitaryCombinatorics.MAD.Bookkeeping

/-!
# Cells of a countable system of partitioners

Corral Rojas–Rodrigues–Ronchim, arXiv:2611.11025, §7. Cells
are finite intersections of signed sides. Repetitions are harmless;
an inconsistent list cuts out the empty cell. We use the one-sided
ideal formulation of goodness. This is equivalent to Definition 7.2
when all members are decided.
-/

namespace InfinitaryCombinatorics.MADTheory.PsiRepair

open Set

abbrev Pair := Set ℕ × Set ℕ

variable {P Q : Set Pair} {A B : Set (Set ℕ)} {a s t C D : Set ℕ}

/-- Keep the literal inclusion of a test in its chosen separator. -/
def Tracks (a : Set ℕ) (p : Pair) : Prop :=
  ((p.1 ∩ a).Infinite → AlmostSubset a p.2) ∧ ((p.1 ∩ a).Finite → (p.2 ∩ a).Finite)

def Compatible (A : Set (Set ℕ)) (P : Set Pair) : Prop :=
  (∀ p ∈ P, p.1 ⊆ p.2) ∧ ∀ a ∈ A, ∀ p ∈ P, Tracks a p

inductive Cell (P : Set Pair) : Set ℕ → Prop
  | all : Cell P univ
  | yes {s : Set ℕ} (hs : Cell P s) {p : Pair} (hp : p ∈ P) : Cell P (s ∩ p.2)
  | no {s : Set ℕ} (hs : Cell P s) {p : Pair} (hp : p ∈ P) : Cell P (s ∩ p.2ᶜ)

def Good (A : Set (Set ℕ)) (P : Set Pair) :=
  ∀ s, Cell P s → (traces A s).Finite → InIdeal A s

structure System (A : Set (Set ℕ)) (P : Set Pair) : Prop where
  ad : R0.AlmostDisjoint A
  ca : A.Countable
  cp : P.Countable
  tracks : Compatible A P
  good : Good A P

theorem Cell.mono (hs : Cell P s) (sub : P ⊆ Q) : Cell Q s := by
  induction hs with
  | all => exact .all
  | yes _ h ih => exact ih.yes (sub h)
  | no _ h ih => exact ih.no (sub h)

theorem Cell.inter (hs : Cell P s) (ht : Cell P t) : Cell P (s ∩ t) := by
  induction ht with
  | all => simpa using hs
  | yes _ h ih => rw [← inter_assoc]; exact ih.yes h
  | no _ h ih => rw [← inter_assoc]; exact ih.no h

def evalCell (P : Set Pair) : List (P × Bool) → Set ℕ
  | [] => univ
  | (p,true) :: l => evalCell P l ∩ p.val.2
  | (p,false) :: l => evalCell P l ∩ p.val.2ᶜ

theorem cells_countable (cp : P.Countable) : {s | Cell P s}.Countable := by
  letI : Countable P := cp.to_subtype
  apply (countable_range (evalCell P)).mono
  intro s hs
  change Cell P s at hs
  induction hs with
  | all => exact ⟨[],rfl⟩
  | @yes s _ p h ih =>
    obtain ⟨l,rfl⟩ := ih
    exact ⟨(⟨p,h⟩,true)::l,rfl⟩
  | @no s _ p h ih =>
    obtain ⟨l,rfl⟩ := ih
    exact ⟨(⟨p,h⟩,false)::l,rfl⟩

theorem decided (h : Compatible A P) (ha : a ∈ A) (hs : Cell P s)
    (hi : (s ∩ a).Infinite) : AlmostSubset a s := by
  induction hs with
  | all => exact almostSubset_of_subset (subset_univ _)
  | @yes s _ p m ih =>
    refine (ih (by apply hi.mono; exact fun _ hx => ⟨hx.1.1,hx.2⟩)).inter ?_
    apply (h.2 a ha p m).1
    intro f
    exact hi ((h.2 a ha p m).2 f |>.subset fun _ hx => ⟨hx.1.2,hx.2⟩)
  | @no s _ p m ih =>
    refine (ih (by apply hi.mono; exact fun _ hx => ⟨hx.1.1,hx.2⟩)).inter ?_
    have small : (p.1 ∩ a).Finite := by
      by_contra bad
      exact hi (((h.2 a ha p m).1 bad).subset fun _ hx => ⟨hx.2,hx.1.2⟩)
    exact ((h.2 a ha p m).2 small).subset fun _ hx => ⟨of_not_not hx.2,hx.1⟩

theorem Good.grow (g : Good A P) (sub : A ⊆ B) : Good B P := by
  intro s hs fin
  exact ideal_grow sub (g _ hs (fin.subset fun _ h => ⟨sub h.1,h.2⟩))

theorem residual_orthogonal (A : Set (Set ℕ)) (s : Set ℕ) :
    s \ ⋃₀ traces A s ∈ Orthogonal A := by
  intro a ha
  by_cases hi : (s ∩ a).Infinite
  · apply finite_empty.subset
    exact fun _ hx => (hx.1.2 (subset_sUnion_of_mem
      (show a ∈ traces A s from ⟨ha,hi⟩) hx.2)).elim
  exact (not_infinite.mp hi).subset fun _ hx => ⟨hx.1.1,hx.2⟩

theorem residual_finite (h : InIdeal A s) : (s \ ⋃₀ traces A s).Finite :=
  not_infinite.mp fun hi => orthogonal_positive hi (residual_orthogonal A s) (h.mono diff_subset)

theorem Good.equivalent (g : Good A P) (h : Compatible A P) (hs : Cell P s)
    (fin : (traces A s).Finite) :
    AlmostSubset s (⋃₀ traces A s) ∧ AlmostSubset (⋃₀ traces A s) s := by
  refine ⟨residual_finite (g s hs fin),?_⟩
  apply (fin.biUnion fun a ha => show (a \ s).Finite from decided h ha.1 hs ha.2).subset
  rintro x ⟨⟨a,m,hx⟩,l⟩
  exact mem_iUnion₂.mpr ⟨_,m,hx,l⟩

end InfinitaryCombinatorics.MADTheory.PsiRepair
