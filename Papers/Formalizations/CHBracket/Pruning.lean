import Formalizations.CHBracket.Address
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Pruning by countable lists at each prefix (Lemma 6.1)

A query has a countable code in addition to its coordinate and the old
prefix. We run the deletions through an ordinal longer than the set of
paths. For a fixed prefix and query the first countable answer bounds
all subsequent countable answers. No descriptive assumption on a cell
or a query is used.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Set Cardinal
noncomputable section

variable {I : Type} [LinearOrder I] {π : ℕ → I}

def stem (π : ℕ → I) (i : I) (y : X) : X :=
  fun m => if π m < i then y m else false

def digit (π : ℕ → I) (i : I) (y : X) : X :=
  fun m => if π m = i then y m else false

theorem stem_eq {i : I} {x y : X} : stem π i x = stem π i y ↔ Before π i x y := by
  constructor
  · intro e m hm
    simpa only [stem,ite_eq_left hm] using congrFun e m
  intro h
  funext m
  by_cases hm : π m < i
  · simp [stem,hm,h m hm]
  simp [stem,hm]

theorem digit_eq {i : I} {x y : X} :
    digit π i x = digit π i y ↔ ∀ m, π m = i → x m = y m := by
  constructor
  · intro e m hm
    simpa only [digit,ite_eq_left hm] using congrFun e m
  intro h
  funext m
  by_cases hm : π m = i
  · simp [digit,hm,h m hm]
  simp [digit,hm]

theorem Fair.avoid (fair : Fair π) (i : I) {A : Set X} (small : A.Countable) :
    ∃ y : X, digit π i y ∉ A := by
  have : Infinite {n // π n = i} := infinite_coe_iff.mpr
    (infinite_of_not_bddAbove (by
      rintro ⟨b,hb⟩
      obtain ⟨n,hn,e⟩ := fair i (b+1)
      exact Nat.not_succ_le_self b (hn.trans (hb (show n ∈ {m | π m = i} from e)))))
  let j := Infinite.natEmbedding {n // π n = i}
  let e : ℕ → ℕ := fun n => (j n).val
  have inj : Function.Injective e := Subtype.val_injective.comp j.injective
  obtain ⟨f,hf⟩ := (small.insert (fun _ => false)).exists_eq_range (insert_nonempty _ _)
  let y : X := fun m => !(f (Function.invFun e m) m)
  refine ⟨y,fun h => ?_⟩
  obtain ⟨n,hn⟩ := hf.subset (mem_insert_of_mem _ h)
  have he : π (e n) = i := (j n).property
  have eq := congrFun hn (e n)
  simp [digit,y,he,Function.leftInverse_invFun inj n] at eq

variable [WellFoundedLT I]

/-- The guesses may depend on the entire earlier sequence of coordinates. -/
theorem Fair.diagonal (fair : Fair π) (bad : I → X → Set X)
    (small : ∀ i t, (bad i t).Countable) :
    ∃ y, ∀ i, digit π i y ∉ bad i (stem π i y) := by
  choose next avoid using fun i t => fair.avoid i (small i t)
  let step (i : I) (f : ∀ j, j < i → X) :=
    next i (fun m => if h : π m < i then f (π m) h m else false)
  let v := wellFounded_lt.fix (C := fun _ : I => X) step
  let y : X := fun m => v (π m) m
  have eq (i : I) : v i = next i (stem π i y) := WellFounded.fix_eq _ step i
  refine ⟨y, fun i => ?_⟩
  have he : digit π i y = digit π i (v i) :=
    digit_eq.mpr (fun m h => by simp only [y,h])
  rw [he,eq i]
  exact avoid _ _

namespace Prune

/-- The successor cardinal is used only to bound the length of the deletion. -/
abbrev Stage := (Order.succ #X).ord.ToType

def layers (cut : Set X → Set X) : Stage → Set X :=
  wellFounded_lt.fix (C := fun _ : Stage => Set X)
    (fun i recs => ⋂ j, ⋂ h : j < i, cut (recs j h))

theorem layers_iff {cut : Set X → Set X} {i : Stage} {x : X} :
    x ∈ layers cut i ↔ ∀ j < i, x ∈ cut (layers cut j) := by
  conv_lhs =>
    unfold layers
    rw [WellFounded.fix_eq]
  exact mem_iInter₂

theorem stable {cut : Set X → Set X} (dec : ∀ s, cut s ⊆ s) :
    ∃ i, layers cut i = cut (layers cut i) := by
  by_contra! ne
  have witness (i : Stage) : ∃ y ∈ layers cut i, y ∉ cut (layers cut i) :=
    not_subset.mp (fun h => ne i (Subset.antisymm h (dec _)))
  choose f hf out using witness
  have sep (i j : Stage) (lt : i < j) : f i ≠ f j := by
    intro e
    apply out i
    rw [e]
    exact layers_iff.mp (hf j) i lt
  have inj : Function.Injective f := by
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => sep j i h e.symm)
      (le_of_not_gt fun h => sep i j h e)
  have h := mk_le_of_injective inj
  rw [show #Stage = Order.succ #X from mk_ord_toType _] at h
  exact (Order.lt_succ _).not_ge h

/-- In a decreasing sequence of answers the union of the countable
answers is countable, even at an uncountable limit. -/
theorem first_small (A : Stage → Set X) (dec : Antitone A) :
    {x | ∃ j, (A j).Countable ∧ x ∈ A j}.Countable := by
  by_cases h : {j | (A j).Countable}.Nonempty
  · obtain ⟨j,hj,least⟩ := wellFounded_lt.has_min _ h
    apply (show (A j).Countable from hj).mono
    rintro x ⟨k,hk,hx⟩
    exact dec (le_of_not_gt (least _ hk)) hx
  · apply (countable_empty (α := X)).mono
    rintro _ ⟨j,hj,_⟩
    exact (h ⟨j,hj⟩).elim

variable {S : Type} [Countable S]

/-- A single pruning handles all cells by including the cell in the query.
A small answer deletes its entire fibre in all cells at once. -/
theorem simultaneous (fair : Fair π) (P : I → X → S → Set X → Set X)
    (mono : ∀ i t s, Monotone (P i t s)) :
    ∃ H : Set X, H.Nonempty ∧ ∀ y ∈ H, ∀ i s,
      digit π i y ∈ P i (stem π i y) s H → ¬ (P i (stem π i y) s H).Countable := by
  let cut (A : Set X) := {y ∈ A | ∀ i s,
    digit π i y ∈ P i (stem π i y) s A → ¬ (P i (stem π i y) s A).Countable}
  have dec (A : Set X) : cut A ⊆ A := fun _ h => h.1
  have anti : Antitone (layers cut) := by
    intro i j hij x hx
    rcases hij.eq_or_lt with rfl | lt
    · exact hx
    exact dec _ (layers_iff.mp hx i lt)
  let bad (i : I) (t : X) := ⋃ s : S,
    {x | ∃ j, (P i t s (layers cut j)).Countable ∧ x ∈ P i t s (layers cut j)}
  have small (i : I) (t : X) : (bad i t).Countable :=
    countable_iUnion fun s => first_small (fun j => P i t s (layers cut j))
      (fun _ _ h => mono i t s (anti h))
  obtain ⟨y,hy⟩ := fair.diagonal bad small
  have all (j : Stage) : y ∈ layers cut j := by
    have wf : WellFounded (fun a b : Stage => a < b) := wellFounded_lt
    induction j using wf.induction with
    | h j ih =>
      refine layers_iff.mpr (fun k hk => ⟨ih k hk,fun i s mem ct => hy i ?_⟩)
      exact mem_iUnion.mpr ⟨s,k,ct,mem⟩
  obtain ⟨j,hj⟩ := stable dec
  exact ⟨layers cut j,⟨y,all j⟩,fun _ h => (hj.subset h).2⟩

end Prune
end
end InfinitaryCombinatorics.Formalizations.CHBracket
