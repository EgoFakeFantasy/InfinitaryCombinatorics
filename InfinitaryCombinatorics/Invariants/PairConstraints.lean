import InfinitaryCombinatorics.Invariants.SelectionFusion

/-!
# Finite pair constraints

An edge xy is labelled by an upper bound on the smaller of the two
vertex values. Each new marker raises the selected old vertices. The
old inequalities only need a new check on edges with **both** ends
selected. Every other edge retains an endpoint at or below its old minimum.

This is a finite alternative to keeping a history of surviving vertices
in the asymmetric cut argument of Ulrich, Lemma 3.6.
-/

namespace InfinitaryCombinatorics.Invariants
open Set Filter Cardinal

namespace FiniteSelection

namespace PairConstraint

variable {A : Type} [LinearOrder A] {k l m r : A}

abbrev State (A : Type) := (A → A) × (A → A → A)

/-- The first component sets lower bounds. The second records the edge labels. -/
def Admits (k : A) (s : State A) (d : A → A) : Prop :=
  s.1 ≤ d ∧ ∀ x y, x < y → y ≤ k → min (d x) (d y) ≤ s.2 x y

structure Valid (k : A) (s : State A) : Prop where
  bounded : ∀ x, s.1 x ≤ k
  marked : s.1 k = k
  holds : Admits k s s.1

structure Extends (k l r : A) (s t : State A) : Prop where
  raises : s.1 ≤ t.1
  keeps : ∀ x y, x < y → y ≤ k → t.2 x y = s.2 x y
  old : t.1 k = l
  label : t.2 k l = r

variable {s t : State A}

theorem Extends.restrict (e : Extends k l r s t) (kl : k ≤ l)
    {d : A → A} (h : Admits l t d) : Admits k s d := by
  refine ⟨e.raises.trans h.1,?_⟩
  intro x y xy yk
  rw [← e.keeps x y xy yk]
  exact h.2 x y xy (yk.trans kl)

/-- Raise some vertices from the old maximum to the new maximum.
Store the new column only after checking all pairs among the raised vertices. -/
theorem raise [OrderTop A] (h : Valid k s) (kl : k < l)
    (U : Set A) (old : ∀ x ∈ U, s.1 x = k)
    (ok : ∀ x ∈ U, ∀ y ∈ U, x < y → l ≤ s.2 x y)
    (g : A → A) (big : ∀ x, l ≤ g x) :
    ∃ t, Valid l t ∧ s.1 ≤ t.1 ∧ (∀ x y, x < y → y ≤ k → t.2 x y = s.2 x y) ∧
      (∀ x ∈ U, t.1 x = l) ∧ ∀ x, t.2 x l = g x := by
  classical
  let d := fun x => if x ∈ U ∨ x = l then l else s.1 x
  let f := fun x y => if y ≤ k then s.2 x y else if y = l then g x else ⊤
  have bd (x) : d x ≤ l := by
    unfold d
    split
    · exact le_rfl
    exact (h.bounded x).trans kl.le
  have up : s.1 ≤ d := by
    intro x
    unfold d
    split
    · exact (h.bounded x).trans kl.le
    exact le_rfl
  refine ⟨(d,f),⟨bd,?_,le_rfl,?_⟩,up,?_,?_,?_⟩
  · exact ite_eq_left (.inr rfl)
  · intro x y xy yl
    change min (d x) (d y) ≤ f x y
    by_cases yk : y ≤ k
    · rw [show f x y = s.2 x y from ite_eq_left yk]
      have safe := h.holds.2 x y xy yk
      have ny := (yk.trans_lt kl).ne
      have nx := (xy.trans_le yk).trans kl
      by_cases xu : x ∈ U
      · by_cases yu : y ∈ U
        · exact (min_le_left _ _).trans ((bd x).trans (ok x xu y yu xy))
        rw [old x xu,min_eq_right (h.bounded y)] at safe
        rw [show d y = s.1 y from ite_eq_right (not_or.mpr ⟨yu,ny⟩)]
        exact (min_le_right _ _).trans safe
      rw [show d x = s.1 x from ite_eq_right (not_or.mpr ⟨xu,nx.ne⟩)]
      by_cases yu : y ∈ U
      · rw [old y yu,min_eq_left (h.bounded x)] at safe
        exact (min_le_left _ _).trans safe
      rw [show d y = s.1 y from ite_eq_right (not_or.mpr ⟨yu,ny⟩)]
      exact safe
    unfold f
    rw [ite_eq_right yk]
    split
    · exact (min_le_left _ _).trans ((bd x).trans (big x))
    exact le_top
  · exact fun _ _ _ yk => ite_eq_left yk
  · exact fun _ xu => ite_eq_left (.inl xu)
  · intro x
    change f x l = g x
    unfold f
    rw [ite_eq_right kl.not_ge,ite_eq_left rfl]

end PairConstraint

end FiniteSelection
end InfinitaryCombinatorics.Invariants
