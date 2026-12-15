import Mathlib.Order.CompleteBooleanAlgebra

/-! Boolean-valued sets over an external algebra. The index of every node is
small. Quantifiers over all names need not be small. -/

noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
universe u

inductive Name (B : Type u) : Type (u + 1) where
  | mk (I : Type u) (child : I → Name B) (weight : I → B)

namespace Name
variable {B : Type u} [CompleteBooleanAlgebra B]

def idx : Name B → Type u
  | mk I _ _ => I

def child : (x : Name B) → x.idx → Name B
  | mk _ f _ => f

def weight : (x : Name B) → x.idx → B
  | mk _ _ p => p

/-- Both directions use the same orientation of recursive calls.
This makes recursion structural on the first name alone. -/
def eqv (x y : Name B) : B :=
  match x with
  | mk _ f p =>
    (⨅ i, p i ⇨ ⨆ j, y.weight j ⊓ eqv (f i) (y.child j)) ⊓
    (⨅ j, y.weight j ⇨ ⨆ i, p i ⊓ eqv (f i) (y.child j))

theorem eqv_mk {I : Type u} (f : I → Name B) (p : I → B) (y : Name B) :
    eqv (mk I f p) y =
    (⨅ i, p i ⇨ ⨆ j, y.weight j ⊓ eqv (f i) (y.child j)) ⊓
    (⨅ j, y.weight j ⇨ ⨆ i, p i ⊓ eqv (f i) (y.child j)) := rfl

def mem (x y : Name B) : B := ⨆ j, y.weight j ⊓ eqv x (y.child j)

theorem left (x y : Name B) (i : x.idx) :
    eqv x y ⊓ x.weight i ≤ mem (x.child i) y := by
  cases x
  exact le_himp_iff.mp (inf_le_left.trans (iInf_le _ i))

@[simp] theorem refl (x : Name B) : eqv x x = ⊤ := by
  induction x with
  | mk I f p ih =>
    rw [eqv]
    simp only [idx, child, weight]
    apply top_unique
    apply le_inf <;> refine le_iInf fun i => le_himp_iff.mpr ?_
    all_goals exact le_iSup_of_le i (by simp [ih])

theorem symm (x y : Name B) : eqv x y = eqv y x := by
  induction x generalizing y with
  | mk I f p ih =>
    cases y with
    | mk J g q =>
      rw [eqv_mk, eqv_mk g q]
      simp only [idx, weight, child, ih]
      exact inf_comm _ _

/-- At a common Boolean condition, follow one edge of the first
bisimulation and then an edge of the second. -/
private theorem follow (x y z : Name B)
    (step : ∀ i j k, eqv (x.child i) (y.child j) ⊓ eqv (y.child j) (z.child k) ≤
      eqv (x.child i) (z.child k)) (i : x.idx) :
    eqv x y ⊓ eqv y z ⊓ x.weight i ≤ mem (x.child i) z := by
  rw [inf_right_comm]
  refine (inf_le_inf_right _ (left x y i)).trans ?_
  unfold mem
  rw [iSup_inf_eq]
  refine iSup_le fun j => ?_
  rw [inf_comm (y.weight j), inf_assoc, inf_comm (y.weight j)]
  refine (inf_le_inf_left _ (left y z j)).trans ?_
  unfold mem
  rw [inf_iSup_eq]
  refine iSup_le fun k => le_iSup_of_le k ?_
  rw [inf_left_comm]
  exact inf_le_inf_left _ (step i j k)

theorem trans (x y z : Name B) : eqv x y ⊓ eqv y z ≤ eqv x z := by
  induction x generalizing y z with
  | mk I f p ih =>
    let x := mk I f p
    have fwd := follow x y z (fun i _ _ => ih i _ _)
    have rev := follow z y x (by
      intro k j i
      rw [symm (z.child k), symm (y.child j) (x.child i), inf_comm, symm (z.child k)]
      exact ih i _ _)
    rw [eqv_mk f p z]
    refine le_inf (le_iInf fun i => le_himp_iff.mpr (fwd i)) (le_iInf fun j => le_himp_iff.mpr ?_)
    have h := rev j
    rw [symm z y, symm y x, inf_comm (eqv y z)] at h
    simp only [mem, symm (z.child j)] at h
    exact h

theorem mem_left (x y z : Name B) : eqv x y ⊓ mem y z ≤ mem x z := by
  unfold mem
  rw [inf_iSup_eq]
  refine iSup_le fun i => le_iSup_of_le i ?_
  rw [inf_left_comm]
  exact inf_le_inf_left _ (trans _ _ _)

theorem mem_right (x y z : Name B) : eqv y z ⊓ mem x y ≤ mem x z := by
  unfold mem
  rw [inf_iSup_eq]
  refine iSup_le fun i => ?_
  rw [← inf_assoc, inf_comm]
  exact (inf_le_inf_left _ (left y z i)).trans (mem_left _ _ _)

end Name
end InfinitaryCombinatorics.Forcing.Boolean
