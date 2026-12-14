import InfinitaryCombinatorics.Forcing.EDRoot

/-! Amalgamate a common earlier extension, a shared root coordinate
and disjoint remaining supports. Only the old promises can obstruct
the union of the two conditions. -/
namespace InfinitaryCombinatorics.Forcing.StemIteration
open Set Cardinal Invariants Invariants.Relational

namespace Presentation
variable {I : Type} [LinearOrder I] (C : Presentation I (· ≠ ·))

theorem blank_under {p q : Raw I} (j : I) (b : q.atCoord j = blank) :
    let a := p.atCoord j
    let z := q.atCoord j
    z.1.1 ≤ a.1.1 ∧ z.2 ⊆ a.2 ∧
    (∀ n (h : n < z.1.1) (k : n < a.1.1), digit a n k = digit z n h) ∧
    ∀ n, z.1.1 ≤ n → ∀ k : n < a.1.1, ∀ l ∈ z.2, C.rule j p l n (digit a n k) := by
  simp [b,blank]

theorem glue {A : Set I} {p r t : Raw I} {i : I}
    (tr : Ext C.rule (Iio i) t r) (tp : Ext C.rule (Iio i) t p)
    (off : ∀ j ∈ A, i < j → r.atCoord j = blank ∨ p.atCoord j = blank)
    (hit : let a := r.atCoord i
           let b := p.atCoord i
           b.1.1 ≤ a.1.1 ∧
           (∀ n (h : n < b.1.1) (k : n < a.1.1), digit a n k = digit b n h) ∧
           ∀ n, b.1.1 ≤ n → ∀ k : n < a.1.1, ∀ j ∈ b.2, C.rule i t j n (digit a n k)) :
    ∃ w, Ext C.rule A w r ∧ Ext C.rule A w p := by
  classical
  let c : Cell I := ((r.atCoord i).1,(r.atCoord i).2 ∪ (p.atCoord i).2)
  let f (j : I) := if j < i then t.atCoord j else if j = i then c else
    if r.atCoord j = blank then p.atCoord j else r.atCoord j
  have finite : {j | f j ≠ blank}.Finite := by
    apply (((t.finite.union p.finite).union r.finite).insert i).subset
    intro j hj
    by_contra out
    have ne : j ≠ i := fun e => out (Or.inl e)
    have et : t.atCoord j = blank := not_not.mp fun u => out (Or.inr (Or.inl (Or.inl u)))
    have ep : p.atCoord j = blank := not_not.mp fun u => out (Or.inr (Or.inl (Or.inr u)))
    have er : r.atCoord j = blank := not_not.mp fun u => out (Or.inr (Or.inr u))
    exact hj (by simp [f,ne,et,ep,er])
  let w : Raw I := ⟨f,finite⟩
  have left (j) (l : j < i) : w.atCoord j = t.atCoord j := if_pos l
  have mid : w.atCoord i = c := by simp [w,f]
  have tail (j) (l : i < j) : w.atCoord j =
      if r.atCoord j = blank then p.atCoord j else r.atCoord j := by
    simp [w,f,l.not_gt,l.ne']
  have a := C.splice (A := Iio i) tr left (fun _ no yes => (no yes).elim)
  have b := C.splice (A := Iio i) tp left (fun _ no yes => (no yes).elim)
  refine ⟨w,fun j hj => ?_,fun j hj => ?_⟩
  · rcases lt_trichotomy j i with l | rfl | l
    · exact a j l
    · simp only [mid]
      exact ⟨le_rfl,Finset.subset_union_left,fun _ _ _ => rfl,fun _ s k => (k.not_ge s).elim⟩
    by_cases er : r.atCoord j = blank
    · exact C.blank_under j er
    exact C.copy (A := {j}) (p := w) (q := r) (by
      intro x hx; have ex : x = j := hx; subst x
      exact (tail j l).trans (if_neg er)) j rfl
  rcases lt_trichotomy j i with l | rfl | l
  · exact b j l
  · simp only [mid]
    obtain ⟨le,eq,ok⟩ := hit
    exact ⟨le,Finset.subset_union_right,eq,fun n s k u hu =>
      C.mono (C.copy left) (ok n s k u hu)⟩
  rcases off j hj l with er | ep
  · exact C.copy (A := {j}) (p := w) (q := p) (by
      intro x hx; have ex : x = j := hx; subst x
      exact (tail j l).trans (if_pos er)) j rfl
  exact C.blank_under j ep

end Presentation

end InfinitaryCombinatorics.Forcing.StemIteration
