import Mathlib.Data.List.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Ordered finite anchor insertion

This is the finite positional re-description step for a literal rich lift.
The old packet's marked positions are retained in the same order; all
unmarked positions are filled by the prescribed free tuple.
-/
namespace Formalizations.MeetingMADNegative

/-- A finite ordered reservoir in the open gap above lo and below optional hi. -/
def GapRoom (a : Set ℕ) (r lo : ℕ) (hi : Option ℕ) : Prop :=
  ∃ l : List ℕ, l.Pairwise (· < ·) ∧ l.length = r ∧
    ∀ x ∈ l, x ∈ a ∧ lo < x ∧ ∀ u, hi = some u → x < u

/-- Each available gap, including the initial and terminal ones, has room
for the entire anchor budget. -/
def Spacing (a : Set ℕ) (r lo : ℕ) : List ℕ → Prop
  | [] => GapRoom a r lo none
  | x :: xs => lo < x ∧ GapRoom a r lo (some x) ∧ Spacing a r x xs

theorem GapRoom.mono {a : Set ℕ} {r r' lo : ℕ} {hi : Option ℕ}
    (h : GapRoom a r lo hi) (h' : r' ≤ r) : GapRoom a r' lo hi := by
  obtain ⟨l, hsort, hlen, hmem⟩ := h
  refine ⟨l.take r', hsort.take, ?_, ?_⟩
  · rw [List.length_take, hlen, min_eq_left h']
  · intro x hx
    exact hmem x (List.mem_of_mem_take hx)

theorem Spacing.mono {a : Set ℕ} {r r' lo : ℕ} {base : List ℕ}
    (h : Spacing a r lo base) (h' : r' ≤ r) : Spacing a r' lo base := by
  induction base generalizing lo with
  | nil =>
      exact GapRoom.mono h h'
  | cons x xs ih =>
      exact ⟨h.1, GapRoom.mono h.2.1 h', ih h.2.2⟩

/-- Consume the first anchor point of a nonempty reservoir, retaining
a one-smaller reservoir strictly above it in the same gap. -/
theorem GapRoom.pop {a : Set ℕ} {r lo : ℕ} {hi : Option ℕ}
    (h : GapRoom a (r+1) lo hi) :
    ∃ x, x ∈ a ∧ lo < x ∧ (∀ u, hi = some u → x < u) ∧ GapRoom a r x hi := by
  obtain ⟨l,hsort,hlen,hmem⟩ := h
  cases l with
  | nil => simp at hlen
  | cons x xs =>
      have htail := List.pairwise_cons.mp hsort
      have hx := hmem x List.mem_cons_self
      refine ⟨x,hx.1,hx.2.1,hx.2.2,xs,htail.2,by simpa using hlen,?_⟩
      intro y hy
      have hy' := hmem y (List.mem_cons_of_mem _ hy)
      exact ⟨hy'.1,htail.1 y hy,hy'.2.2⟩

/-- A true marker is an old-actor anchor; a false marker uses exactly the
next free point. The relation tracks all actual positions. -/
inductive Interleaves (a : Set ℕ) : List Bool → List ℕ → List ℕ → Prop
  | nil : Interleaves a [] [] []
  | free {p q : List ℕ}
      {mask : List Bool} {x : ℕ} :
      Interleaves a mask p q → Interleaves a (false :: mask) (x :: p) (x :: q)
  | anchor {mask : List Bool} {p q : List ℕ} {x : ℕ} :
      x ∈ a → Interleaves a mask p q → Interleaves a (true :: mask) p (x :: q)

/-- Ordered insertion in exactly the given marked positions. This accounts
for initial, interior and terminal anchor runs, including empty free tuples. -/
theorem insert_marked_positions (a : Set ℕ) (mask : List Bool) (base : List ℕ)
    (r lo : ℕ) (hbase : base.length = mask.count false)
    (hbudget : mask.count true ≤ r) (hspace : Spacing a r lo base) :
    ∃ out : List ℕ, Interleaves a mask base out ∧ out.Pairwise (· < ·) ∧
      ∀ x ∈ out, lo < x := by
  induction mask generalizing base r lo with
  | nil =>
      have hb : base = [] := by simpa using hbase
      subst base
      exact ⟨[],Interleaves.nil,List.Pairwise.nil,by simp⟩
  | cons b mask ih =>
      cases b with
      | false =>
          cases base with
          | nil => simp at hbase
          | cons x xs =>
              have hb : xs.length = mask.count false := by
                simpa using hbase
              have hc : mask.count true ≤ r := by simpa using hbudget
              obtain ⟨out,hi,hsort,habove⟩ := ih xs r x hb hc hspace.2.2
              refine ⟨x :: out,Interleaves.free hi,List.pairwise_cons.mpr ⟨habove,hsort⟩,?_⟩
              intro y hy
              rcases List.mem_cons.mp hy with rfl | hy
              · exact hspace.1
              · exact hspace.1.trans (habove y hy)
      | true =>
          cases r with
          | zero => simp at hbudget
          | succ r =>
              have hb : base.length = mask.count false := by simpa using hbase
              have hc : mask.count true ≤ r := by
                simp at hbudget
                omega
              have hx : ∃ x, x ∈ a ∧ lo < x ∧ Spacing a r x base := by
                cases base with
                | nil =>
                    obtain ⟨x,ha,hlo,_,hroom⟩ := GapRoom.pop hspace
                    exact ⟨x,ha,hlo,hroom⟩
                | cons y ys =>
                    obtain ⟨x,ha,hlo,hy,hroom⟩ := GapRoom.pop hspace.2.1
                    exact ⟨x,ha,hlo,hy y rfl,hroom,Spacing.mono hspace.2.2 (by omega)⟩
              obtain ⟨x,ha,hlo,hspace'⟩ := hx
              obtain ⟨out,hi,hsort,habove⟩ := ih base r x hb hc hspace'
              refine ⟨x :: out,Interleaves.anchor ha hi,List.pairwise_cons.mpr ⟨habove,hsort⟩,?_⟩
              intro y hy
              rcases List.mem_cons.mp hy with rfl | hy
              · exact hlo
              · exact hlo.trans (habove y hy)

theorem Interleaves.length {a : Set ℕ} {mask : List Bool} {p q : List ℕ}
    (h : Interleaves a mask p q) : q.length = mask.length := by
  induction h with
  | nil => rfl
  | free _ ih => simp [ih]
  | anchor _ _ ih => simp [ih]

theorem Interleaves.marked_mem {a : Set ℕ} {mask : List Bool} {p q : List ℕ}
    (h : Interleaves a mask p q) :
    ∀ (i : ℕ), mask[i]? = some true → ∃ x ∈ a, q[i]? = some x := by
  induction h with
  | nil =>
      intro i hi
      simp at hi
  | free h ih =>
      intro i hi
      cases i with
      | zero => simp at hi
      | succ i => simpa using ih i (by simpa using hi)
  | anchor hx h ih =>
      intro i hi
      cases i with
      | zero => exact ⟨_,hx,rfl⟩
      | succ i => simpa using ih i (by simpa using hi)

theorem Interleaves.free_sublist {a : Set ℕ} {mask : List Bool} {p q : List ℕ}
    (h : Interleaves a mask p q) : p.Sublist q := by
  induction h with
  | nil => exact List.Sublist.slnil
  | free _ ih => exact ih.cons_cons _
  | anchor _ _ ih => exact ih.cons _

/-- A finite set with sufficiently many points supplies a strictly ordered
reservoir; only the given physical positions are used. -/
theorem gapRoom_of_finset {a : Set ℕ} (P : Finset ℕ) {r lo : ℕ}
    {hi : Option ℕ} (hr : r ≤ P.card)
    (hp : ∀ x ∈ P, x ∈ a ∧ lo < x ∧ ∀ u, hi = some u → x < u) :
    GapRoom a r lo hi := by
  have hc : GapRoom a P.card lo hi := by
    refine ⟨P.sort (· ≤ ·), ?_, by simp, ?_⟩
    · exact P.sortedLT_sort.pairwise
    · intro x hx
      exact hp x (by simpa using hx)
  exact hc.mono hr

#print axioms GapRoom.mono
#print axioms Spacing.mono
#print axioms GapRoom.pop
#print axioms insert_marked_positions
#print axioms Interleaves.marked_mem
#print axioms Interleaves.free_sublist
#print axioms gapRoom_of_finset

end Formalizations.MeetingMADNegative

