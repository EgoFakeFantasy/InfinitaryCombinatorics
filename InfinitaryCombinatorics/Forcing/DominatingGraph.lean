import InfinitaryCombinatorics.Forcing.IdealEscape
import InfinitaryCombinatorics.Forcing.GroundValues

/-!
# Dominating a ground universe and escaping the Fubini square

Chodounský–Guzmán, APAL 172 (2021), 102905, Theorem 6(3), Fin² part.
The graph of the dominating function witnesses destruction. Infinite
sections of an old Fin²-small set are allowed; the finitely many initial
values of the function are decided only after a further refinement.
-/
namespace InfinitaryCombinatorics.Forcing.IdealEscape
open Set SetIdeal

variable {B : Type} [CompleteBooleanAlgebra B] {p : B} {v : ℕ → ℕ → B}

def Dominates (p : B) (v : ℕ → ℕ → B) : Prop :=
  PartitionName v ∧ ∀ f : ℕ → ℕ, p ≤ leStar (checkName B f) v

private theorem prefix_bound (h : PartitionName v) (k : ℕ) (q : B) (nz : q ≠ ⊥) :
    ∃ r ≤ q, r ≠ ⊥ ∧ ∃ u : Set (ℕ × ℕ), u.Finite ∧
      ∀ n < k, ∀ m, (n,m) ∉ u → r ⊓ v n m = ⊥ := by
  induction k with
  | zero => exact ⟨q,le_rfl,nz,∅,finite_empty,fun _ hn => (Nat.not_lt_zero _ hn).elim⟩
  | succ k ih =>
    obtain ⟨r,rq,rn,u,hu,miss⟩ := ih
    obtain ⟨i,hi⟩ := h.possible rn k
    refine ⟨_,inf_le_left.trans rq,hi,_,hu.insert (k,i),fun n hn m hnm => ?_⟩
    rcases (Nat.le_of_lt_succ hn).eq_or_lt with rfl | lt
    · have ne : i ≠ m := fun e => hnm (e ▸ mem_insert _ _)
      exact bot_unique ((inf_le_inf_right _ inf_le_right).trans_eq (h.2 _ i m ne))
    exact bot_unique ((inf_le_inf_right _ inf_le_left).trans_eq
      (miss n lt m (fun e => hnm (mem_insert_of_mem _ e))))

theorem bound_rows {a : Set (ℕ × ℕ)} (ha : finiteSquare.Small (· ∈ a)) :
    ∃ f : ℕ → ℕ, ∃ k, ∀ n ≥ k, ∀ m, (n,m) ∈ a → m < f n := by
  obtain ⟨k,hk⟩ := ((finiteSquare_small _).mp ha).bddAbove
  have h (n : ℕ) : ∃ t : ℕ, k + 1 ≤ n → ∀ m, (n,m) ∈ a → m < t := by
    by_cases hn : k + 1 ≤ n
    · have hf : {m | (n,m) ∈ a}.Finite :=
        not_infinite.mp fun h => Nat.not_succ_le_self k (hn.trans (hk h))
      obtain ⟨m,hm⟩ := hf.bddAbove
      exact ⟨m + 1,fun _ _ hi => Nat.lt_succ_of_le (hm hi)⟩
    exact ⟨0,fun e => (hn e).elim⟩
  choose f hf using h
  exact ⟨f,k + 1,hf⟩

/-- The very same name that dominates gives a graph meeting each
ground-model member of the Fubini square in a finite set. -/
theorem Dominates.graph (h : Dominates p v) :
    Witness finiteSquare p (fun x => v x.1 x.2) := by
  intro a ha
  obtain ⟨f,k,hf⟩ := bound_rows ha
  have vp := h.2 f
  rw [leStar_ground f h.1] at vp
  have small (q : B) (qp : q ≤ p) (pos : q ≠ ⊥) :
      ∃ r ≤ q, r ≠ ⊥ ∧ ∃ m, ∀ n ≥ m, ∀ c, (n,c) ∈ a → r ⊓ v n c = ⊥ := by
    obtain ⟨l,hl⟩ := compatible_piece pos (qp.trans vp)
    refine ⟨_,inf_le_left,hl,max k l,fun n hn c hc => ?_⟩
    by_contra nz
    have h' := event_of_compatible h.1 nz
      (show _ ≤ event (v n) (eventualTest l f n) from inf_le_right.trans (iInf_le _ n))
    exact (hf n (le_max_left _ _ |>.trans hn) c hc).not_ge
      (h' (le_max_right _ _ |>.trans hn))
  constructor
  · intro q qp pos
    obtain ⟨r,rq,rn,m,hm⟩ := small q qp pos
    obtain ⟨i,hi⟩ := h.1.possible rn m
    exact ⟨(m,i),fun he => hi (hm _ le_rfl _ he),
      fun e => hi (bot_unique ((inf_le_inf_right _ rq).trans_eq e))⟩
  intro q qp pos
  obtain ⟨r,rq,rn,m,hm⟩ := small q qp pos
  obtain ⟨t,tr,tn,u,hu,miss⟩ := prefix_bound h.1 m r rn
  refine ⟨t,tr.trans rq,tn,u,hu,?_⟩
  rintro ⟨n,c⟩ hnc out
  rcases lt_or_ge n m with lt | ge
  · exact miss n lt c out
  exact bot_unique ((inf_le_inf_right _ tr).trans_eq (hm n ge c hnc))

end InfinitaryCombinatorics.Forcing.IdealEscape
