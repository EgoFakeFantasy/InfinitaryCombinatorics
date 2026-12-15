import InfinitaryCombinatorics.MAD.SparseOn
import InfinitaryCombinatorics.Forcing.CohenTight

/-!
# The Cohen case of BGHR Proposition 30(3)

Apply the local dense-hit test to the countably many different
possible-point sets below the given Boolean value. Both the condition
and the name can be local. The index set of the product is arbitrary.
-/

namespace InfinitaryCombinatorics.Forcing.Cohen

open Set MADTheory SetIdeal Invariants Invariants.Relational

variable {I : Type} {J : SetIdeal ℕ} {A : Set (Set ℕ)}

/-- No nonzero condition makes the name infinite and almost disjoint
from every old small set. -/
def Resistant (J : SetIdeal ℕ) (I : Type) : Prop :=
  ∀ (v : ℕ → Completion (Poset I)) (p : Completion (Poset I)), p ≤ infiniteValue v →
    (∀ a : Set ℕ, J.Small (· ∈ a) → p ≤ finiteOn v a) → p = ⊥

theorem possible_infinite_below {v : ℕ → Completion (Poset I)} {p : Completion (Poset I)}
    (nz : p ≠ ⊥) (inf : p ≤ infiniteValue v) : (possiblePoints v p).Infinite := by
  intro f
  obtain ⟨b,hb⟩ := f.bddAbove
  obtain ⟨n,hn⟩ := compatible_piece nz (inf.trans (iInf_le _ (b+1)))
  obtain ⟨l,pos⟩ := positive_inf_join hn
  exact Nat.not_succ_le_self b (l.trans (hb pos))

theorem resistant_of_denseHit (h : DenseHit J) (I : Type) : Resistant J I := by
  intro v p inf miss
  by_contra nz
  let R := {x | ∃ q : Poset I, cone q ≤ p ∧ possiblePoints v (cone q) = x}
  obtain ⟨_,⟨t,rfl⟩,lt⟩ := cone_dense.2 _ nz
  have ne : R.Nonempty := ⟨_,t,lt,rfl⟩
  have hc : R.Countable := (countable_possibilities v).mono (by
    rintro _ ⟨q,_,rfl⟩
    exact mem_range_self _)
  have large : ∀ x ∈ R, x.Infinite := by
    rintro _ ⟨q,l,rfl⟩
    exact possible_infinite_below (cone_pos q) (l.trans inf)
  obtain ⟨a,ha,_,⟨q,l,rfl⟩,hit⟩ := h R ne hc large
  obtain ⟨k,pos⟩ := compatible_piece (cone_pos q) (l.trans (miss a ha))
  obtain ⟨_,⟨r,rfl⟩,b⟩ := cone_dense.2 _ pos
  have le : cone r ≤ cone q := b.trans inf_le_left
  have sub : possiblePoints v (cone r) ⊆ possiblePoints v (cone q) := fun n hn e =>
    hn (bot_unique ((inf_le_inf_right _ le).trans_eq e))
  obtain ⟨n,⟨hn,mem⟩,kn⟩ := infinite_tail_point (hit _ ⟨r,le.trans l,rfl⟩ sub) k
  have no : cone r ≤ (v n)ᶜ :=
    (b.trans inf_le_right).trans ((iInf_le _ n).trans ((iInf_le _ kn).trans (iInf_le _ mem)))
  exact hn (bot_unique ((inf_le_inf_right _ no).trans compl_inf_eq_bot.le))

theorem resistant_of_borelSquareLike (h : BorelSquareLike J) (I : Type) : Resistant J I :=
  resistant_of_denseHit h.denseHit I

theorem resistant_of_finiteSquareLike (h : FiniteSquareLike J) (I : Type) : Resistant J I :=
  resistant_of_denseHit h.denseHit I

theorem Resistant.family (h : Resistant (generatedIdeal A) I)
    {v : ℕ → Completion (Poset I)} (hv : InfiniteName v) :
    (⨅ a : A, finiteOn v a.val) = ⊥ := by
  apply h v
  · rw [infiniteValue_iff.mpr hv]
    exact le_top
  · exact fun _ small => finiteOn_ideal small (fun a ha => iInf_le _ (⟨a,ha⟩ : A))

end InfinitaryCombinatorics.Forcing.Cohen
