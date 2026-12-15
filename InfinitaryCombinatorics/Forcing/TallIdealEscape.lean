import InfinitaryCombinatorics.Forcing.IdealEscape
import InfinitaryCombinatorics.MAD.SacksNewReal

/-!
# Destruction of a tall ideal requires a new binary real

Chodounský–Guzmán, APAL 172 (2021), 102905, proof of Theorem 6.
Here the carrier is countable. Tallness is explicit: it is essential
when working with arbitrary admissible ideals (the old set of all
integers already witnesses the destruction predicate for Fin).
-/
namespace InfinitaryCombinatorics.Forcing.IdealEscape
open Set SetIdeal

variable {B X : Type} [CompleteBooleanAlgebra B] {p : B}

noncomputable def bits (w : X → B) (e : ℕ → X) (n : ℕ) (b : Bool) : B :=
  if b then w (e n) else (w (e n))ᶜ

theorem bits_name (w : X → B) (e : ℕ → X) : PartitionName (bits w e) := by
  constructor
  · intro n
    exact top_unique (sup_compl_eq_top.ge.trans (sup_le
      (le_iSup (bits w e n) true) (le_iSup (bits w e n) false)))
  intro n a b ne
  cases a <;> cases b <;> simp_all [bits]

theorem Witness.fresh {I : SetIdeal X} (adm : Admissible I) (tall : Tall I)
    {w : X → B} (hw : Witness I p w) {e : ℕ → X} (he : Function.Surjective e) :
    Sacks.Fresh (bits w e) p := by
  intro x
  rw [le_compl_iff_disjoint_right,disjoint_iff]
  by_contra ne
  let q := p ⊓ ⨅ n, bits w e n (x n)
  have qp : q ≤ p := inf_le_left
  let A := {a : X | q ≤ w a}
  have mem (a : X) (hit : q ⊓ w a ≠ ⊥) : a ∈ A := by
    obtain ⟨n,rfl⟩ := he a
    have l : q ≤ bits w e n (x n) := inf_le_right.trans (iInf_le _ n)
    cases h : x n with
    | false =>
      rw [h] at l
      exact False.elim (hit (disjoint_iff.mp (le_compl_iff_disjoint_right.mp l)))
    | true =>
      rw [h] at l
      exact l
  have inf : A.Infinite := by
    intro fin
    have fs (D : Set X) (hf : D.Finite) : I.Small (· ∈ D) := by
      induction D, hf using Set.Finite.induction_on with
      | empty => exact I.empty_small
      | @insert a s _ _ ih =>
        rw [← singleton_union]
        exact I.union_small (adm.2 a) ih
    obtain ⟨a,out,hit⟩ := (hw A (fs A fin)).1 q qp ne
    exact out (mem a hit)
  obtain ⟨u,sub,hu,small⟩ := tall A inf
  obtain ⟨r,rq,pos,F,fin,avoid⟩ := (hw u small).2 q qp ne
  obtain ⟨a,ha,out⟩ := (hu.diff fin).nonempty
  exact pos ((inf_eq_left.mpr (rq.trans (show q ≤ w a from sub ha))).symm.trans (avoid a ha out))

theorem Destroyed.fresh [Nonempty X] [Countable X] {I : SetIdeal X}
    (adm : Admissible I) (tall : Tall I) (h : Destroyed I p) :
    ∃ v : ℕ → Bool → B, PartitionName v ∧ Sacks.Fresh v p := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨e,he⟩ := exists_surjective_nat X
  exact ⟨bits w e,bits_name w e,hw.fresh adm tall he⟩

end InfinitaryCombinatorics.Forcing.IdealEscape
