import InfinitaryCombinatorics.Forcing.DominatingGraph
import InfinitaryCombinatorics.Forcing.Projection

/-!
# Reading a dominating real from a square-orthogonal name

For each n, refine the joint cover given by all points on rows i ≥ n,
carrying along the Boolean complement of p as a default. No simultaneous
generic sequence of decisions is required.
-/
namespace InfinitaryCombinatorics.Forcing.IdealEscape
open Set SetIdeal

variable {B : Type} [CompleteBooleanAlgebra B] {p : B} {w : (ℕ × ℕ) → B}

private noncomputable def reader (p : B) (w : (ℕ × ℕ) → B) (n m : ℕ) : B :=
  (⨆ i ≥ n, w (i,m)) ⊔ pᶜ

private theorem total (h : Witness finiteSquare p w) (n : ℕ) :
    (⨆ m, reader p w n m) = ⊤ := by
  apply top_unique
  have le : p ≤ ⨆ m, reader p w n m := by
    apply le_of_dense
    intro q qp pos
    obtain ⟨⟨i,m⟩,out,hit⟩ := (h _ (finiteSquare_rows (finite_lt_nat n))).1 q qp pos
    have ni : n ≤ i := le_of_not_gt out
    exact ⟨_,inf_le_left,hit,le_iSup_of_le m ((le_iSup_of_le i
      (le_iSup_of_le ni inf_le_right)).trans le_sup_left)⟩
  exact sup_compl_eq_top.ge.trans
    (sup_le le (le_iSup_of_le 0 (show pᶜ ≤ reader p w n 0 from le_sup_right)))

private theorem possible {n m : ℕ} {q : B} (qp : q ≤ p)
    (hq : q ⊓ reader p w n m ≠ ⊥) : ∃ i ≥ n, q ⊓ w (i,m) ≠ ⊥ := by
  have bad : q ⊓ pᶜ = ⊥ :=
    bot_unique ((inf_le_inf_right _ qp).trans_eq inf_compl_eq_bot)
  rw [reader,inf_sup_left,bad,sup_bot_eq] at hq
  obtain ⟨i,hi⟩ := positive_inf_join hq
  obtain ⟨ni,h'⟩ := positive_inf_join hi
  exact ⟨i,ni,h'⟩

/-- Each finite vertical prefix may be as long as prescribed by an
arbitrary ground function. Use the increasing envelope so that a hit
on any row i ≥ n bounds the n-th value of the function. -/
theorem Witness.dominates (h : Witness finiteSquare p w) :
    ∃ v, Dominates p v := by
  choose v sub full sep using fun n => refine_cover (reader p w n) (total h n)
  have part : PartitionName v := ⟨full,sep⟩
  refine ⟨v,part,fun f => ?_⟩
  rw [leStar_ground f part]
  let a := {x : ℕ × ℕ | ∃ j ≤ x.1, x.2 < f j}
  have small : finiteSquare.Small (· ∈ a) := by
    refine (finiteSquare_small _).mpr (finite_empty.subset fun i hi => hi ?_)
    apply ((finite_le_nat i).biUnion fun j _ => finite_lt_nat (f j)).subset
    rintro m ⟨j,hj,hm⟩
    exact mem_iUnion₂.mpr ⟨j,hj,hm⟩
  refine le_of_dense fun q qp pos => ?_
  obtain ⟨r,rq,rn,u,hu,miss⟩ := (h _ small).2 q qp pos
  obtain ⟨k,hk⟩ := (hu.image Prod.fst).bddAbove
  refine ⟨r,rq,rn,le_iSup_of_le (k + 1) (le_iInf fun n => ?_)⟩
  rw [← inf_top_eq r,← full n,inf_iSup_eq]
  refine iSup_le fun m => ?_
  by_cases nz : r ⊓ v n m = ⊥
  · exact nz.le.trans bot_le
  have nz' : r ⊓ reader p w n m ≠ ⊥ := fun e =>
    nz (bot_unique ((inf_le_inf_left _ (sub n m)).trans_eq e))
  obtain ⟨i,ni,hi⟩ := possible (rq.trans qp) nz'
  refine le_iSup_of_le m
    (le_iSup_of_le (show eventualTest (k + 1) f n m from fun hn => ?_) inf_le_right)
  exact le_of_not_gt fun lt => hi (miss _ ⟨n,ni,lt⟩ fun he =>
    Nat.not_succ_le_self k ((hn.trans ni).trans (hk (mem_image_of_mem Prod.fst he))))

/-- Local, on the original Boolean value, in both directions. -/
theorem square_iff :
    Destroyed finiteSquare p ↔ ∃ v, Dominates p v :=
  ⟨fun ⟨_,h⟩ => h.dominates,fun ⟨_,h⟩ => ⟨_,h.graph⟩⟩

theorem dominates_of_not_weakP {X : Type} [Countable X] {J : SetIdeal X}
    (proper : J.IsProper) (h : ¬ WeakPIdeal J) (d : Destroyed J p) :
    ∃ v, Dominates p v :=
  square_iff.mp (d.of_katetov (finiteSquare_copy_of_not_weakP proper h).kb.katetov)

end InfinitaryCombinatorics.Forcing.IdealEscape
