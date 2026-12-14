import InfinitaryCombinatorics.Forcing.PredictorTable

/-! Every countable family of Boolean real names admits one predictor
on the entire domain. No chain condition on the algebra is needed. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Predictors
variable {B : Type} [CompleteBooleanAlgebra B]

theorem countable (x : ℕ → ℕ → ℕ → B) (hx : ∀ i, PartitionName (x i)) :
    ∃ p, PredictorName p ∧ ∀ i, predictsValue (x i) p = ⊤ := by
  choose w full dis bound using fun (n : ℕ) (s : Fin n → ℕ) =>
    priority (fun i => prefixValue (x i) s) (x := fun i => x i n)
      ⟨fun i => (hx i).1 n,fun i => (hx i).2 n⟩
  let p : PredictorCode B := (fun _ => ⊤,w)
  have infi : InfiniteName p.1 :=
    fun k => top_unique (le_iSup_of_le k (le_iSup_of_le le_rfl le_rfl))
  refine ⟨p,⟨infi,fun n => ⟨full n,dis n⟩⟩,fun i => ?_⟩
  by_contra h
  have pos : (predictsValue (x i) p)ᶜ ≠ ⊥ := fun e => h (compl_eq_bot.mp e)
  obtain ⟨q,l,nz,k,ok⟩ := settle x hx i (i+1) pos
  suffices hq : q ≤ predictsValue (x i) p from
    nz (bot_unique ((le_inf hq l).trans inf_compl_eq_bot.le))
  refine predicts_bound (k := k) fun n hn s a => ?_
  let r := q ⊓ (p.1 n ⊓ prefixValue (x i) s ⊓ x i n a)
  have mem : r ≤ prefixValue (x i) s :=
    inf_le_right.trans (inf_le_left.trans inf_le_right)
  have sub : r ≤ q ⊓ prefixValue (x i) s ⊓ x i n a :=
    le_inf (le_inf inf_le_left mem) (inf_le_right.trans inf_le_right)
  have total : r = ⨆ b, r ⊓ w n s b := by rw [← inf_iSup_eq,full,inf_top_eq]
  refine total.le.trans (iSup_le fun b => ?_)
  by_cases eq : b = a
  · subst b
    exact inf_le_right
  have u : r ⊓ w n s b ≤ r ⊓ (⨆ j ≤ i, prefixValue (x j) s ⊓ x j n b) :=
    le_inf inf_le_left ((inf_le_inf_right _ mem).trans (bound n s i b))
  rw [inf_iSup_eq] at u
  refine u.trans (iSup_le fun j => ?_)
  rw [inf_iSup_eq]
  refine iSup_le fun ji => ?_
  have z := ok n hn s a j (Nat.lt_succ_of_le ji)
  exact (le_inf ((inf_le_inf sub inf_le_left).trans z) (inf_le_right.trans inf_le_right)).trans
    (((hx j).2 n a b (Ne.symm eq)).le.trans bot_le)

theorem small {J : Type} (lt : #J < ℵ₁) (x : J → ℕ → ℕ → B)
    (hx : ∀ j, PartitionName (x j)) :
    ∃ p, PredictorName p ∧ ∀ j, predictsValue (x j) p = ⊤ := by
  haveI : Countable J := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp lt)
  rcases isEmpty_or_nonempty J with h | h
  · obtain ⟨p,hp,_⟩ := PredictorName.of_real
      (check_partition (B := B) (fun _ : ℕ => (0 : ℕ)))
    exact ⟨p,hp,isEmptyElim⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat J
  obtain ⟨p,hp,u⟩ := countable (fun i => x (f i)) (fun i => hx _)
  refine ⟨p,hp,fun j => ?_⟩
  obtain ⟨i,rfl⟩ := hf j
  exact u i

end Predictors


end InfinitaryCombinatorics.Forcing
