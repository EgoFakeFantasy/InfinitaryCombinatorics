import InfinitaryCombinatorics.Forcing.CohenSlalom
import InfinitaryCombinatorics.Forcing.TailValue

/-! A diagonal escape from a countable sequence of full partition
names. It suffices to defeat a given response at one digit at a
time, with no closure or chain condition. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {D E : ℕ → Type} {B : Type} [CompleteBooleanAlgebra B]
  {R : ∀ n, D n → E n → Prop}

theorem tail_escape (pick : ∀ n, E n → D n) (miss : ∀ n b, ¬ R n (pick n b) b)
    (w : ℕ → ∀ n, E n → B) (hw : ∀ i, PartitionName (w i)) :
    ∃ v, PartitionName v ∧ ∀ i, tailValue R v (w i) = ⊥ := by
  let u (n : ℕ) := w n.unpair.1 n
  have hu : PartitionName u :=
    ⟨fun n => (hw n.unpair.1).1 n,fun n => (hw n.unpair.1).2 n⟩
  refine ⟨_,hu.map pick,fun i => bot_unique (iSup_le fun k => ?_)⟩
  let n := Nat.pair i k
  have e : u n = w i n := by simp [u,n]
  apply le_of_eq
  by_contra bad
  obtain ⟨b,pos⟩ := (hw i).possible bad n
  apply pos
  have l : w i n b ≤ mapName pick u n (pick n b) := by
    exact (congrFun e b).ge.trans (le_mapName pick u n b)
  refine bot_unique ((le_inf (inf_le_right.trans (le_inf l le_rfl)) (inf_le_left.trans
    ((iInf_le _ n).trans ((iInf_le _ (Nat.right_le_pair i k)).trans
    ((iInf_le _ (pick n b)).trans ((iInf_le _ b).trans (iInf_le _ (miss n b)))))))).trans
      inf_compl_eq_bot.le)

theorem small_escape [∀ n, Nonempty (D n)] (pick : ∀ n, E n → D n)
    (miss : ∀ n b, ¬ R n (pick n b) b) {J : Type} (small : #J < ℵ₁)
    (w : J → ∀ n, E n → B) (hw : ∀ j, PartitionName (w j)) :
    ∃ v, PartitionName v ∧ ∀ j, tailValue R v (w j) = ⊥ := by
  letI : Countable J := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp small)
  rcases isEmpty_or_nonempty J with emp | ne
  · exact ⟨_,check_partition (fun n => Classical.arbitrary (D n)),isEmptyElim⟩
  obtain ⟨f,onto⟩ := exists_surjective_nat J
  obtain ⟨v,hv,hit⟩ := tail_escape pick miss (fun i => w (f i)) (fun i => hw _)
  refine ⟨v,hv,fun j => ?_⟩
  obtain ⟨i,rfl⟩ := onto j
  exact hit i

theorem tail_opposite {v : ∀ n, D n → B} {w : ∀ n, E n → B}
    (hv : PartitionName v) (hw : PartitionName w)
    {S : ∀ n, E n → D n → Prop} (op : ∀ n a b, R n a b → ¬ S n b a)
    (h : tailValue R v w = ⊤) : tailValue S w v = ⊥ := by
  by_contra nz
  unfold tailValue at nz h
  obtain ⟨i,hi⟩ := positive_join nz
  obtain ⟨j,hj⟩ := compatible_piece hi (le_top.trans h.ge)
  let n := max i j
  obtain ⟨a,ha⟩ := hv.possible hj n
  obtain ⟨b,hb⟩ := hw.possible ha n
  have low : R n a b := by
    by_contra bad
    apply hb
    refine bot_unique ((le_inf (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
      (inf_le_left.trans (inf_le_left.trans (inf_le_right.trans ?_)))).trans
        (inf_compl_eq_bot (a := v n a ⊓ w n b)).le)
    exact (iInf_le _ n).trans ((iInf_le _ (le_max_right i j)).trans
      ((iInf_le _ a).trans ((iInf_le _ b).trans (iInf_le _ bad))))
  apply hb
  refine bot_unique ((le_inf (le_inf inf_le_right (inf_le_left.trans inf_le_right))
    (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans ?_)))).trans
      (inf_compl_eq_bot (a := w n b ⊓ v n a)).le)
  exact (iInf_le _ n).trans ((iInf_le _ (le_max_left i j)).trans
    ((iInf_le _ b).trans ((iInf_le _ a).trans (iInf_le _ (op n a b low)))))

end InfinitaryCombinatorics.Forcing
