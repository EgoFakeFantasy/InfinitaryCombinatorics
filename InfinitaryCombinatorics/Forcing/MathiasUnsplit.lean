import InfinitaryCombinatorics.Forcing.RelativeMathias

/-! Decide an arbitrary old subset name on an infinite subreservoir.
The favorable side can vary with the first generic. -/
namespace InfinitaryCombinatorics.Forcing.RelativeMathias
open Set

variable {P : Type} [Preorder P]

theorem embed_inf {A D : Type} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra D]
    (e : CompleteLatticeHom A D) (a b : A) : e (a ⊓ b) = e a ⊓ e b := map_inf e a b

private theorem misses (p : Stage P) (s : ℕ → Completion P)
    (dis : ∀ n, p.pool n ⊓ s n = ⊥) :
    cone p ⊓ infiniteValue (fun n => generic n ⊓ projection.embed (s n)) = ⊥ := by
  let k := p.stem.sup id + 1
  refine bot_unique ((inf_le_inf_left _ (iInf_le _ k)).trans ?_)
  rw [inf_iSup₂_eq]
  refine iSup_le fun n => iSup_le fun hn => ?_
  have out : n ∉ p.stem := fun m => Nat.not_succ_le_self _
    (hn.trans (Finset.le_sup (f := id) m))
  refine le_trans (b := (cone p ⊓ generic n) ⊓ projection.embed (s n))
    (le_inf (inf_le_inf_left _ inf_le_left) (inf_le_right.trans inf_le_right)) ?_
  exact ((inf_le_inf_right _ (membership p out)).trans_eq
    (embed_inf (projection (P := P)).embed _ _).symm).trans_eq
      ((congrArg projection.embed (dis n)).trans (map_bot _))

set_option maxHeartbeats 800000 in
theorem unsplit (x : ℕ → Completion P) :
    splits generic (projection.embed ∘ x) = ⊥ := by
  refine cone_dense.detect ?_
  rintro _ ⟨p,rfl⟩ hit
  let l n := p.pool n ⊓ x n
  let r n := p.pool n ⊓ (x n)ᶜ
  by_cases nz : cone p.base ⊓ infiniteValue l ≠ ⊥
  · obtain ⟨_,⟨a,rfl⟩,le⟩ := cone_dense.2 _ nz
    obtain ⟨b,ba,bp⟩ := cone_compat.mp (fun e => cone_pos a
      (bot_unique ((le_inf le_rfl (le.trans inf_le_left)).trans_eq e)))
    obtain ⟨q,qp,eq⟩ := thin p bp (x := l) (fun _ => inf_le_left)
      ((cone_mono ba).trans (le.trans inf_le_right))
    have z := misses q (fun n => (x n)ᶜ) (by
      intro n
      rw [eq]
      exact bot_unique ((inf_le_inf_right _ inf_le_right).trans inf_compl_eq_bot.le))
    simp only [map_compl'] at z
    exact cone_pos q (bot_unique ((le_inf le_rfl
      ((cone_mono qp).trans (hit.trans inf_le_right))).trans_eq z))
  have le : cone p.base ≤ infiniteValue l ⊔ infiniteValue r := by
    have e : (fun n => l n ⊔ r n) = p.pool := funext fun n => by
      exact sup_inf_inf_compl
    exact p.inf.trans_eq ((congrArg infiniteValue e.symm).trans (infiniteValue_union l r))
  have big : cone p.base ≤ infiniteValue r := by
    have h := inf_eq_left.mpr le
    rw [inf_sup_left] at h
    exact h.ge.trans (sup_le ((not_not.mp nz).le.trans bot_le) inf_le_right)
  obtain ⟨q,qp,eq⟩ := thin p le_rfl (x := r) (fun _ => inf_le_left) big
  have z := misses q x (by
    intro n
    rw [eq]
    exact bot_unique ((inf_le_inf_right _ inf_le_right).trans compl_inf_eq_bot.le))
  exact cone_pos q (bot_unique ((le_inf le_rfl
    ((cone_mono qp).trans (hit.trans inf_le_left))).trans_eq z))

end InfinitaryCombinatorics.Forcing.RelativeMathias
