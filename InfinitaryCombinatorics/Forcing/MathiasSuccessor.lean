import InfinitaryCombinatorics.Forcing.MathiasUnsplit
import InfinitaryCombinatorics.Forcing.SparseReservoir

/-! One real dominates every name from the first factor. The second
of two points beyond n is large enough after thinning the reservoir
against a Boolean-valued function. -/
namespace InfinitaryCombinatorics.Forcing.RelativeMathias
open Set

variable {P : Type} [Preorder P]

noncomputable def pairs (n j : ℕ) : Completion (Stage P) :=
  ⨆ i ≥ n, ⨆ _ : i < j, generic i ⊓ generic j

theorem pairs_total (n : ℕ) : (⨆ j, pairs (P := P) n j) = ⊤ := by
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  intro p _
  apply cone_le.mp
  refine cone_le_iSup_iff.mpr fun r _ => ?_
  obtain ⟨q,l,i,ni,hi⟩ := extend r n
  obtain ⟨s,m,j,ij,hj⟩ := extend q (i+1)
  refine ⟨s,m.trans l,j,le_iSup_of_le i (le_iSup_of_le ni (le_iSup_of_le
    (show i < j from ij) (le_inf ?_ ?_)))⟩
  · exact le_iSup_of_le s (le_iSup_of_le (m.2.1 hi) le_rfl)
  exact le_iSup_of_le s (le_iSup_of_le hj le_rfl)

theorem dominates :
    ∃ w : ℕ → ℕ → Completion (Stage P), PartitionName w ∧
      ∀ v, PartitionName v → leStar (liftName projection.embed v) w = ⊤ := by
  choose w l total dis using fun n => refine_cover (pairs (P := P) n) (pairs_total n)
  refine ⟨w,⟨total,dis⟩,fun v hv => ?_⟩
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  intro p _
  apply cone_le.mp
  refine cone_le_iSup_iff.mpr fun r _ => ?_
  obtain ⟨x,sub,inf,sparse⟩ := thin_sparse r.pool hv
  obtain ⟨q,qr,eq⟩ := thin r le_rfl sub (r.inf.trans inf)
  let k := q.stem.sup id + 1
  refine ⟨q,qr,k,le_iInf fun n => le_iInf fun hn => le_iInf fun a => le_iInf fun j =>
    le_iInf fun bad => ?_⟩
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff.mpr
  let b := cone q ⊓ projection.embed (v n a)
  have miss : b ⊓ pairs (P := P) n j = ⊥ := by
    by_contra nz
    unfold pairs at nz
    obtain ⟨i,u⟩ := positive_inf_join nz
    obtain ⟨ni,u⟩ := positive_inf_join u
    obtain ⟨ij,u⟩ := positive_inf_join u
    have keep (m) (nm : n ≤ m) : cone q ⊓ generic m ≤ projection.embed (x m) := by
      rw [← eq]
      exact membership q (fun mem => Nat.not_succ_le_self _
        ((hn.trans nm).trans (Finset.le_sup (f := id) mem)))
    have xy : b ⊓ (generic i ⊓ generic j) ≤ projection.embed (x i ⊓ x j) := by
      refine le_trans ?_ (embed_inf projection.embed (x i) (x j)).ge
      exact le_inf ((le_inf (inf_le_left.trans inf_le_left)
        (inf_le_right.trans inf_le_left)).trans (keep i ni))
        ((le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)).trans
          (keep j (ni.trans ij.le)))
    have z := xy.trans (OrderHomClass.mono projection.embed
      (sparse i j ij n ni a (lt_of_not_ge bad)))
    rw [map_compl'] at z
    exact u (bot_unique ((le_inf (inf_le_left.trans inf_le_right) z).trans inf_compl_eq_bot.le))
  exact bot_unique ((le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
    (inf_le_right.trans (inf_le_right.trans (l n j)))).trans_eq miss)

end InfinitaryCombinatorics.Forcing.RelativeMathias
