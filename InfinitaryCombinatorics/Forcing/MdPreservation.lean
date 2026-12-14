import InfinitaryCombinatorics.Forcing.Md
import InfinitaryCombinatorics.Forcing.Projection

/-! Preservation of strong Md families and maximality. A new infinite
set almost disjoint from every old member would supply an Md bound.
We construct a total response name even if disjointness is forced only
below one positive condition. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {A : Set (Set ℕ)} {B : Type} [CompleteBooleanAlgebra B] {y : ℕ → B}

private theorem finite_avoid {p : B} (hp : p ≠ ⊥)
    (h : ∀ a : A, p ≤ finiteOn y a.val) (F : Finset A) (n : ℕ) :
    ∃ q ≤ p, q ≠ ⊥ ∧ ∃ k ≥ n, ∀ m ≥ k, ∀ a ∈ F, m ∈ a.val → q ≤ (y m)ᶜ := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨_,le_rfl,hp,n,le_rfl,fun _ _ _ ha => (Finset.notMem_empty _ ha).elim⟩
  | @insert a F _ ih =>
    obtain ⟨q,l,pos,k,kn,avoid⟩ := ih
    obtain ⟨j,nz⟩ := compatible_piece (v := fun j => ⨅ m ≥ j, ⨅ _ : m ∈ a.val, (y m)ᶜ)
      pos (l.trans (h a))
    refine ⟨_,inf_le_left.trans l,nz,max k j,kn.trans (le_max_left _ _),fun m hm b hb mb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact inf_le_right.trans ((iInf_le _ m).trans ((iInf_le _ ((le_max_right _ _).trans hm)).trans
        (iInf_le _ mb)))
    exact inf_le_left.trans (avoid _ ((le_max_left _ _).trans hm) _ hb mb)

private theorem response_name (hy : InfiniteName y) {p : B} (hp : p ≠ ⊥)
    (h : ∀ a : A, p ≤ finiteOn y a.val) :
    ∃ w : ℕ × Finset A → ℕ → B, PartitionName w ∧
      ∀ a : A, (⨆ k, ⨅ t, event (w t) (mdTest A k a.val t)) ≠ ⊥ := by
  let valid (t : ℕ × Finset A) (b m : ℕ) :=
    t.1 ≤ m ∧ m < b ∧ ∀ a ∈ t.2, m ∉ a.val
  let u (t : ℕ × Finset A) (b : ℕ) := pᶜ ⊔ event y (valid t b)
  have total (t) : (⨆ b, u t b) = ⊤ := by
    by_contra e
    let z := (⨆ b, u t b)ᶜ
    have nz : z ≠ ⊥ := by simpa [z] using e
    have zp : z ≤ p :=
      (compl_le_compl (show pᶜ ≤ ⨆ b, u t b from le_iSup_of_le 0 le_sup_left)).trans_eq (compl_compl _)
    obtain ⟨q,l,nq,k,kn,avoid⟩ := finite_avoid nz (fun a => zp.trans (h a)) t.2 t.1
    obtain ⟨m,pos,mk⟩ := infinite_tail_point (hy.possiblePoints nq) k
    have ok : valid t (m+1) m := by
      refine ⟨kn.trans mk,Nat.lt_succ_self _,fun a ha ma => ?_⟩
      exact pos (bot_unique ((inf_le_inf_right _ (avoid _ mk a ha ma)).trans compl_inf_eq_bot.le))
    have le : y m ≤ ⨆ b, u t b := le_iSup_of_le (m+1)
      (le_sup_of_le_right (le_iSup_of_le m (le_iSup_of_le ok le_rfl)))
    exact pos (bot_unique ((inf_le_inf l le).trans compl_inf_eq_bot.le))
  choose w l allw dis using fun t => refine_cover _ (total t)
  have hw : PartitionName w := ⟨allw,dis⟩
  refine ⟨w,hw,fun a => ?_⟩
  obtain ⟨k,nz⟩ := compatible_piece (v := fun k => ⨅ m ≥ k, ⨅ _ : m ∈ a.val, (y m)ᶜ)
    hp (h a)
  let q := p ⊓ ⨅ m ≥ k, ⨅ _ : m ∈ a.val, (y m)ᶜ
  have test : q ≤ (⨆ k, ⨅ t, event (w t) (mdTest A k a.val t)) := by
    refine le_iSup_of_le k (le_iInf fun t => ?_)
    calc
      q = q ⊓ (⨆ b, w t b) := by rw [hw.1,inf_top_eq]
      _ ≤ _ := by
        rw [inf_iSup_eq]
        refine iSup_le fun b => ?_
        by_cases pos : q ⊓ w t b = ⊥
        · exact pos.le.trans bot_le
        refine le_iSup_of_le b (le_iSup_of_le (show mdTest A k a.val t b from fun kn => ?_)
          inf_le_right)
        have le : q ⊓ w t b ≤ q ⊓ event y (valid t b) := by
          refine (inf_le_inf_left _ (l t b)).trans ?_
          unfold u
          rw [inf_sup_left]
          exact sup_le (le_trans (inf_le_inf_right _ (show q ≤ p from inf_le_left))
            (inf_compl_eq_bot.le.trans bot_le)) le_rfl
        have ne : q ⊓ event y (valid t b) ≠ ⊥ := fun e => pos (bot_unique (le.trans_eq e))
        unfold event at ne
        obtain ⟨m,hm⟩ := positive_inf_join ne
        obtain ⟨ok,hit⟩ := positive_inf_join hm
        refine ⟨m,ok.1,ok.2.1,ok.2.2,fun ma => hit (bot_unique ?_)⟩
        have neg : q ≤ (y m)ᶜ := inf_le_right.trans ((iInf_le _ m).trans
          ((iInf_le _ (kn.trans ok.1)).trans (iInf_le _ ma)))
        exact (inf_le_inf_right _ neg).trans compl_inf_eq_bot.le
  exact fun e => nz (bot_unique (test.trans_eq e))

variable {Q : Type} [Preorder Q] {θ : Cardinal.{0}}

theorem FrechetKnaster.strong_md (reg : θ.IsRegular) (unc : ℵ₀ < θ)
    (h : FrechetKnaster θ Q) (s : StrongMd θ A)
    {w : ℕ × Finset A → ℕ → Completion Q} (hw : PartitionName w) :
    #{a : A | testValue (mdTest A) w a.val ≠ ⊥} < θ :=
  FrechetKnaster.strong_test reg unc h mdTest_mono s.2 hw

theorem FrechetKnaster.preserves_md (reg : θ.IsRegular) (unc : ℵ₀ < θ)
    (h : FrechetKnaster θ Q) (s : StrongMd θ A)
    {v : ℕ → Completion Q} (hv : InfiniteName v) :
    (⨅ a : A, finiteOn v a.val) = ⊥ := by
  by_contra nz
  obtain ⟨w,hw,hit⟩ := response_name hv nz (fun a : A => iInf_le _ a)
  have bound := FrechetKnaster.strong_md reg unc h s hw
  have sub : (univ : Set A) ⊆ {a : A | testValue (mdTest A) w a.val ≠ ⊥} := fun a _ => hit a
  exact bound.not_ge (s.2.1.trans ((mk_univ (α := A)).ge.trans (mk_le_mk_of_subset sub)))


end InfinitaryCombinatorics.Forcing
