import InfinitaryCombinatorics.Forcing.GoodLimit

/-! Successor step. A small family P of extra conditions suffices when
the meets of P with the old algebra are dense. Neither algebra needs
to have small density. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {A B X : Type u} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
  {θ : Cardinal.{u}} {D : ℕ → Type u} {T : ℕ → X → ∀ n, D n → Prop}
  {e : CompleteLatticeHom A B} {v : ∀ n, D n → B}

def DenseOver (e : CompleteLatticeHom A B) (P : Set B) : Prop :=
  ∀ b, b ≠ ⊥ → ∃ p ∈ P, ∃ a, e a ⊓ p ≠ ⊥ ∧ e a ⊓ p ≤ b

/-- A row is approximated below p. Outside the projection of p
any alternative can be used to complete the partition. -/
theorem PartitionName.below [Nontrivial B] (hv : PartitionName v)
    {e : CompleteLatticeHom A B} (p : B) :
    ∃ w : ∀ n, D n → A, PartitionName w ∧
      ∀ n a, project e p ⊓ w n a ≤ project e (p ⊓ v n a) := by
  let u (n : ℕ) (a : D n) := (project e p)ᶜ ⊔ project e (p ⊓ v n a)
  have total (n) : (⨆ a, u n a) = ⊤ := by
    obtain ⟨i,_⟩ := hv.possible (p := ⊤) top_ne_bot n
    have l : project e p ≤ ⨆ a, u n a := by
      apply (project_le e).mpr
      have h : p = ⨆ a, p ⊓ v n a := by rw [← inf_iSup_eq,hv.1,inf_top_eq]
      rw [map_iSup]
      exact h.le.trans (iSup_mono fun a =>
        (le_map_project e _).trans (OrderHomClass.mono e le_sup_right))
    exact top_unique (sup_compl_eq_top.symm.le.trans
      (sup_le l (le_iSup_of_le i le_sup_left)))
  choose w l hw anti using fun n => refine_cover _ (total n)
  refine ⟨w,⟨hw,anti⟩,fun n a => (inf_le_inf_left _ (l n a)).trans ?_⟩
  simp [u,inf_sup_left]

theorem RowsGood.successor [Nontrivial B] (reg : θ.IsRegular)
    (good : RowsGood T θ A) {P : Set B} (dense : DenseOver e P)
    (small : #P < θ) : RowsGood T θ B := by
  intro v hv
  choose w hw l using fun p : P => hv.below (e := e) p.val
  choose H ne size esc using fun p => good _ (hw p)
  obtain ⟨p,hp,_⟩ := dense _ top_ne_bot
  refine ⟨⋃ p, H p,(ne ⟨p,hp⟩).mono (subset_iUnion _ _),
    (card_iUnion_lt_iff_forall_of_isRegular reg small).mpr size,fun x hx => ?_⟩
  refine iSup_eq_bot.mpr (fun k => ?_)
  by_contra pos
  obtain ⟨b,hb,a,nz,hit⟩ := dense _ pos
  let t : P := ⟨b,hb⟩
  have test : a ⊓ project e b ≤ rowsValue T (w t) x := by
    refine le_iSup_of_le k (le_iInf fun n => ?_)
    let q := a ⊓ project e b
    have u : q ≤ ⨆ i, w t n i := le_top.trans ((hw t).1 n).ge
    calc
      q = q ⊓ (⨆ i, w t n i) := (inf_eq_left.mpr u).symm
      _ ≤ _ := by
        rw [inf_iSup_eq]
        refine iSup_le fun i => ?_
        by_cases z : q ⊓ w t n i = ⊥
        · exact z.le.trans bot_le
        have possible : (e a ⊓ b) ⊓ v n i ≠ ⊥ := by
          intro h
          rw [inf_assoc] at h
          apply z
          unfold q
          rw [inf_assoc]
          exact bot_unique ((inf_le_inf_left a (l t n i)).trans_eq
            ((project_inf_eq_bot e).mpr h))
        exact le_iSup_of_le i (le_iSup_of_le (event_of_compatible hv possible
          (hit.trans (iInf_le _ n))) inf_le_right)
  exact nz ((project_inf_eq_bot e).mp (bot_unique (test.trans_eq
    (esc t x (fun y hy => hx y (mem_iUnion_of_mem t hy))))))


end InfinitaryCombinatorics.Forcing
