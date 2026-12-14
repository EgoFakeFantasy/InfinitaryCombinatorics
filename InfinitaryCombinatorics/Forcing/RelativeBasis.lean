import InfinitaryCombinatorics.Forcing.RelativeGood

/-! A small relative dense family implies goodness over the previous
algebra, without assuming that either algebra has small density. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {A B : Type} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
  {D E : ℕ → Type} {R : ∀ n, D n → E n → Prop}
  {θ : Cardinal} {e : CompleteLatticeHom A B}

theorem pull_clause {p : B} {a : A} {v : ∀ n, E n → B}
    {w : ∀ n, E n → A} (l : ∀ n b, project e p ⊓ w n b ≤ project e (p ⊓ v n b))
    (x : ∀ n, D n → A) {k : ℕ} (hit : e a ⊓ p ≤
      ⨅ n ≥ k, ⨅ i, ⨅ j, ⨅ _ : ¬ R n i j, (e (x n i) ⊓ v n j)ᶜ) :
    a ⊓ project e p ≤ tailValue R x w := by
  refine le_iSup_of_le k (le_iInf fun n => le_iInf fun hn => le_iInf fun i =>
    le_iInf fun j => le_iInf fun bad => ?_)
  have fail : e a ⊓ p ≤ (e (x n i) ⊓ v n j)ᶜ :=
    hit.trans ((iInf_le _ n).trans ((iInf_le _ hn).trans ((iInf_le _ i).trans
      ((iInf_le _ j).trans (iInf_le _ bad)))))
  have zero : e (a ⊓ x n i) ⊓ (p ⊓ v n j) = ⊥ := by
    rw [map_inf,inf_inf_inf_comm]
    exact (le_compl_iff_disjoint_right.mp fail).eq_bot
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff.mpr
  rw [inf_inf_inf_comm]
  exact bot_unique ((inf_le_inf_left _ (l n j)).trans_eq ((project_inf_eq_bot e).mpr zero))

theorem DenseOver.relative_good [Nontrivial B] {P : Set B} (basis : DenseOver e P)
    (small : #P < θ) (R : ∀ n, D n → E n → Prop) : RelativeGood R θ e := by
  intro v hv
  choose w hw l using fun p : P => hv.below (e := e) p.val
  obtain ⟨p,hp,_⟩ := basis _ top_ne_bot
  haveI : Nonempty P := ⟨⟨p,hp⟩⟩
  refine ⟨range w,range_nonempty _,mk_range_le.trans_lt small,
    forall_mem_range.mpr hw,fun x _ => ?_⟩
  let z := ⨆ y ∈ range w, tailValue R x y
  refine iSup_le fun k => ?_
  change _ ≤ e z
  rw [← compl_compl (e z),le_compl_iff_disjoint_right,disjoint_iff]
  by_contra nonzero
  obtain ⟨b,hb,a,nz,hit⟩ := basis _ nonzero
  let t : P := ⟨b,hb⟩
  have u : a ⊓ project e b ≤ z := (pull_clause (R := R) (k := k) (l t) x
    (hit.trans inf_le_left)).trans (le_iSup_of_le (w t) (le_iSup_of_le (mem_range_self t) le_rfl))
  have le : e a ⊓ b ≤ e z := by
    refine le_trans ?_ (OrderHomClass.mono e u)
    rw [map_inf]
    exact inf_le_inf_left _ (le_map_project e b)
  exact nz (bot_unique ((le_inf le (hit.trans inf_le_right)).trans inf_compl_eq_bot.le))


end InfinitaryCombinatorics.Forcing
