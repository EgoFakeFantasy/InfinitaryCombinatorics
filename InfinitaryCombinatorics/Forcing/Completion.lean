import InfinitaryCombinatorics.Forcing.ChainCondition
import Mathlib.Order.Heyting.Regular
import Mathlib.Order.UpperLower.Principal
import Mathlib.Order.UpperLower.CompleteLattice

/-! The Boolean completion of a forcing preorder. Conditions need not
be separative. Double pseudocomplementation may identify them, but it
preserves and reflects compatibility. -/

namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

open Heyting

abbrev Completion (P : Type u) [Preorder P] := Regular (LowerSet P)

variable {P : Type u} [Preorder P]

noncomputable scoped instance completionBoolean : CompleteBooleanAlgebra (Completion P) :=
  { (inferInstance : BooleanAlgebra (Regular (LowerSet P))),
    (Regular.gi (α := LowerSet P)).liftCompleteLattice with }

noncomputable def cone (p : P) : Completion P := Regular.toRegular (LowerSet.Iic p)

theorem cone_le {p : P} {b : Completion P} : cone p ≤ b ↔ p ∈ b.val :=
  Regular.gi.gc _ _ |>.trans LowerSet.Iic_le

theorem cone_pos (p : P) : cone p ≠ ⊥ := by
  intro n
  have h : p ∈ (⊥ : Completion P).val := cone_le.mp n.le
  exact (show p ∈ (∅ : Set P) from h)

theorem cone_mono : Monotone (cone (P := P)) := by
  intro p q pq
  exact Regular.toRegular.monotone (show LowerSet.Iic p ≤ LowerSet.Iic q from
    fun _ hp => le_trans hp pq)

theorem cone_dense : DenseBasis (range (cone (P := P))) := by
  refine ⟨forall_mem_range.mpr cone_pos,fun b hb => ?_⟩
  have ne : b.val ≠ ⊥ := fun e => hb (Regular.coe_injective e)
  obtain ⟨p,hp⟩ := LowerSet.coe_nonempty.mpr ne
  exact ⟨_,mem_range_self p,cone_le.mpr hp⟩

instance completionNontrivial [Nonempty P] : Nontrivial (Completion P) := by
  obtain ⟨p⟩ := ‹Nonempty P›
  exact ⟨_,_,cone_pos p⟩

theorem cone_compat {p q : P} : cone p ⊓ cone q ≠ ⊥ ↔ Compatible p q := by
  constructor
  · intro n
    have pos : (LowerSet.Iic p ⊓ LowerSet.Iic q : LowerSet P) ≠ ⊥ := by
      intro e
      apply n
      apply Regular.coe_injective
      change (LowerSet.Iic p)ᶜᶜ ⊓ (LowerSet.Iic q)ᶜᶜ = (⊥ : LowerSet P)
      rw [← compl_compl_inf_distrib,e,compl_bot,compl_top]
    obtain ⟨r,h⟩ := LowerSet.coe_nonempty.mpr pos
    exact ⟨r,h⟩
  · rintro ⟨r,rp,rq⟩ e
    exact cone_pos r (bot_unique ((le_inf (cone_mono rp) (cone_mono rq)).trans_eq e))

theorem CCC.completion (h : CCC P) : ChainCondition ℵ₁ (Completion P) :=
  h.transfer cone_mono cone_dense

/-- Local forcing criterion for a join. The condition r may depend on q. -/
theorem cone_le_iSup_iff {J : Type*} {p : P} {v : J → Completion P} :
    cone p ≤ ⨆ j, v j ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ j, cone r ≤ v j := by
  constructor
  · intro l q qp
    obtain ⟨j,hj⟩ := compatible_piece (v := v) (cone_pos q) ((cone_mono qp).trans l)
    obtain ⟨_,⟨s,rfl⟩,hs⟩ := cone_dense.2 _ hj
    have comp : Compatible s q := cone_compat.mp (by
      exact fun e => cone_pos s (bot_unique ((le_inf le_rfl (hs.trans inf_le_left)).trans_eq e)))
    obtain ⟨r,rs,rq⟩ := comp
    exact ⟨r,rq,j,(cone_mono rs).trans (hs.trans inf_le_right)⟩
  intro d
  by_contra n
  have pos : cone p ⊓ (⨆ j, v j)ᶜ ≠ ⊥ := by
    intro h
    apply n
    have u := sup_inf_inf_compl (x := cone p) (y := ⨆ j, v j)
    exact u.symm.le.trans (sup_le inf_le_right (h.le.trans bot_le))
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := cone_dense.2 _ pos
  obtain ⟨q,qs,qp⟩ := (cone_compat (p := s) (q := p)).mp (by
    exact fun e => cone_pos s (bot_unique ((le_inf le_rfl (hs.trans inf_le_left)).trans_eq e)))
  obtain ⟨r,rq,j,rj⟩ := d q qp
  have neg := (cone_mono (rq.trans qs)).trans (hs.trans inf_le_right)
  exact cone_pos r (bot_unique ((le_inf (rj.trans (le_iSup v j)) neg).trans (inf_compl_eq_bot).le))

end InfinitaryCombinatorics.Forcing
