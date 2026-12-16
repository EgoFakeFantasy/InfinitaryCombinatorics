import InfinitaryCombinatorics.Forcing.OrderProjection
import InfinitaryCombinatorics.Forcing.PrefixNames
import InfinitaryCombinatorics.Forcing.RelativeGood

/-! Reading a response at a successor stage. The projection transports
the excluded digits from the first forcing into the two-step algebra. -/
namespace InfinitaryCombinatorics.Forcing.PrefixNames
open Invariants Invariants.Relational

variable {P Q : Type} [Preorder P] [Preorder Q] {π : Q → P}
    {D E : ℕ → Type} {len : Q → ℕ} {digit : ∀ p n, n < len p → E n}

theorem relative_tail (proj : IsProjection π) (ext : EndExtends len digit)
    (dense : ∀ p n, ∃ q ≤ p, n < len q)
    (R : ∀ n, D n → E n → Prop) (v : ∀ n, D n → Completion P)
    (force : ∀ p, ∃ q ≤ p, ∃ k, ∀ r ≤ q, ∀ n ≥ k, ∀ h : n < len r,
      ∀ a, ¬ R n a (digit r n h) → cone (π r) ≤ (v n a)ᶜ) :
    tailValue R (liftName proj.embed v) (generic len digit) = ⊤ := by
  have part := partition _ _ ext dense
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  intro p _
  apply cone_le.mp
  refine cone_le_iSup_iff.mpr fun s _ => ?_
  obtain ⟨q,l,k,h⟩ := force s
  refine ⟨q,l,k,le_iInf fun n => le_iInf fun hn => le_iInf fun a =>
    le_iInf fun b => le_iInf fun bad => cone_le_of_dense fun r u => ?_⟩
  obtain ⟨t,tr,ht⟩ := dense r n
  refine ⟨t,tr,?_⟩
  by_cases eq : digit t n ht = b
  · subst b
    have m := (proj.cone_embed (q := t)).mpr (h t (tr.trans u) n hn ht a bad)
    rw [map_compl'] at m
    exact m.trans (compl_le_compl inf_le_left)
  have m : cone t ≤ (generic len digit n b)ᶜ :=
    le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (bot_unique
      ((inf_le_inf_right _ (decides len digit ht)).trans_eq (part.2 _ _ _ eq))))
  exact m.trans (compl_le_compl inf_le_right)

end InfinitaryCombinatorics.Forcing.PrefixNames
