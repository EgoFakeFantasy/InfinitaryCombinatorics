import InfinitaryCombinatorics.Forcing.Completion

/-! Countable reading in a ccc Boolean completion. Each individual truth
value is the join of cones of a countable ground antichain. -/

namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {P : Type u} [Preorder P]

theorem CCC.read (cc : CCC P) (b : Completion P) :
    ∃ A : Set P, A.Countable ∧ A.Pairwise (fun p q => ¬ Compatible p q) ∧
      (∀ p ∈ A, cone p ≤ b) ∧ b = ⨆ p ∈ A, cone p := by
  classical
  let W : Set (Set P) := {A | (∀ p ∈ A, cone p ≤ b) ∧
    A.Pairwise (fun p q => ¬ Compatible p q)}
  have chain : ∀ s ⊆ W, IsChain (· ⊆ ·) s → ∃ T ∈ W, ∀ A ∈ s, A ⊆ T := by
    intro s sub h
    refine ⟨⋃₀ s,⟨?_,?_⟩,fun _ ha => subset_sUnion_of_mem ha⟩
    · rintro p ⟨A,ha,hp⟩
      exact (sub ha).1 _ hp
    · rintro p ⟨A,ha,hp⟩ q ⟨D,hd,hq⟩ ne
      rcases h.total ha hd with ad | da
      · exact (sub hd).2 (ad hp) hq ne
      · exact (sub ha).2 hp (da hq) ne
  obtain ⟨A,hA⟩ := zorn_subset W chain
  obtain ⟨sub,anti⟩ := hA.prop
  refine ⟨A,cc _ anti,anti,sub,le_antisymm ?_ (iSup_le fun p => iSup_le (sub p))⟩
  let a := ⨆ p ∈ A, cone p
  have zero : b ⊓ aᶜ = ⊥ := by
    refine cone_dense.detect ?_
    rintro _ ⟨p,rfl⟩ l
    have out (q) (hq : q ∈ A) : ¬ Compatible p q := by
      intro cmp
      have qa : cone q ≤ a := le_iSup_of_le q (le_iSup_of_le hq le_rfl)
      exact cone_compat.mpr cmp (bot_unique
        ((inf_le_inf (l.trans inf_le_right) qa).trans (by simp)))
    have mem : insert p A ∈ W := by
      constructor
      · rintro q (rfl|hq)
        · exact l.trans inf_le_left
        · exact sub q hq
      · rintro q (rfl|hq) t (rfl|ht) ne
        · exact (ne rfl).elim
        · exact out t ht
        · exact fun ⟨r,rq,rt⟩ => out q hq ⟨r,rt,rq⟩
        · exact anti hq ht ne
    have hp := hA.le_of_ge mem (subset_insert _ _) (mem_insert _ _)
    exact out p hp ⟨p,le_rfl,le_rfl⟩
  have eq := sup_inf_inf_compl (x := b) (y := a)
  exact eq.symm.le.trans (sup_le inf_le_right (zero.le.trans bot_le))

theorem positive_inf_join {B : Type*} [CompleteBooleanAlgebra B] {J : Sort*}
    {p : B} {v : J → B} (h : p ⊓ (⨆ j, v j) ≠ ⊥) : ∃ j, p ⊓ v j ≠ ⊥ := by
  rw [inf_iSup_eq] at h
  exact positive_join h

/-- A countable list of truth values has a common countable reading set. -/
theorem CCC.read_countable {J : Type*} [Countable J] (cc : CCC P) (v : J → Completion P) :
    ∃ D : Set P, D.Countable ∧
      ∀ j p, cone p ⊓ v j ≠ ⊥ → ∃ q ∈ D, cone q ≤ v j ∧ Compatible p q := by
  choose A count _ sub eq using fun j => cc.read (v j)
  refine ⟨⋃ j, A j,countable_iUnion count,fun j p hp => ?_⟩
  rw [eq j] at hp
  obtain ⟨q,hq⟩ := positive_inf_join hp
  obtain ⟨a,pos⟩ := positive_inf_join hq
  exact ⟨q,mem_iUnion.mpr ⟨j,a⟩,sub j q a,cone_compat.mp pos⟩

end InfinitaryCombinatorics.Forcing
