import InfinitaryCombinatorics.Forcing.Names
import InfinitaryCombinatorics.Invariants.SplitSystem

/-! Preservation of simultaneous splitting for forcings with a countable
dense basis. The test set below p consists of all integers that p has
not ruled out, independently of the proposed ground splitter. -/

namespace InfinitaryCombinatorics.Invariants
open Relational Set Cardinal

theorem omegaSplitting_iff_escapes {S : Set (Set ℕ)} :
    OmegaSplitting S ↔ Escapes (Dual SplitReal) ℵ₁ S := by
  constructor
  · intro h D small
    by_cases ne : D.Nonempty
    · obtain ⟨f,hf⟩ := (le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp small)).exists_eq_range ne
      obtain ⟨s,hs,split⟩ := h (fun n => (f n).val) (fun n => (f n).property)
      refine ⟨s,hs,fun a ha n => ?_⟩
      rw [hf] at ha
      obtain ⟨i,rfl⟩ := ha
      exact n (split i)
    obtain ⟨s,hs,_⟩ := h.splitting univ infinite_univ
    exact ⟨s,hs,fun a ha => False.elim (ne ⟨a,ha⟩)⟩
  intro h A inf
  let f : ℕ → InfiniteReal := fun n => ⟨A n,inf n⟩
  obtain ⟨s,hs,esc⟩ := h (range f) (mk_range_le.trans_lt (mk_nat.trans_lt aleph0_lt_aleph_one))
  exact ⟨s,hs,fun n => not_not.mp (esc (f n) (mem_range_self n))⟩

end InfinitaryCombinatorics.Invariants

namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {B : Type} [CompleteBooleanAlgebra B] {P : Set B}
  {v : ℕ → B} {θ : Cardinal}

/-- Boolean truth of infinitude is one. -/
def InfiniteName (v : ℕ → B) := ∀ k : ℕ, (⨆ n ≥ k, v n) = ⊤

noncomputable def finiteOn (v : ℕ → B) (s : Set ℕ) : B :=
  ⨆ k : ℕ, ⨅ n ≥ k, ⨅ _ : n ∈ s, (v n)ᶜ

noncomputable def unsplitValue (v : ℕ → B) (s : Set ℕ) : B :=
  finiteOn v s ⊔ finiteOn v sᶜ

def possiblePoints (v : ℕ → B) (p : B) := {n | p ⊓ v n ≠ ⊥}

theorem InfiniteName.possiblePoints {p : B} (hv : InfiniteName v) (hp : p ≠ ⊥) :
    (possiblePoints v p).Infinite := by
  intro fin
  obtain ⟨k,hk⟩ := fin.bddAbove
  obtain ⟨n,hn⟩ := compatible_piece (v := fun n => ⨆ _ : n ≥ k+1, v n) hp
    (by rw [hv]; exact le_top)
  rw [inf_iSup_eq] at hn
  obtain ⟨l,pos⟩ := positive_join hn
  exact (Nat.not_succ_le_self k) (l.trans (hk pos))

theorem DenseBasis.finiteOn_eq_bot (d : DenseBasis P) (s : Set ℕ)
    (freq : ∀ p ∈ P, (possiblePoints v p ∩ s).Infinite) : finiteOn v s = ⊥ := by
  refine iSup_eq_bot.mpr fun k => d.detect (fun p hp h => ?_)
  obtain ⟨n,⟨pos,ns⟩,kn⟩ := infinite_tail_point (freq p hp) k
  have l : p ≤ (v n)ᶜ := h.trans ((iInf_le _ n).trans ((iInf_le _ kn).trans (iInf_le _ ns)))
  exact pos (bot_unique ((inf_le_inf_right _ l).trans (by simp)))

theorem DenseBasis.good_unsplit [Nontrivial B] (d : DenseBasis P) (small : #P < θ)
    (hv : InfiniteName v) : GoodAt (Dual SplitReal) θ (unsplitValue v) := by
  let f : P → InfiniteReal := fun p => ⟨_,hv.possiblePoints (d.1 _ p.property)⟩
  haveI : Nonempty P := d.inhabited.to_subtype
  refine ⟨range f,range_nonempty _,mk_range_le.trans_lt small,fun s h => ?_⟩
  have split (p : B) (hp : p ∈ P) : R0.Splits s (possiblePoints v p) :=
    not_not.mp (h _ (mem_range_self (f := f) ⟨p,hp⟩))
  rw [unsplitValue,d.finiteOn_eq_bot (v := v) s (fun p hp => (split p hp).1),
    d.finiteOn_eq_bot (v := v) sᶜ (fun p hp => (split p hp).2),sup_bot_eq]

/-- One ground splitter works simultaneously for all names in the list. -/
theorem DenseBasis.preserves_omegaSplitting [Nontrivial B] (d : DenseBasis P)
    (small : P.Countable) {S : Set (Set ℕ)} (hs : OmegaSplitting S)
    (w : ℕ → ℕ → B) (hw : ∀ i, InfiniteName (w i)) :
    ∃ s ∈ S, ∀ i, unsplitValue (w i) s = ⊥ := by
  have good : Good (Dual SplitReal) ℵ₁ (fun i => unsplitValue (w i)) :=
    fun i => d.good_unsplit (lt_aleph_one_iff.mpr (le_aleph0_iff_set_countable.mpr small)) (hw i)
  obtain ⟨s,hm,h⟩ := good.escapes isRegular_aleph_one (omegaSplitting_iff_escapes.mp hs)
    (mk_nat.trans_lt aleph0_lt_aleph_one) id
  exact ⟨s,hm,iSup_eq_bot.mp h⟩

end InfinitaryCombinatorics.Forcing
