import InfinitaryCombinatorics.Forcing.MadLower
import InfinitaryCombinatorics.Forcing.IndependentExtension
import InfinitaryCombinatorics.MAD.Bookkeeping

/-! Extend a small AD sequence and simultaneously meet a scheduled
name wherever it is infinite and orthogonal to all earlier members. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace MadConstruction
variable {B : Type} [CompleteBooleanAlgebra B] {J : Type} {κ : Cardinal}

theorem extend (bound : BoundingValue PartitionName PartitionName (leStar (B := B)) κ)
    (inf : Infinite J) (small : #J < κ) (f : J → ℕ → B) (s : ℕ → B) :
    ∃ w, ADNames f → InfiniteName w ∧ (∀ j, infiniteValue (w ⊓ f j) = ⊥) ∧
      infiniteValue s ⊓ (⨅ j, (infiniteValue (s ⊓ f j))ᶜ) ≤ infiniteValue (s ⊓ w) := by
  classical
  by_cases ok : ADNames f
  · obtain ⟨t,ht,miss⟩ := ok.escape_of_bounding bound inf small
    let p := infiniteValue s ⊓ (⨅ j, (infiniteValue (s ⊓ f j))ᶜ)
    let w n := (p ⊓ s n) ⊔ (pᶜ ⊓ t n)
    have left : p ≤ infiniteValue (s ⊓ w) :=
      Independent.local_infinite (a := s) inf_le_left (fun n =>
        le_inf inf_le_right le_sup_left)
    have right : pᶜ ≤ infiniteValue w :=
      Independent.local_infinite (le_top.trans (infiniteValue_iff.mpr ht).ge)
        (fun _ => le_sup_right)
    refine ⟨w,fun _ => ⟨infiniteValue_iff.mp (top_unique (sup_compl_eq_top.symm.le.trans
      (sup_le (left.trans (infiniteValue_mono inf_le_right)) right))),fun j => ?_,left⟩⟩
    let u n := p ⊓ (s n ⊓ f j n)
    have l : infiniteValue u ≤ p := (iInf_le _ 0).trans
      (iSup_le fun _ => iSup_le fun _ => inf_le_left)
    have fin : infiniteValue u = ⊥ := bot_unique ((le_inf
      (infiniteValue_mono (v := u) (w := s ⊓ f j) (fun _ => inf_le_right))
      (l.trans (inf_le_right.trans (iInf_le _ j)))).trans inf_compl_eq_bot.le)
    have sub : w ⊓ f j ≤ fun n => u n ⊔ (t ⊓ f j) n := by
      intro n
      change ((p ⊓ s n) ⊔ (pᶜ ⊓ t n)) ⊓ f j n ≤
        (p ⊓ (s n ⊓ f j n)) ⊔ (t n ⊓ f j n)
      rw [inf_sup_right]
      exact sup_le ((inf_assoc p (s n) (f j n)).le.trans le_sup_left)
        ((inf_le_inf_right (f j n) (show pᶜ ⊓ t n ≤ t n from inf_le_right)).trans le_sup_right)
    exact bot_unique ((infiniteValue_mono sub).trans ((infiniteValue_union u (t ⊓ f j)).le.trans
      (by rw [fin,miss j,bot_sup_eq])))
  exact ⟨s,fun h => (ok h).elim⟩

section Stages
variable {U L : Type} [LinearOrder L] (seed : U → ℕ → B) (f : L → ℕ → B)

def earlier (i : L) := Sum.elim seed (fun j : Iio i => f j.val)

/-- The hypothesis only mentions stages already built. -/
theorem assemble (initial : ADNames seed) (ok : ∀ i, InfiniteName (f i) ∧
    ∀ j, infiniteValue (f i ⊓ earlier seed f i j) = ⊥) :
    ADNames (Sum.elim seed f) := by
  constructor
  · rintro (u|i)
    · exact initial.1 u
    exact (ok i).1
  rintro (u|i) (v|j) ne
  · exact initial.2 u v (fun e => ne (congrArg Sum.inl e))
  · rw [inf_comm]
    exact (ok j).2 (Sum.inl u)
  · exact (ok i).2 (Sum.inl v)
  rcases lt_or_gt_of_ne (show i ≠ j from fun e => ne (congrArg Sum.inr e)) with lt | gt
  · rw [inf_comm]
    exact (ok j).2 (Sum.inr ⟨i,lt⟩)
  exact (ok i).2 (Sum.inr ⟨j,gt⟩)

end Stages
end MadConstruction

end InfinitaryCombinatorics.Forcing
