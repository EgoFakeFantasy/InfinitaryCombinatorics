import Formalizations.CHBracket.CollapseStep
import Formalizations.CHBracket.ClopenValue
import Formalizations.CHBracket.HalfReading

/-!
# The Boolean name attached to the last collapse map

Every assigned slot has a clopen value on the address space at the
intermediate cut. The assertion about a value can be checked on
every branch, including after passing to a stronger Sacks condition.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}
  {H : Type} [Preorder H] {Y : Type}
open Plan

namespace Half
variable {i : Λ} {p q : Plan D t} {a b : Half D i t}

variable (lt : (i : WithTop Λ) < t)

def costs (i : Λ) (p : Plan D t) (ν : OmegaOne) (d : D i) (x : A Λ) := p.pay i ν x = d

include lt in
theorem costs_early (p : Plan D t) (ν : OmegaOne) (d : D i) :
    EarlyAt t (costs i p ν d) :=
  fun _ _ h => congrArg (· = d) (p.early _ _ _ _ (h.same lt))

theorem costs_flat (p : Plan D t) (ν : OmegaOne) (d : D i) : Flat (costs i p ν d) :=
  fun x => (p.flat i ν x).mono fun _ e => congrArg (· = d) e

def quotePay (p : Plan D t) (ν : OmegaOne) (d : D i) : Completion (Half D i t) :=
  if ν ∈ slotSet i p then (segment D lt).enc (erase i p) (costs i p ν d) else ⊥

def collapseName (p : Plan D t) : CollapseStep (Half D i t) OmegaOne (D i) where
  base := erase i p
  value := quotePay lt p
  below := by
    intro ν d
    unfold quotePay
    split
    · exact (segment D lt).enc_le _ _
    · exact bot_le
  unique := by
    intro ν d e ne
    unfold quotePay
    split
    · exact (segment D lt).enc_anti _ (fun _ u v => ne (Eq.trans (Eq.symm u) v))
    · exact inf_bot_eq _
  countable := small_ground (slots_small i p) (fun _ h _ => ite_eq_right h)

theorem read_quote (l : a ≤ erase i p) (x : A Λ) (ν : OmegaOne) (d : D i) :
    (segment D lt).At a x (quotePay lt p ν d) ↔
    ν ∈ slotSet i p ∧ p.pay i ν ((segment D lt).back l x) = d := by
  by_cases h : ν ∈ slotSet i p
  · rw [quotePay,ite_eq_left h,and_iff_right h]
    exact (segment D lt).enc_restrict l (costs_early lt _ _ _) (costs_flat _ _ _) x
  rw [quotePay,ite_eq_right h]
  exact ⟨fun u => (u.pos rfl).elim,fun v => (h v.1).elim⟩

theorem reject_quote (l : a ≤ erase i p) (x : A Λ) (ν : OmegaOne) (d : D i)
    (ne : p.pay i ν ((segment D lt).back l x) ≠ d) :
    (segment D lt).At a x (quotePay lt p ν d)ᶜ := by
  unfold quotePay
  split
  · exact ((segment D lt).enc_false (costs_early lt p ν d) (costs_flat _ _ _) _ ne).down (l := l)
  rw [compl_bot]
  exact (segment D lt).at_of_le le_top _

end Half

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
