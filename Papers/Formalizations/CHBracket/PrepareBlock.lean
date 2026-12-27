import Formalizations.CHBracket.HistoryFusion

/-!
# Choosing the next guarded blocks on the whole ground event

If the past is empty, use the prescribed dense target directly.
Otherwise, after fusion, strengthen the ground parameter to enter a
previous block and inherit the target.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {Γ : Type} [LinearOrder Γ] {D : Λ → Type} [∀ i, Inhabited (D i)]
  {E : Γ → Type} [∀ i, Inhabited (E i)] {s t u : WithTop Γ}

open Schedule Plan
variable {goal η : OmegaOne}

namespace HistoryBlock
open Family
variable {a : Full D}

variable {p q r : Family D E ⊤} {H : Past η (Mix a E)}

abbrev Draft (a : Full D) (E : Γ → Type) [∀ i, Inhabited (E i)] :=
  Block a (fun t : Family D E ⊤ × Guard Γ => t.1.base)

def Ready (goal : OmegaOne) (H : Past η (Mix a E)) (S : Family D E ⊤ → Prop)
    (W : Draft a E) :=
  ∀ t ∈ W.parts, S t.1 ∧ StageOK goal H t.1 False ∧ Guarded goal H t.1 t.2

theorem prepare [WellFoundedLT Λ] [OrderBot Λ] [WellFoundedLT Γ]
    (le : η ≤ goal) (h : Legal goal H)
    {S : Family D E ⊤ → Prop} (down : ∀ q r, r ≤ q → S q → S r)
    {R : Restriction E} (bounds : EarlierWithin R H)
    (dense : ∀ b ≤ a, ∃ q, q.base ≤ b ∧ S q ∧ Within R q)
    (old : ∀ j, ∀ q ∈ (H j).parts, S q) :
    ∃ W, Ready goal H S W ∧ ∀ t ∈ W.parts, Within R t.1 ∧ ∀ i ∈ t.2.1, i ∈ R.support := by
  have pre (b) (l : b ≤ a) : ∃ q, q.base ≤ b ∧ S q ∧ Within R q ∧ StageOK goal H q False := by
    by_cases earlier : Nonempty (Iio η)
    · obtain ⟨r,u,bound,k⟩ := fuse le h l
      let j := Classical.arbitrary (Iio η)
      obtain ⟨d,e,t,m,f⟩ := (H j).cover r.base (u.trans l)
      exact ⟨r.rebase e,e.trans u,down _ _ ((k.before j).restrict m f e) (old j t m),
        (bound R bounds).rebase e,k.rebase e⟩
    obtain ⟨q,u,t,d⟩ := dense b l
    exact ⟨q,u,t,d,fun i => (earlier ⟨i⟩).elim,fun i => (earlier ⟨i⟩).elim⟩
  have build := Block.build (a := a)
    (b := fun t : Family D E ⊤ × Guard Γ => t.1.base)
    (P := fun t => (S t.1 ∧ StageOK goal H t.1 False ∧ Guarded goal H t.1 t.2) ∧
      Within R t.1 ∧ ∀ i ∈ t.2.1, i ∈ R.support)
  have ans := build (by
    intro b l
    obtain ⟨q,u,t,bound,k⟩ := pre b l
    obtain ⟨d,f,g,guard,m⟩ := provide_guard le H (u.trans l)
    exact ⟨(q.rebase f,g),f.trans u,⟨down _ _ (rebase_le f) t,k.rebase f,m⟩,
      bound.rebase f,guard R bounds⟩)
  obtain ⟨W,w⟩ := ans
  exact ⟨W,fun t h => (w t h).1,fun t h => (w t h).2⟩

end HistoryBlock

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
