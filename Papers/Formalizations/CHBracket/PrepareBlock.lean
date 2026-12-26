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
    (dense : ∀ b ≤ a, ∃ q, q.base ≤ b ∧ S q)
    (old : ∀ j, ∀ q ∈ (H j).parts, S q) :
    ∃ W, Ready goal H S W := by
  have pre (b) (l : b ≤ a) : ∃ q, q.base ≤ b ∧ S q ∧ StageOK goal H q False := by
    by_cases earlier : Nonempty (Iio η)
    · obtain ⟨r,u,k⟩ := fuse le h l
      let j := Classical.arbitrary (Iio η)
      obtain ⟨d,e,t,m,f⟩ := (H j).cover r.base (u.trans l)
      exact ⟨r.rebase e,e.trans u,down _ _ ((k.before j).restrict m f e) (old j t m),k.rebase e⟩
    obtain ⟨q,u,t⟩ := dense b l
    exact ⟨q,u,t,fun i => (earlier ⟨i⟩).elim,fun i => (earlier ⟨i⟩).elim⟩
  refine Block.build (P := fun t : Family D E ⊤ × Guard Γ =>
    S t.1 ∧ StageOK goal H t.1 False ∧ Guarded goal H t.1 t.2) ?_
  intro b l
  obtain ⟨q,u,t,k⟩ := pre b l
  obtain ⟨d,f,g,m⟩ := provide_guard le H (u.trans l)
  exact ⟨(q.rebase f,g),f.trans u,down _ _ (rebase_le f) t,k.rebase f,m⟩

end HistoryBlock

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
