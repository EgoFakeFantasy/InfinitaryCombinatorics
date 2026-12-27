import Formalizations.CHBracket.FiniteColors

/-!
# Omitting an infinite arithmetic progression on one sequence

A name for a countable colouring can be recoded by residues modulo
three. The chosen sequence and the positive event are the same for
all the omitted integers.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {I B C D : Type} [CompleteBooleanAlgebra B]

def remap (v : ColorName I B C) (f : C → D) : ColorName I B D where
  cell i j d := ⨆ c, ⨆ _ : f c = d, v.cell i j c
  total i j := top_unique ((v.total i j).ge.trans (iSup_le fun c =>
    le_iSup_of_le (f c) (le_iSup_of_le c (le_iSup_of_le rfl le_rfl))))
  disjoint := by
    intro i j d e ne
    apply bot_unique
    simp only [iSup_inf_eq,inf_iSup_eq,iSup_le_iff]
    intro y h x k
    exact (v.disjoint i j x y (fun l => ne (k.symm.trans ((congrArg f l).trans h)))).le
  sym i j := by rw [v.sym]

def residue (n : ℕ) : Fin 3 := ⟨n % 3,Nat.mod_lt _ (by decide)⟩

theorem residue_avoided (three : BooleanTwo I B (Fin 3))
    (v : ColorName I B ℕ) (a : B) (nz : a ≠ ⊥) :
    ∃ d ≤ a, d ≠ ⊥ ∧ ∃ w : SelectionName I B, ∃ r : Fin 3,
      ∀ n, w.avoids v d (3 * n + r.val) := by
  let u := remap v residue
  obtain ⟨d,l,h,w,b,c,two⟩ := three u a nz
  have gap : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨r,rb,rc⟩ := gap b c
  refine ⟨d,l,h,w,r,?_⟩
  intro n α β ne i j
  have eq : residue (3 * n + r.val) = r := by
    apply Fin.ext
    change (3 * n + r.val) % 3 = _
    omega
  have inc : v.cell i j (3 * n + r.val) ≤ u.cell i j r :=
    le_iSup_of_le (3 * n + r.val) (le_iSup_of_le eq le_rfl)
  apply bot_unique
  refine (inf_le_inf (two α β ne i j) inc).trans ?_
  rw [inf_sup_right,u.disjoint i j b r rb.symm,u.disjoint i j c r rc.symm,sup_bot_eq]

theorem bracket_of_boolean_three (h : BooleanTwo I B (Fin 3)) : BooleanBracket I B := by
  intro v b nz
  obtain ⟨d,l,k,w,r,avoid⟩ := residue_avoided h v b nz
  exact ⟨d,l,k,w,_,avoid 0⟩

theorem Hull.bracket {κ : Cardinal.{0}} [HasHulls κ] [OrderBot (Stage κ)] (M : Hull κ) :
    BooleanBracket (Stage κ) (Cubical.B κ) :=
  bracket_of_boolean_three M.two

namespace MeasureAt
variable {κ : Cardinal.{0}} (M : MeasureAt κ) [OrderBot (Stage κ)]
include M

theorem bracket : BooleanBracket (Stage κ) (Cubical.B κ) :=
  bracket_of_boolean_three M.two

end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
