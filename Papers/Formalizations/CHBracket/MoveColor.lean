import Formalizations.CHBracket.FiniteColors

/-!
# Transport of the two-colour bound

Move the entire colouring back to the first algebra, then send the
selected injection and the refined condition to the new algebra.
Every cell of both names is transported by the same isomorphism.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {I A B C : Type} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]

def moveColor (e : A ≃o B) (v : ColorName I A C) : ColorName I B C where
  cell i j c := e (v.cell i j c)
  total i j := by rw [← _root_.map_iSup,v.total,TopHomClass.map_top]
  disjoint i j a b ne := by rw [← InfHomClass.map_inf,v.disjoint i j a b ne,BotHomClass.map_bot]
  sym i j := by rw [v.sym i j]

def moveSelection (e : A ≃o B) (v : SelectionName I A) : SelectionName I B where
  cell i j := e (v.cell i j)
  valid := by
    refine ⟨fun i => ?_,fun i a b ne => ?_⟩
    · rw [← _root_.map_iSup,v.valid.1,TopHomClass.map_top]
    rw [← InfHomClass.map_inf,v.valid.2 i a b ne,BotHomClass.map_bot]
  distinct α β ne i := by rw [← InfHomClass.map_inf,v.distinct α β ne i,BotHomClass.map_bot]

theorem moveTwo (e : A ≃o B) (h : BooleanTwo I A C) : BooleanTwo I B C := by
  intro v b nz
  obtain ⟨d,l,p,u,x,y,w⟩ := h (moveColor e.symm v) (e.symm b)
    (fun a => nz (e.symm.injective (a.trans (BotHomClass.map_bot _).symm)))
  refine ⟨e d,e.le_symm_apply.mp l,fun a => p (e.injective
    (a.trans (BotHomClass.map_bot _).symm)),moveSelection e u,x,y,fun α β ne i j => ?_⟩
  have a := e.monotone (w α β ne i j)
  simp only [moveColor,InfHomClass.map_inf,SupHomClass.map_sup,OrderIso.apply_symm_apply] at a
  exact a

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
