import Formalizations.CHBracket.EmbeddingAction

/-!
# Transporting the formulas that define the measure

Only the values of a sequence at fixed indices are needed.
The value of the image sequence there is unique, even among
elements of the target outside the range of the embedding.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Embeddings
open YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport (pairing)
variable {S : Structure.{1}} {κ U D V J w A B a b c d e g h i j k m n p q r s t x y z : S.Domain}

section
variable (S : Structure.{1})

set_predicate Empty_d / emptyTest_m (a) in S := ⟪∀ x, ¬ x ∈ a⟫
set_predicate Sub_d / subTest_m (a b) in S := ⟪a ⊆ b⟫
set_predicate Single_d / singleTest_m (a b) in S := ⟪Formula.satisfies_isSingleton_iff(a,b)⟫
set_predicate Inter_d / interTest_m (a b c) in S :=
  ⟪∀ x, x ∈ c ↔ x ∈ a ∧ x ∈ b⟫
set_predicate Diff_d / diffTest_m (a b c) in S :=
  ⟪∀ x, x ∈ c ↔ x ∈ a ∧ ¬ x ∈ b⟫
set_predicate Sole_d / soleTest_m (r i a) in S :=
  ⟪∀ b, link_sat_l(r,i,b) → Formula.satisfies_extensionalEq_iff_eq(a,b)⟫

end

namespace Arrow
variable (W : Arrow (S := S) κ)

theorem empty (x : W.X.Domain) :
    Empty_d W.X x ↔
      Empty_d W.Y (W.j x) := by
  let ρ : Env W.X 1 := ⟨![x],fun _ => x⟩
  let η : Env W.Y 1 := ⟨![W.j x],fun _ => W.j x⟩
  have h := W.elem (emptyTest_m (.bound 0)) (by closedₛ) ρ η
    (by intro i; fin_cases i; rfl)
  exact (emptyTest_sat_l W.X ρ (.bound 0)).symm.trans
    (h.trans (emptyTest_sat_l W.Y η _))

theorem sub (x y : W.X.Domain) :
    Sub_d W.X x y ↔
      Sub_d W.Y (W.j x) (W.j y) := by
  let ρ : Env W.X 2 := ⟨![x,y],fun _ => x⟩
  let η : Env W.Y 2 := ⟨![W.j x,W.j y],fun _ => W.j x⟩
  have h := W.elem (subTest_m (.bound 0) (.bound 1)) (by closedₛ) ρ η
    (by intro i; fin_cases i <;> rfl)
  exact (subTest_sat_l W.X ρ (.bound 0) (.bound 1)).symm.trans
    (h.trans (subTest_sat_l W.Y η _ _))

theorem single (x y : W.X.Domain) :
    Single_d W.X x y ↔
      Single_d W.Y (W.j x) (W.j y) := by
  let ρ : Env W.X 2 := ⟨![x,y],fun _ => x⟩
  let η : Env W.Y 2 := ⟨![W.j x,W.j y],fun _ => W.j x⟩
  have h := W.elem (singleTest_m (.bound 0) (.bound 1)) (by closedₛ) ρ η
    (by intro i; fin_cases i <;> rfl)
  exact (singleTest_sat_l W.X W.theory.1 ρ (.bound 0) (.bound 1)).symm.trans
    (h.trans (singleTest_sat_l W.Y W.target.1 η _ _))

theorem inter (x y t : W.X.Domain) :
    Inter_d W.X x y t ↔
      Inter_d W.Y (W.j x) (W.j y) (W.j t) := by
  let ρ : Env W.X 3 := ⟨![x,y,t],fun _ => x⟩
  let η : Env W.Y 3 := ⟨![W.j x,W.j y,W.j t],fun _ => W.j x⟩
  have h := W.elem (interTest_m (.bound 0) (.bound 1) (.bound 2)) (by closedₛ) ρ η
    (by intro i; fin_cases i <;> rfl)
  exact (interTest_sat_l W.X ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    (h.trans (interTest_sat_l W.Y η _ _ _))

theorem diff (x y t : W.X.Domain) :
    Diff_d W.X x y t ↔
      Diff_d W.Y (W.j x) (W.j y) (W.j t) := by
  let ρ : Env W.X 3 := ⟨![x,y,t],fun _ => x⟩
  let η : Env W.Y 3 := ⟨![W.j x,W.j y,W.j t],fun _ => W.j x⟩
  have h := W.elem (diffTest_m (.bound 0) (.bound 1) (.bound 2)) (by closedₛ) ρ η
    (by intro i; fin_cases i <;> rfl)
  exact (diffTest_sat_l W.X ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    (h.trans (diffTest_sat_l W.Y η _ _ _))

theorem sole (r i a : W.X.Domain) :
    Sole_d W.X r i a ↔
      Sole_d W.Y (W.j r) (W.j i) (W.j a) := by
  let ρ : Env W.X 3 := ⟨![r,i,a],fun _ => r⟩
  let η : Env W.Y 3 := ⟨![W.j r,W.j i,W.j a],fun _ => W.j r⟩
  have h := W.elem (soleTest_m (.bound 0) (.bound 1) (.bound 2)) (by closedₛ) ρ η
    (by intro i; fin_cases i <;> rfl)
  exact (soleTest_sat_l W.X W.theory.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    (h.trans (soleTest_sat_l W.Y W.target.1 η _ _ _))

theorem meet (k i r t : W.X.Domain) :
    Meet_d W.X k i r t ↔
      Meet_d W.Y (W.j k) (W.j i) (W.j r) (W.j t) := by
  let ρ : Env W.X 4 := ⟨![k,i,r,t],fun _ => k⟩
  let η : Env W.Y 4 := ⟨![W.j k,W.j i,W.j r,W.j t],fun _ => W.j k⟩
  have h := W.elem (meet_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)) (by closedₛ) ρ η
    (by intro i; fin_cases i <;> rfl)
  exact (meet_sat_l W.X W.theory.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
    (h.trans (meet_sat_l W.Y W.target.1 η _ _ _ _))

theorem diagonal (k r t : W.X.Domain) :
    Diagonal_d W.X k r t ↔
      Diagonal_d W.Y (W.j k) (W.j r) (W.j t) := by
  let ρ : Env W.X 3 := ⟨![k,r,t],fun _ => k⟩
  let η : Env W.Y 3 := ⟨![W.j k,W.j r,W.j t],fun _ => W.j k⟩
  have h := W.elem (diagonal_m (.bound 0) (.bound 1) (.bound 2)) (by closedₛ) ρ η
    (by intro i; fin_cases i <;> rfl)
  exact (diagonal_sat_l W.X W.theory.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    (h.trans (diagonal_sat_l W.Y W.target.1 η _ _ _))

end Arrow

end Embeddings
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
