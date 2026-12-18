import RelationalMinima
import InternalComposition

/-! Cones of bounds and tail unboundedness for internal relational systems. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Cones
open YesMetaZFC.SetTheory.Internal InternalRelation
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ξ₀ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
/- Read a set-coded relation on the given two domains. Only
entries in X × Y are tested. In particular an ambient graph may
be restricted simply by changing X and Y. -/
noncomputable def system (M : Structure.{u}) (X Y R : M.Domain) : InternalRelation M :=
  ⟨fun x => M.mem x X,fun y => M.mem y Y,fun x y => Entry_d M x y R⟩

section
variable (M : Structure.{u})

set_predicate Cut_d / cut_m (Y R D E f x a) in M :=
  ⟪∀ i ∈ D, entry_sat_l(a,i,E) → ∀ y ∈ Y, entry_sat_l(i,y,f) → entry_sat_l(x,y,R)⟫

/-- The dual has the arguments interchanged and the relation
negated. It is only specified on its two domains. -/
set_predicate Opposite_d / opposite_m (X Y R T) in M :=
  ⟪∀ x ∈ X, ∀ y ∈ Y, entry_sat_l(y,x,T) ↔ ¬ entry_sat_l(x,y,R)⟫

set_predicate Cofinal_d / cofinal_m (D E A) in M :=
  ⟪A ⊆ D ∧ ∀ i ∈ D, ∃ j ∈ A, entry_sat_l(i,j,E)⟫
end

section
variable (I : kpair_convention_l.Interpretation M)

/-- A fixed graph on the entire directed set. Every challenge
has a cutoff after which all answers work. -/
set_predicate Cone_d / cone_m (X Y R D E f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,D,Y) ∧
    ∀ x ∈ X, ∃ a ∈ D, Cut_d(Y,R,D,E,f,x,a)⟫

set_predicate COB_d / cob_m (X Y R D E) in M using I :=
  ⟪∃ f, Cone_d(X,Y,R,D,E,f)⟫

/-- Unbounded on a tail, with the direction of E chosen to be
increasing. This specializes to LCU for a linear index order. -/
set_predicate Escape_d / escape_m (X Y R D E f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,D,X) ∧
    ∀ y ∈ Y, ∃ a ∈ D, ∀ i ∈ D, entry_sat_l(a,i,E) →
      ∀ x ∈ X, entry_sat_l(i,x,f) → ¬ entry_sat_l(x,y,R)⟫

set_predicate Directed_d / directed_m (D E κ) in M using I :=
  ⟪∀ μ ∈ κ, ∀ A, A ⊆ D → Formula.satisfies_cardinalLessOrEqual_iff(A,μ) →
    ∃ j ∈ D, ∀ i ∈ A, entry_sat_l(i,j,E)⟫

set_predicate Tukey_d / tukey_m (X Y R P Q T) in M using I :=
  ⟪∃ g f, Formula.satisfies_isFunctionFromTo_iff(g,X,P) ∧
    Formula.satisfies_isFunctionFromTo_iff(f,Q,Y) ∧
    ∀ x ∈ X, ∀ i ∈ Q, ∀ a y, entry_sat_l(x,a,g) → entry_sat_l(i,y,f) →
      entry_sat_l(a,i,T) → entry_sat_l(x,y,R)⟫

set_predicate Dominates_d / dominates_m (X Y R μ) in M using I :=
  ⟪∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,μ) ∧ A ⊆ Y ∧
    ∀ x ∈ X, ∃ y ∈ A, entry_sat_l(x,y,R)⟫

set_predicate Unbounded_d / unbounded_m (X Y R μ) in M using I :=
  ⟪∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,μ) ∧ A ⊆ X ∧
    ∀ y ∈ Y, ∃ x ∈ A, ¬ entry_sat_l(x,y,R)⟫

set_predicate Numbers_d / numbers_m (X Y R b d) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(b) ∧ Unbounded_d(X,Y,R,b) ∧
    (∀ μ ∈ b, ¬ Unbounded_d(X,Y,R,μ)) ∧ Formula.satisfies_isCardinal_iff(d) ∧
    Dominates_d(X,Y,R,d) ∧ (∀ μ ∈ d, ¬ Dominates_d(X,Y,R,μ))⟫
end

theoremₛ numbers_iff :
    Numbers_d pairs X Y R b d ↔
      (system M X Y R).dual.Minimum pairs b ∧ (system M X Y R).Minimum pairs d := by
  constructor
  · rintro ⟨cb,ub,lb,cd,ud,ld⟩
    exact ⟨⟨cb,ub,fun μ h => below_iff.mpr (lb μ h)⟩,cd,ud,fun μ h => below_iff.mpr (ld μ h)⟩
  rintro ⟨⟨cb,ub,lb⟩,cd,ud,ld⟩
  exact ⟨cb,ub,fun μ h => below_iff.mp (lb μ h),cd,ud,fun μ h => below_iff.mp (ld μ h)⟩

end Cones
end InfinitaryCombinatorics.CountableSupport
