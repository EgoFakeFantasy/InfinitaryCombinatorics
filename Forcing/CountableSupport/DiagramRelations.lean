import DiagramNull
import DiagramSlots

/-! Four object formulas on power sets. Invalid challenges are harmless and invalid answers cannot handle a valid challenge. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace DiagramCodes
open Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B D E F G H I J L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "prod" => M.IsCartesianProduct pairs
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Difference_d / difference_m (w x y) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(x,w,w) →
    Formula.satisfies_isFunctionFromTo_iff(y,w,w) ∧ ¬ Stem.matches_sat_l(w,x,y)⟫

set_predicate Domination_d / domination_m (w x y) in M using I :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(x,y) ∨ (Formula.satisfies_isFunctionFromTo_iff(x,w,w) →
    Formula.satisfies_isFunctionFromTo_iff(y,w,w) ∧ Values.eventually_sat_l(w,x,y))⟫

set_predicate Avoidance_d / avoidance_m (c f x) in M using I :=
  ⟪∃ w, Formula.satisfies_isOmega_iff(w) ∧ Avoid_d(w,c,f,x)⟫

set_predicate Localization_d / localization_m (h f s) in M using I :=
  ⟪∃ w, Formula.satisfies_isOmega_iff(w) ∧
    (Formula.satisfies_isFunctionFromTo_iff(f,w,w) → Rows_d(w,h,s) ∧
      ∃ t ∈ w, ∀ i ∈ w, i ∉ t → ∀ x ∈ w, entry_sat_l(i,x,f) → entry_sat_l(i,x,s))⟫
end

noncomputable def difference : BinarySchema 1 :=
  ⟨.of_open (difference_m (.bound 2) (.bound 1) .newest)
    (difference_m_freeClosed _ _ _ rfl rfl rfl)⟩

theoremₛ read_difference : FormulaAt_d M difference w x y ↔ Difference_d pairs w x y := by
  let η : Env M 1 := ⟨Surface.sp_cons w Fin.elim0,fun _ => w⟩
  exact (BinarySchema.read_open _ _ η x y).trans
    (difference_sat_l pairs Z.1 ((η.push x).push y) (.bound 2) (.bound 1) .newest)

noncomputable def domination : BinarySchema 1 :=
  ⟨.of_open (domination_m (.bound 2) (.bound 1) .newest)
    (domination_m_freeClosed _ _ _ rfl rfl rfl)⟩

theoremₛ read_domination : FormulaAt_d M domination w x y ↔ Domination_d pairs w x y := by
  let η : Env M 1 := ⟨Surface.sp_cons w Fin.elim0,fun _ => w⟩
  exact (BinarySchema.read_open _ _ η x y).trans
    (domination_sat_l pairs Z.1 ((η.push x).push y) (.bound 2) (.bound 1) .newest)

noncomputable def avoidance : BinarySchema 1 :=
  ⟨.of_open (avoidance_m (.bound 2) (.bound 1) .newest)
    (avoidance_m_freeClosed _ _ _ rfl rfl rfl)⟩

theoremₛ read_avoidance : FormulaAt_d M avoidance c f x ↔ Avoidance_d pairs c f x := by
  let η : Env M 1 := ⟨Surface.sp_cons c Fin.elim0,fun _ => c⟩
  exact (BinarySchema.read_open _ _ η f x).trans
    (avoidance_sat_l pairs Z.1 ((η.push f).push x) (.bound 2) (.bound 1) .newest)

noncomputable def localization : BinarySchema 1 :=
  ⟨.of_open (localization_m (.bound 2) (.bound 1) .newest)
    (localization_m_freeClosed _ _ _ rfl rfl rfl)⟩

theoremₛ read_localization : FormulaAt_d M localization h f s ↔ Localization_d pairs h f s := by
  let η : Env M 1 := ⟨Surface.sp_cons h Fin.elim0,fun _ => h⟩
  exact (BinarySchema.read_open _ _ η f s).trans
    (localization_sat_l pairs Z.1 ((η.push f).push s) (.bound 2) (.bound 1) .newest)

/-- Equality ensures reflexivity for malformed parameters as
well. It is redundant for the actual parameter ω. -/
theoremₛ domination_iff (hw : M.IsOmega w) :
    FormulaAt_d M domination w x y ↔ (func x w w → func y w w ∧ Values.Eventually_d M w x y) := by
  rw [read_domination Z]
  refine ⟨?_,Or.inr⟩
  rintro (rfl | h)
  · intro fx
    obtain_dep ⟨o,_,ho⟩ := hw.1.1
    exact ⟨fx,o,ho,fun i _ _ u v a b => .inl (fx.1.2 i u v a b)⟩
  exact h

theoremₛ reflexive : ReflexiveCode.{u} domination :=
  fun Z _ _ => (read_domination Z).mpr (.inl rfl)

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
