import RandomComparison
import DiagramGraphs

/-! Reuse the absolute random tests for the dual null incidence system. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace DiagramCodes
open YesMetaZFC.SetTheory.Internal
variable {w A B D E F G H I J L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "prod" => M.IsCartesianProduct pairs
open RandomCode

variable (I : kpair_convention_l.Interpretation M) in
/-- The left input is a null set code and the right input a
Cantor real. The relation is avoidance, to put cov on the left. -/
set_predicate Avoid_d / avoid_m (w c f x) in M using I :=
  ⟪∃ E J, kpair_sat_l(c,E,J) ∧ RandomCode.alphabet_sat_l(w,E) ∧
    (Formula.satisfies_isFunctionFromTo_iff(f,w,w) → ¬ RandomCode.recurs_sat_l(w,E,J,f,x))⟫

theoremₛ avoid_iff (code : KPair_d M c E J) (alpha : Alphabet_d pairs w E) :
    Avoid_d pairs w c f x ↔ (func f w w → ¬ Recurs_d pairs w E J f x) := by
  refine ⟨?_,fun h => ⟨E,J,code,alpha,h⟩⟩
  rintro ⟨A,B,key,_,h⟩
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M code key
  exact h

variable {K : Structure.{u}} (C : K.Models ZFC)
    (e : M.Domain → K.Domain) (inj : Function.Injective e)
    (full : ∀ a y, K.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
include Z C inj full

theoremₛ alphabet_iff (hw : M.IsOmega w) (nat : K.IsOmega (e w)) :
    Alphabet_d (pairing C) (e w) (e E) ↔ Alphabet_d pairs w E := by
  refine ⟨?_,image_alphabet Z C e inj full hw nat⟩
  rintro ⟨T,st,fn⟩
  obtainₛ P,power := ⟪𝒫(w)⟫
  obtain_dep ⟨S,sp⟩ := space Z hw power
  have img := image_space Z C e inj full hw nat sp
  have eq := C.1.eq_of_same_members T (e S) fun t => (st t).trans (img t).symm
  exact ⟨S,sp,(injection_iff Z C e inj full).mp (eq ▸ fn)⟩

theoremₛ image_avoid (hw : M.IsOmega w) (nat : K.IsOmega (e w)) :
    Avoid_d (pairing C) (e w) (e c) (e f) (e x) ↔ Avoid_d pairs w c f x := by
  constructor
  · rintro ⟨A,B,key,ha,law⟩
    obtain_dep ⟨E,J,code,rfl,rfl⟩ := image_kpair_pull_l kp C.1 e inj full key
    have alpha := (alphabet_iff Z C e inj full hw nat).mp ha
    exact ⟨E,J,code,alpha,fun fn yes => law (image_function_l e inj full fn)
      ((recurs_iff Z C e inj full hw nat alpha).mpr yes)⟩
  rintro ⟨E,J,code,alpha,law⟩
  exact ⟨e E,e J,image_kpair_l e full code,image_alphabet Z C e inj full hw nat alpha,
    fun fn yes => law ((function_iff Z C e inj full).mp fn)
      ((recurs_iff Z C e inj full hw nat alpha).mp yes)⟩

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
