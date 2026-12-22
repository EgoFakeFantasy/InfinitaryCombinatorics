import Formalizations.UniversalNull.PetalSupport
import Formalizations.UniversalNull.SmallSubsets

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)

section
variable (M : Structure.{u})
set_predicate Pattern_d / pattern_m (q S L i t) in M :=
  ⟪i ∉ q ∧ ∃ X R b, entry_sat_l(i,X,S) ∧ entry_sat_l(i,b,L) ∧
    kpair_sat_l(t,R,b) ∧ ∀ x, x ∈ R ↔ x ∈ q ∧ x ∈ X⟫

set_predicate SelectPattern_d / selectPattern_m (i t q S L) bound in M :=
  ⟪Pattern_d(q,S,L,i,t)⟫

set_predicate Repeat_d / repeat_m (c S L q p) in M :=
  ⟪∀ j ∈ c, ∀ t, Pattern_d(q,S,L,j,t) → ∃ i ∈ p, Pattern_d(q,S,L,i,t) ∧
    ∀ X, entry_sat_l(i,X,S) → X ⊆ p⟫
end

/-- All prefixes at q that occur at or above q can be represented before
a common p. The extra colour can include a countable list of readings. -/
theoremₛ repeat_patterns (hw : M.IsOmega w) (ia : M.IsInfiniteCardinal pairs w a)
    (sk : Ground.Level_d pairs a k) (sc : M.IsCardinalSuccessor pairs c k)
    (pw : pow W c) (fs : fn S c W) (fl : fn L c k)
    (size : ∀ i X, ent i X S → card X a) (hq : M.mem q c) :
    ∃ p, M.mem p c ∧ M.mem q p ∧ Repeat_d M c S L q p := by
  have ak := inc Z (sk.1.1.1.transitive.memberSubset sk.1.2.1)
  have ik : M.IsInfiniteCardinal pairs w k := ⟨sk.1.1,CantorMass.trans Z ia.2 ak⟩
  obtainₛ P,pc := ⟪𝒫(q)⟫
  obtainₛ U,cut := ⟪R ∈ P | Formula.satisfies_cardinalLessOrEqual_iff(R,a)⟫ using pairs
  have small := small_subsets Z hw ik sk (CantorMass.refl Z a)
    (ZF.cardinal_succ_bound_l pairs zf sc hq)
    (A := U) (fun R hr => ⟨(pc R).mp ((cut R).mp hr).1,((cut R).mp hr).2⟩)
  obtainₛ T,pt := ⟪U × k⟫ using pairs
  obtainₛ A,seen := ⟪t ∈ T | ∃ j ∈ c, pattern_sat_l(q,S,L,j,t)⟫
  have occurs j t (hj : M.mem j c) (pat : Pattern_d M q S L j t) : M.mem t A := by
    refine (seen t).mpr ⟨(pt t).mpr ?_,j,hj,pat⟩
    obtain_dep ⟨_,X,R,b,jx,jb,pair,root⟩ := pat
    have rq : M.MemberSubset R q := fun x hx => ((root x).mp hx).1
    have rx : M.MemberSubset R X := fun x hx => ((root x).mp hx).2
    exact ⟨R,(cut R).mpr ⟨(pc R).mpr rq,CantorMass.trans Z (inc Z rx) (size j X jx)⟩,
      b,fl.output_mem_of_pairMember jb,pair⟩
  let ρ := (((Definable.nilEnv L).push L).push S).push q
  let φ : BinarySchema 3 := {code := closedₛ[selectPattern_m_freeClosed] selectPattern_m}
  have read t i : φ.denote ρ t i ↔ Pattern_d M q S L i t :=
    readₛ selectPattern_sat_l M Z.1 ((ρ.push t).push i)
  obtain_dep ⟨f,ff,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := c) (by
    intro t ht
    obtain_dep ⟨_,j,hj,pat⟩ := (seen t).mp ht
    exact ⟨j,hj,(read t j).mpr pat⟩)
  obtainₛ E,ran := ⟪ranₛ(f)⟫
  have ec : M.MemberSubset E c := by
    intro i hi
    obtain_dep ⟨t,ti⟩ := (ran i).mp hi
    exact ff.output_mem_of_pairMember ti
  have ek := CantorMass.trans Z (family_size Z ff ran)
    (CantorMass.trans Z (inc Z (show M.MemberSubset A T from fun t ht => ((seen t).mp ht).1))
      (ZF.infinite_product_l pairs zf hw ik small (CantorMass.refl Z k) pt))
  obtain_dep ⟨p,hp,qp,ep,late⟩ := bound_support Z hw ik sc pw fs
    (fun i X h => CantorMass.trans Z (size i X h) ak) ec ek hq
  refine ⟨p,hp,qp,?_⟩
  intro j hj t pat
  obtain_dep ⟨i,_,ti⟩ := ff.2.2 t (occurs j t hj pat)
  have ie := (ran i).mpr ⟨t,ti⟩
  exact ⟨i,ep i ie,(read t i).mp (law t i ti),late i ie⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
