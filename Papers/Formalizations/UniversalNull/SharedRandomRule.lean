import Formalizations.UniversalNull.SharedRandom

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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
open Samples Samples.Pricing

variable (J₀ : kpair_convention_l.Interpretation M) in
set_predicate SharedRandomRule_d / sharedRandomRule_m () bound in M using J₀ :=
  ⟪∀ w P e J d X Y z A T t N C K c f D V F U L Λ v, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isPowerSet_iff(P,w) → orderPrice_sat_l(w,e,J) →
    randomStage_sat_l(w,P,e,J,d,X,Y,z,A,T,t,N,C,K,c,f,D,V,F,U,L,Λ,v) →
    ∃ s O B R a b, RandomInput.full_sat_l(w,P,s,O) ∧ Forest.regular_sat_l(s,O,B,R,z) ∧
      BooleanZF.cba_sat_l(B,R,z) ∧
      (∀ p, p ∈ a ↔ p ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(p,z)) ∧
      (∀ p, p ∈ b ↔ p ∈ D ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(p,z)) ∧
      sharedRandom_sat_l(w,P,e,J,d,t,C,K,D,V,z,F,v,s,B,R,a,b)⟫

theoremₛ shared_random_rule (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    SharedRandomRule_d pairs := by
  intro w P e J d X Y z A T t N C K c f D V F U L Λ Φ hw py price stage
  obtain_dep ⟨s,O,rand⟩ := full_order Z hw py
  obtain_dep ⟨B,R,o,fam,empty,ord,small⟩ := ropen_completion_l zf rand.2.2.1
  have eq : o = z := Z.1.eq_of_same_members _ _ fun x =>
    ⟨fun h => (empty _ h).elim,fun h => (stage.2.2.2.1.2.1 _ h).elim⟩
  subst o
  have old : Regular_d M s O B R z := ⟨fam,empty,ord⟩
  obtain_dep ⟨a,_,lo⟩ := positive_part Z B R z
  obtain_dep ⟨b,_,hi⟩ := positive_part Z D V z
  exact ⟨s,O,B,R,a,b,rand,old,small,lo.1,hi.1,
    shared_random Z hw py stage rand old small lo.1 hi.1 enum onto price⟩

def sharedRandomRule : Sentence := ⟨sharedRandomRule_m,sharedRandomRule_m_freeClosed⟩

theoremₛ derives_sharedRandomRule : Derives ZFC sharedRandomRule := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (sharedRandomRule_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) (ZFC.models_zf_l z) z.1 η).mpr (shared_random_rule z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
