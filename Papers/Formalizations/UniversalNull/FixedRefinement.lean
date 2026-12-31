import Formalizations.UniversalNull.FixedRange
import Formalizations.UniversalNull.Substage
import Formalizations.UniversalNull.StableRandomRule
import Formalizations.UniversalNull.TrivialInput

/-! A genuine full two-step presentation of the invariant algebra. The projected upper stage can be chosen before any state name is supplied. -/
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
open Forest Insertion Samples
open Samples.Pricing RandomInput
variable {Φ Ψ Λ Φ₁ Ψ₁ Λ₁ Δ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
open Support Compression
variable {G₀ x₀ J₀ J₁ Λ₀ : M.Domain}
    (alg : BooleanZF.Cba_d pairs A₀ L o) (act : Action_d pairs A₀ L G₀ U)
    (large : PositivePart_d M A₀ L o E J) (small : PositivePart_d M U L o D V)
    (two : RandomStage_d pairs w P E J c K₁ B₁ z A₁ T₁ t₁ W₁ X R y₁ g H₁ O₁ G₁ N₁ l Ψ₁ Φ₁)
    (col : ColumnMap_d pairs A₀ L o H₁ O₁ z g j)
    (gen : IdleGenerated_d pairs E U j H₁ O₁ z Ψ₁ Q)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate FixedRefinement_d / fixedRefinement_m
    (w P L U E J c D V X H₁ O₁ Φ₁ Ψ₁ z Q a₁) in M using I₀ :=
  ⟪∃ q r b, Insertion.projection_sat_l(E,J,D,V,q) ∧ section_sat_l(E,J,D,V,q,r) ∧
    (∀ i y, entry_sat_l(i,y,r) ↔ i ∈ D ∧ Formula.satisfies_extensionalEq_iff_eq(y,i)) ∧
    (∀ x y, entry_sat_l(x,y,q) ↔ x ∈ E ∧ ceiling_sat_l(L,U,x,y)) ∧ entry_sat_l(c,b,q) ∧
    ∃ K B A T t W C S y f H O G N k Ψ Φ,
      randomStage_sat_l(w,P,D,V,b,K,B,z,A,T,t,W,C,S,y,f,H,O,G,N,k,Ψ,Φ) ∧
      ∃ a F p I, (∀ x, x ∈ a ↔ x ∈ H ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,z)) ∧
        stableRandom_sat_l(w,D,V,b,E,J,q,C,H,O,Φ,Ψ,X,H₁,O₁,Φ₁,Ψ₁,z,a,a₁,F,p,I) ∧
        ∀ v, v ∈ Q ↔ ∃ u, entry_sat_l(u,v,F)⟫

include hw py onto alg act large small two col gen in
theoremₛ fixed_refinement (hi : ∀ i, M.mem i a₁ ↔ M.mem i H₁ ∧ i ≠ z) :
    FixedRefinement_d pairs w P L U E J c D V X H₁ O₁ Φ₁ Ψ₁ z Q a₁ := by
  obtain_dep ⟨q,r,pq,sec,ceiling,read⟩ := fixed_section Z alg act large small
  have st := two
  obtain_dep ⟨_,hc,top,ro,_⟩ := st
  obtain_dep ⟨b,K,B,A,T,t,W,C,S,y,f,H,O,G,N,k,Ψ,Φ,cb,one⟩ :=
    substage Z hw py enum onto alg act small pq hc top ro.2.1
  have base := closed_algebra Z alg (fixed_closed Z alg act)
  obtain_dep ⟨j₀,map,_,generated⟩ := trivial_input Z hw py enum onto base small one
  have left := input_columns Z base small one map generated
  have right := input_columns Z alg large two col gen
  obtain_dep ⟨a,_,part⟩ := positive_part Z H O z
  obtain_dep ⟨F,p,I,sq⟩ := stable_random Z hw py enum onto pq one two part.1 hi
  exact ⟨q,r,b,pq,sec,read,ceiling,cb,K,B,A,T,t,W,C,S,y,f,H,O,G,N,k,Ψ,Φ,one,
    a,F,p,I,part.1,sq,fixed_range Z one two small large sec read left right sq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
