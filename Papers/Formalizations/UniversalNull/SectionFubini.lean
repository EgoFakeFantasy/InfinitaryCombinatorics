import Formalizations.UniversalNull.SwapGround
import Formalizations.UniversalNull.FreeTracks

/-! The same coordinate interchange works simultaneously for all initial charges and every choice of the iterated integrals of two actual random tables. -/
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
open RandomInput BooleanZF
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (split : BitSplit_d pairs w h l)
open Prefix
variable (part₂ : PositivePart_d M D₂ V₂ z I₂ J₂)
open Samples.Pricing Samples.Average Samples.Mesh Samples.Disintegration Birth

section
variable (L₀ : M.Models ZF)
local_alias "Q₀" => kpair_interpretation_l M (And.left L₀) (KP.exists_pair (ZF.modelsKP L₀))
set_predicate SectionFubini_d / sectionFubini_m () bound in M using Q₀,L₀,L₀.1 :=
  ⟪∀ w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J b₂ K₂ H₂ A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂ Q X Q₂ X₂ δ j,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) → booleanStage_sat_l(B,R) →
    randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
    positivePart_sat_l(D,V,z,I,J) →
    randomStage_sat_l(w,P,I,J,b₂,K₂,H₂,z,A₂,T₂,t₂,W₂,C₂,S₂,c₂,f₂,D₂,V₂,F₂,E₂,k₂,Ψ₂,Φ₂) →
    actualTable_sat_l(w,B,R,b,W,t,A,T,D,F,z,V,K,Q,X) →
    actualTable_sat_l(w,I,J,b₂,W₂,t₂,A₂,T₂,D₂,F₂,z,V₂,K₂,Q₂,X₂) →
    priceColumns_sat_l(D,V,z,I,J,K₂,H₂,z,D₂,V₂,F₂,Φ₂,δ,j) →
    ∃ g s, inputPath_sat_l(D,V,z,Φ,Ψ,D₂,V₂,z,Φ₂,Ψ₂,Φ,g) ∧
      BooleanZF.cbh_sat_l(D₂,V₂,z,D₂,V₂,z,s) ∧ Formula.satisfies_isBijectionFromTo_iff(s,D₂,D₂) ∧
      (∀ x v i, entry_sat_l(x,v,g) → entry_sat_l(x,i,j) → entry_sat_l(v,i,s) ∧ entry_sat_l(i,v,s)) ∧
      (∀ γ, charge_sat_l(w,K,H,z,γ) → ∃ σ τ φ,
        charge_sat_l(w,D,V,z,σ) ∧ sectionIntegral_sat_l(w,K,H,z,γ,X,σ) ∧
        charge_sat_l(w,K₂,H₂,z,τ) ∧ marginal_sat_l(δ,τ,σ) ∧
        charge_sat_l(w,D₂,V₂,z,φ) ∧ sectionIntegral_sat_l(w,K₂,H₂,z,τ,X₂,φ)) ∧
      ∀ γ σ τ φ, charge_sat_l(w,D,V,z,σ) → sectionIntegral_sat_l(w,K,H,z,γ,X,σ) →
        charge_sat_l(w,K₂,H₂,z,τ) → marginal_sat_l(δ,τ,σ) →
        charge_sat_l(w,D₂,V₂,z,φ) → sectionIntegral_sat_l(w,K₂,H₂,z,τ,X₂,φ) → marginal_sat_l(s,φ,φ)⟫
end

include onto in
theoremₛ section_fubini : SectionFubini_d zf := by
  intro w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J b₂ K₂ H₂ A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂ Q X Q₂ X₂ δ j
    hw py bs stage part stage₂ table table₂ cols
  obtain_dep ⟨h,l,split⟩ := reserve_tracks Z hw (1 : Mesh Z hw).small
    ((Mesh.lt_iff 0 1).mp (Mesh.one_pos (Z := Z) (hw := hw)))
  obtain_dep ⟨g,s,path,sw,bij,back,fwd⟩ := random_swap Z hw py enum onto bs stage part stage₂ split
  have flip := coordinate_swap Z hw py enum onto bs stage part stage₂ cols path sw back fwd
  refine ⟨g,s,path,sw,bij,flip,?_,?_⟩
  · intro γ cost
    obtain_dep ⟨σ,first,input⟩ := section_ground Z hw stage table enum onto cost
    have st := stage₂
    obtain_dep ⟨_,_,_,_,alg,_⟩ := st
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,dst,_⟩ := stage
    obtain_dep ⟨τ,ct,co⟩ := restrict_charge Z alg.toBoolean_d dst.toBoolean_d cols.1.toBh_d first
    obtain_dep ⟨φ,second,output⟩ := section_ground Z hw stage₂ table₂ enum onto ct
    refine ⟨σ,τ,φ,first,input,ct,?_,second,output⟩
    intro x y a d xy xa yd
    have eq := ct.1.choose_spec.2.1.2 _ _ _ xa ((co _ _).mpr ⟨y,xy,yd⟩)
    subst a
    have hd := (first.2.1 _ _ yd).1
    exact from_near hd hd (0 : Mesh Z hw) (fun _ => Near.refl _)
  intro γ σ τ φ first input ct margin second output
  exact swap_ground Z hw py enum onto bs stage part stage₂ table table₂ cols path sw flip
    first input ct margin second output

def sectionFubini : Sentence := ⟨sectionFubini_m,sectionFubini_m_freeClosed⟩

theoremₛ derives_sectionFubini : Derives ZFC sectionFubini := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (sectionFubini_sat_l (ZFC.models_zf_l z) η).mpr (section_fubini z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
