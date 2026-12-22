import Formalizations.UniversalNull.AlignedIntegrals
import Formalizations.UniversalNull.InputPaths
import Formalizations.UniversalNull.ProjectedIntegral

/-! The path over a base projection exists. Every such path carries compatible prices, also for all new choices of the two charges after further forcing. -/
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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ F₀ G₀ k₀ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ o A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ K₀ E₀ F₀ G₀ k₀ Ψ₁ Φ₁)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (pq : Projection_d pairs B R B₀ R₀ q)
    (sec : Section_d pairs B R B₀ R₀ q Δ)
    (path : InputPath_d pairs K₀ E₀ o Φ₁ Ψ₁ D V z Φ Ψ Δ h)
open Samples Samples.Mesh Samples.Pricing Samples.Average Birth
variable {Q₀ : M.Domain}
    (table₀ : ActualTable_d zf w B₀ R₀ b₀ W₀ t₀ A₀ T₀ K₀ F₀ o E₀ K₃ Q₀ X₀)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X₁)
open YesMetaZFC.SetTheory.InnerModel Samples.Disintegration
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι) (full : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "tar" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj full
variable (seq : Nat → N₁.Domain) (surj : Function.Surjective seq)
variable (emb : Embedding_d pairs B q K₃ H₀ o K H L Y)

attribute [local simp] ck_force_at_closed_l

variable (M : Structure.{u}) in
set_predicate FutureIntegrals_d / futureIntegrals_m (w K₃ H₀ o K H z X₀ X₁ L h) in M :=
  ⟪∀ A R a, cond_order_sat_l(A,R,A) → a ∈ A →
    checkedRow_sat_l[⟨alignedIntegrals_m,alignedIntegrals_m_freeClosed⟩]
      (rowₛ[w,K₃,H₀,o,K,H,z,X₀,X₁,L,h],A,R,a)⟫

include hw py onto old stage pq sec path table₀ table emb in
theoremₛ future_integrals : FutureIntegrals_d M w K₃ H₀ o K H z X₀ X₁ L h := by
  intro A R a od ha
  apply force_checked_row Z od ha enum onto alignedIntegrals_m_freeClosed
  intro Ω gs e inj full η eq
  have zz := preserves_zfc_l od Z gs
  obtain_dep ⟨seq,surj⟩ := extension_countable_l zf (B := A) (R := R) (z := A) (G := Ω) enum onto
  apply (alignedIntegrals_sat_l (kpair_interpretation_l _ zz.1
    (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))) zz.1 η).mpr
  rcases η with ⟨v,free⟩
  dsimp only at eq ⊢
  subst v
  exact aligned_integrals Z hw py enum onto old stage pq sec path table₀ table zz e inj full seq surj emb

section
variable (L₀ : M.Models ZF)
local_alias "kp₀" => kpair_interpretation_l M (And.left L₀) (KP.exists_pair (ZF.modelsKP L₀))
set_predicate NaturalIntegrals_d / naturalIntegrals_m () bound in M using kp₀,L₀,L₀.1 :=
  ⟪∀ w P B₀ R₀ b₀ K₃ H₀ z A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ K₀ E₀ F₀ G₀ k₀ Ψ₁ Φ₁ Q₀ X₀
    B R b K H A T t W C S c f D V F E k Ψ Φ Q X₁ q Δ,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    randomStage_sat_l(w,P,B₀,R₀,b₀,K₃,H₀,z,A₀,T₀,t₀,W₀,C₀,S₀,c₀,f₀,K₀,E₀,F₀,G₀,k₀,Ψ₁,Φ₁) →
    actualTable_sat_l(w,B₀,R₀,b₀,W₀,t₀,A₀,T₀,K₀,F₀,z,E₀,K₃,Q₀,X₀) →
    randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
    actualTable_sat_l(w,B,R,b,W,t,A,T,D,F,z,V,K,Q,X₁) →
    Insertion.projection_sat_l(B,R,B₀,R₀,q) → section_sat_l(B,R,B₀,R₀,q,Δ) →
    (∃ L Y h, Insertion.embedding_sat_l(B,q,K₃,H₀,z,K,H,L,Y) ∧
      inputPath_sat_l(K₀,E₀,z,Φ₁,Ψ₁,D,V,z,Φ,Ψ,Δ,h)) ∧
    ∀ L Y h, Insertion.embedding_sat_l(B,q,K₃,H₀,z,K,H,L,Y) →
      inputPath_sat_l(K₀,E₀,z,Φ₁,Ψ₁,D,V,z,Φ,Ψ,Δ,h) →
      (∀ σ τ u v, charge_sat_l(w,K₃,H₀,z,σ) → charge_sat_l(w,K,H,z,τ) → marginal_sat_l(L,σ,τ) →
        charge_sat_l(w,K₀,E₀,z,u) → charge_sat_l(w,D,V,z,v) →
        sectionIntegral_sat_l(w,K₃,H₀,z,σ,X₀,u) → sectionIntegral_sat_l(w,K,H,z,τ,X₁,v) →
        marginal_sat_l(h,u,v)) ∧ futureIntegrals_sat_l(w,K₃,H₀,z,K,H,z,X₀,X₁,L,h)⟫
end

include onto in
theoremₛ natural_integrals : NaturalIntegrals_d zf := by
  intro w P B₀ R₀ b₀ K₃ H₀ z A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ K₀ E₀ F₀ G₀ k₀ Ψ₁ Φ₁ Q₀ X₀
    B R b K H A T t W C S c f D V F E k Ψ Φ Q X₁ q Δ hw py old table₀ stage table pq sec
  constructor
  · obtain_dep ⟨a,_,lo⟩ := positive_part Z K₀ E₀ z
    obtain_dep ⟨d,_,hi⟩ := positive_part Z D V z
    obtain_dep ⟨h,p,j,sq⟩ := stable_random Z hw py enum onto pq old stage lo.1 hi.1
    have path := input_path_of_square Z old stage sec sq
    obtain_dep ⟨ord₀,_,_,reg₀,ba₀,_⟩ := old
    obtain_dep ⟨ord,_,_,reg,ba,_⟩ := stage
    obtain_dep ⟨L,Y,emb⟩ := cylinder_in_model Z B R B₀ R₀ q K₃ H₀ z K H ord ord₀ pq reg₀ reg ba₀ ba
    exact ⟨L,Y,h,emb,path⟩
  intro L Y h emb path
  exact ⟨fun _ _ _ _ => projected_integral Z hw py enum onto old stage pq sec path table₀ table emb,
    future_integrals Z hw py enum onto old stage pq sec path table₀ table emb⟩

def naturalIntegrals : Sentence := ⟨naturalIntegrals_m,naturalIntegrals_m_freeClosed⟩

theoremₛ derives_naturalIntegrals : Derives ZFC naturalIntegrals := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (naturalIntegrals_sat_l (ZFC.models_zf_l z) η).mpr (natural_integrals z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
