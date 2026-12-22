import Formalizations.UniversalNull.RestrictCompression
import Formalizations.UniversalNull.LocalNormality

/-! One step of the local finite-input induction. After fixing one key we retain the full action of the fibre-preserving label group and compression at every key. -/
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
open Prefix Forest Insertion
open Support
variable (cart : prod X w P) (fam : Family_d pairs w P X F)
variable {Γ Δ Φ Ψ π Γ₁ Γ₂ Δ₁ Δ₂ G₁ G₂ Q₁ Q₂ : M.Domain}
    {f₁ f₂ f₃ g₁ g₂ g₃ h₁ h₂ h₃ : M.Domain}

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate FibreDescent_d / fibreDescent_m () bound in M using Λ :=
  ⟪∀ w P X U F₁ F₃ Y L o B R b K H z A T t W C S c f D V F E k Ψ Φ I J G Γ,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    Formula.satisfies_isCartesianProduct_iff(X,w,P) → Prefix.family_sat_l(w,P,X,F₁) →
    autGroup_sat_l(X,U,F₃) → F₃ ⊆ F₁ → (∀ σ ∈ F₃, fixesKeys_sat_l(σ)) →
    labelAction_sat_l(F₃,Y,L,G,Γ) → BooleanZF.cba_sat_l(Y,L,o) → positivePart_sat_l(Y,L,o,B,R) →
    randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
    positivePart_sat_l(D,V,z,I,J) → ∀ j ∈ w,
    ∃ M₁ G₁ Γ₁ Q G₄ Γ₄, autGroup_sat_l(X,U,M₁) ∧
      (∀ σ, σ ∈ M₁ ↔ σ ∈ F₃ ∧ localOnly_sat_l(w,P,j,σ)) ∧
      labelAction_sat_l(M₁,Y,L,G₁,Γ₁) ∧
      (∀ σ τ, entry_sat_l(σ,τ,Γ₁) ↔ σ ∈ M₁ ∧ entry_sat_l(σ,τ,Γ)) ∧
      autGroup_sat_l(Y,L,G₁) ∧ Support.action_sat_l(Y,L,G₁,Q) ∧
      (∀ i, ¬ Formula.satisfies_extensionalEq_iff_eq(i,j) → commutingKey_sat_l(w,P,Y,L,o,G₁,Γ,i)) ∧
      BooleanZF.cba_sat_l(Q,L,o) ∧ labelAction_sat_l(F₃,Q,L,G₄,Γ₄) ∧ labelRestriction_sat_l(Q,Γ,Γ₄) ∧
      ∀ B₀ R₀, positivePart_sat_l(Q,L,o,B₀,R₀) →
      ∃ π Δ, projectSection_sat_l(B,R,B₀,R₀,π,Δ) ∧
        (∀ p x, entry_sat_l(p,x,Δ) ↔ p ∈ B₀ ∧ Formula.satisfies_extensionalEq_iff_eq(x,p)) ∧
        (compresses_sat_l(w,P,B,D,V,Φ,Ψ,I,Γ) →
        ∀ b₀ K₃ H₀ A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀ I₀ J₀,
          randomStage_sat_l(w,P,B₀,R₀,b₀,K₃,H₀,z,A₀,T₀,t₀,W₀,C₀,S₀,c₀,f₀,D₀,V₀,F₀,G₀,k₀,Ψ₀,Φ₀) →
          positivePart_sat_l(D₀,V₀,z,I₀,J₀) → compresses_sat_l(w,P,B₀,D₀,V₀,Φ₀,Ψ₀,I₀,Γ₄))⟫

theoremₛ fibre_descent (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    FibreDescent_d pairs := by
  intro w P X U F₁ F₃ Y L o B R b K H z A T t W C S c f D V F E k Ψ Φ I J G Γ
    hw py cart fam grp sub fix rep alg base stage part j _
  obtain_dep ⟨M₁,G₁,Γ₁,Q,group,cut,one,res,ag,act,comm,_⟩ :=
    key_subaction Z cart fam grp sub rep alg j
  have stable a (ha : M.mem a G) x y (xy : ent x y a) :=
    normal_fixed Z cart grp rep fix cut res one act ha xy
  obtain_dep ⟨G₄,Γ₄,small,restr⟩ := restrict_label_action Z rep
    (Q := Q) (fun _ h => ((act.2.2.2.2 _).mp h).1) stable
  refine ⟨M₁,G₁,Γ₁,Q,G₄,Γ₄,group,cut,one,res,ag,act,comm,closed_algebra Z alg
    (fixed_closed Z alg act),small,restr,?_⟩
  intro B₀ R₀ sm
  obtain_dep ⟨π,Δ,pr,sec,_,id⟩ := fixed_section Z alg act base sm
  refine ⟨π,Δ,⟨pr,sec⟩,id,?_⟩
  intro comp b₀ K₃ H₀ A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀ I₀ J₀ old pos
  exact restrict_compression_fixed Z hw py enum onto stage part old pos ⟨pr,sec⟩
    rep alg stable sm small restr id comp

def fibreDescent : Sentence := ⟨fibreDescent_m,fibreDescent_m_freeClosed⟩

theoremₛ derives_fibreDescent : Derives ZFC fibreDescent := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (fibreDescent_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (fibre_descent z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
