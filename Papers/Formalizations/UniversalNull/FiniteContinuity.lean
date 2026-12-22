import Formalizations.UniversalNull.TensorOrbit

/-! Continuity and relative-product density of fixed points after adjoining any nonempty internally finite tuple of full random inputs. The action is constructed and the conclusions hold for every realization. -/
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
open Support Compression
variable {Γ₀ Γ₁ Γ₂ : M.Domain}
variable {π : M.Domain}
variable {Ω Ω₀ Ω₁ Ω₂ Ω₃ Γ G₀ G₁ G₂ : M.Domain}
    (mono : M.IsSetInjectionFromTo pairs g w w)
variable {F₀ U' G₃ G₄ Γ₃ Γ₄ Ξ Ξ' : M.Domain}
    (cart : prod X w P) (fam : Family_d pairs w P X F₀) (grp : AutGroup_d M X U' F₀)
    (alg : Cba_d pairs Y L z) (pp : PositivePart_d M Y L z B R)
    (rep : LabelAction_d pairs F₀ Y L G₃ Γ)
    (small : fin Ω) (idx : TapeIndex_d M w Ω Ω₀)

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate FiniteContinuity_d / finiteContinuity_m () bound in M using Λ :=
  ⟪∀ w P X F Y L z B R b G Γ D V I J Φ Ψ E O,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    Formula.satisfies_isCartesianProduct_iff(X,w,P) → Prefix.family_sat_l(w,P,X,F) →
    BooleanZF.cba_sat_l(Y,L,z) → positivePart_sat_l(Y,L,z,B,R) → labelAction_sat_l(F,Y,L,G,Γ) →
    inputPresentation_sat_l(w,P,z,B,R,b,D,V,Φ,Ψ) → positivePart_sat_l(D,V,z,I,J) →
    finite_sat_l(w,E) → E ⊆ w → (∃ i, i ∈ E) → keyTapes_sat_l(w,E,O) →
    ∃ G₁ Γ₁, labelAction_sat_l(F,D,V,G₁,Γ₁) ∧ tensorMoves_sat_l(w,P,E,O,B,Φ,Ψ,Γ,Γ₁) ∧
      ∀ H K, labelAction_sat_l(F,D,V,H,K) → tensorMoves_sat_l(w,P,E,O,B,Φ,Ψ,Γ,K) →
        ∀ p ∈ I, labelInvariant_sat_l(K,p) →
          (∀ Ξ, denseBases_sat_l(w,P,F,z,B,R,Γ,Ξ) →
            ∃ θ ∈ Ξ, ∃ x ∈ I, entry_sat_l(x,p,V) ∧ inLift_sat_l(D,V,z,Φ,Ψ,θ,x) ∧
              labelInvariant_sat_l(K,x)) ∧
          ∀ Δ W Θ, productBases_sat_l(w,P,F,z,B,R,Γ,Δ,W,Θ) →
            fixedRectangle_sat_l(D,V,z,I,Φ,Ψ,Δ,Θ,K,p)⟫

theoremₛ finite_continuity (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    FiniteContinuity_d pairs := by
  intro w P X F Y L z B R b G Γ D V I J Φ Ψ E O hw py cart fam alg pos rep
    present part small sub ne keys
  obtain_dep ⟨U,grp⟩ := spatial_group Z hw py cart fam
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,stage⟩ := present
  obtain_dep ⟨G₁,Γ₁,up,moves⟩ := tensor_stage Z hw py enum onto stage part cart fam grp alg pos rep
    small keys.1
  refine ⟨G₁,Γ₁,up,moves,?_⟩
  intro H K act tensor p hp inv
  constructor
  · intro Ξ den
    exact (tensor_fixed Z hw py enum onto stage part cart fam grp alg pos rep small sub ne keys
      act tensor (Δ := Γ) (W' := Γ) (Θ := Γ) (Or.inl den) hp inv).1 den
  intro Δ W Θ legs
  exact (tensor_fixed Z hw py enum onto stage part cart fam grp alg pos rep small sub ne keys
    act tensor (Ξ := Γ) (Or.inr legs) hp inv).2 legs

def finiteContinuity : Sentence := ⟨finiteContinuity_m,finiteContinuity_m_freeClosed⟩

theoremₛ derives_finiteContinuity : Derives ZFC finiteContinuity := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (finiteContinuity_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (finite_continuity z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
