import Formalizations.UniversalNull.KeyDescent
import Formalizations.UniversalNull.FixedSection
import Formalizations.UniversalNull.FixedClosed
import Formalizations.UniversalNull.ClosedAlgebra

/-! Use the literal inclusion of the fixed algebra. For every disjoint
remaining key, its commuting moves project compression to that inclusion. -/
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
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ G₀ F₀ k₀ D₀ V₀ Φ₀ Ψ₀ I₀ J₀ Δ₄ : M.Domain}
    (bs₀ : BooleanStage_d pairs B₀ R₀)
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ z A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀)
    (pos : PositivePart_d M D₀ V₀ z I₀ J₀)
    (path : InputPath_d pairs D₀ V₀ z Φ₀ Ψ₀ D V z Φ Ψ Δ g)
    (leg : ProjectSection_d pairs I J I₀ J₀ q Δ₄)
    (res : ∀ i j, ent i j Δ₄ → ent i j g)
variable (grid : Prefix.Bits_d M w L O o e)
variable {α₁ : M.Domain}
open Prefix
variable {Γ Γ₁ π i₁ j₁ k₁ u₂ v₂ : M.Domain}
variable {Γ₀ : M.Domain}
variable (ps : ProjectSection_d pairs B R B₀ R₀ π Δ)
    (exactLeg : ∀ i j, ent i j Δ₄ ↔ M.mem i I₀ ∧ ent i j g)
open Support

variable (M : Structure.{u}) in
set_predicate CommutingKey_d / commutingKey_m (w P Y T o G Γ i) in M :=
  ⟪∀ σ γ, entry_sat_l(σ,γ,Γ) → localOnly_sat_l(w,P,i,σ) →
    aut_sat_l(Y,T,o,γ) ∧ ∀ τ ∈ G, ∀ x y u v,
      entry_sat_l(x,y,γ) → entry_sat_l(x,u,τ) → entry_sat_l(u,v,γ) → entry_sat_l(y,v,τ)⟫

theoremₛ fixed_preserves_key (act : Action_d pairs Y T G Q)
    (small : PositivePart_d M Q T o B₀ R₀)
    (id : ∀ p x, ent p x Δ ↔ M.mem p B₀ ∧ x = p)
    (comm : CommutingKey_d M w P Y T o G Γ₁ i) : PreservesKey_d M w P Γ₁ i Δ := by
  intro σ γ sg loc p x y px xy
  obtain ⟨hp,rfl⟩ := (id _ _).mp px
  obtain ⟨aut,move⟩ := comm _ _ sg loc
  obtain ⟨hQ,nz⟩ := (small.1 _).mp hp
  have fix := ((act.2.2.2.2 _).mp hQ).2
  refine ⟨y,xy,(id _ _).mpr ⟨(small.1 _).mpr ⟨?_,mt (aut.zero _ _ xy).mpr nz⟩,rfl⟩⟩
  exact (act.2.2.2.2 _).mpr ⟨(aut.domain _ _ xy).2,
    fun τ ht => move _ ht _ _ _ _ xy (fix τ ht) xy⟩

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate CompressionFixed_d / compressionFixed_m () bound in M using Λ :=
  ⟪∀ w P Y L o B R b K H z A T t W C S c f D V F E k Ψ Φ I J G Q Γ,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    BooleanZF.cba_sat_l(Y,L,o) → positivePart_sat_l(Y,L,o,B,R) →
    randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
    positivePart_sat_l(D,V,z,I,J) → Support.action_sat_l(Y,L,G,Q) →
    BooleanZF.cba_sat_l(Q,L,o) ∧
    ∀ B₀ R₀, positivePart_sat_l(Q,L,o,B₀,R₀) →
    ∃ π Δ, projectSection_sat_l(B,R,B₀,R₀,π,Δ) ∧
      (∀ p x, entry_sat_l(p,x,Δ) ↔ p ∈ B₀ ∧ Formula.satisfies_extensionalEq_iff_eq(x,p)) ∧
      ∀ i ∈ w, commutingKey_sat_l(w,P,Y,L,o,G,Γ,i) →
        compressKey_sat_l(w,P,B,D,V,Φ,Ψ,I,Γ,i) →
        ∀ b₀ K₃ H₀ A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀ I₀ J₀,
          randomStage_sat_l(w,P,B₀,R₀,b₀,K₃,H₀,z,A₀,T₀,t₀,W₀,C₀,S₀,c₀,f₀,D₀,V₀,F₀,G₀,k₀,Ψ₀,Φ₀) →
          positivePart_sat_l(D₀,V₀,z,I₀,J₀) → compressKey_sat_l(w,P,B₀,D₀,V₀,Φ₀,Ψ₀,I₀,Γ,i)⟫

theoremₛ compression_fixed (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    CompressionFixed_d pairs := by
  intro w P Y L o B R b K H z A T t W C S c f D V F E k Ψ Φ I J G Q Γ hw py alg base stage part act
  refine ⟨closed_algebra Z alg (fixed_closed Z alg act),?_⟩
  intro B₀ R₀ small
  obtain_dep ⟨π,Δ,pr,sec,_,id⟩ := fixed_section Z alg act base small
  refine ⟨π,Δ,⟨pr,sec⟩,id,?_⟩
  intro i _ comm key b₀ K₃ H₀ A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀ I₀ J₀ old pos
  exact descend_key Z hw py enum onto stage part old pos ⟨pr,sec⟩
    (fixed_preserves_key Z act small id comm) key

def compressionFixed : Sentence := ⟨compressionFixed_m,compressionFixed_m_freeClosed⟩

theoremₛ derives_compressionFixed : Derives ZFC compressionFixed := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (compressionFixed_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (compression_fixed z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
