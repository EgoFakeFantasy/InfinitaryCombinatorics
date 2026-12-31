import Formalizations.UniversalNull.AppendCompression
import Formalizations.UniversalNull.FineMajority
import Formalizations.UniversalNull.LaneShield
import Formalizations.UniversalNull.CompressionLoss

/-! Compression after adding a diagonally acted-on full random input.
Choose the cylinder before the supported moves, then restore the deleted region. -/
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

section
variable (Λ : kpair_convention_l.Interpretation M)
set_predicate SpatialLifts_d / spatialLifts_m (w P B R b A T C D V Γ₁ Γ₂ π) in M using Λ :=
  ⟪∀ σ γ, entry_sat_l(σ,γ,Γ₁) →
    (∀ q ∈ B, ∀ p, entry_sat_l(q,p,γ) → p ∈ B) ∧
    ∃ τ H' h l d, entry_sat_l(σ,τ,Γ₂) ∧ idleMotion_sat_l(B,R,b,C,H',D,V,γ,τ) ∧
      RandomInput.admissible_sat_l(w,P,h,l) ∧ check_sat_l(b,h,d) ∧
      RandomInput.namedSpatial_sat_l(B,R,A,T,d,H') ∧ entry_sat_l(σ,h,π)⟫

/-- Either the new input is a whole unary-coded point, or it is the
payload at a specified key. The latter allows restriction to local boxes. -/
set_predicate InputModes_d / inputModes_m (w P π) in M using Λ :=
  ⟪(∀ σ h, entry_sat_l(σ,h,π) → Prefix.unaryAction_sat_l(w,P,σ,h) ∧
      ∃ X n, Prefix.pieces_sat_l(w,P,X,n,σ)) ∨
    (∀ σ h, entry_sat_l(σ,h,π) → ∃ k ∈ w, onKey_sat_l(P,k,σ,h))⟫
end

include hw py in
theoremₛ shield_length (mode : InputModes_d pairs w P π)
    (hi : M.mem i w) (hn : M.mem n w) :
    ∃ d, M.mem d w ∧ ∀ m a U, M.MemberSubset d m → Tube_d M P m a U →
      ∃ v, ∀ A, (∀ x, M.mem x A → ¬ Agree_d M n v x) →
        ∀ σ h, ent σ h π → SupportedAt_d M w P i A σ → ∀ y, M.mem y U → ent y y h := by
  rcases mode with unary|key
  · obtain_dep ⟨d,hd,read⟩ := lane_length Z hw hi hn
    refine ⟨d,hd,?_⟩
    intro m a U dm cyl
    obtain_dep ⟨v,lane⟩ := read m a dm
    refine ⟨v,?_⟩
    intro A off σ h sh supp
    obtain_dep ⟨act,X,j,pieces⟩ := unary _ _ sh
    exact shield_unary Z hw py pieces act supp off cyl lane
  refine ⟨n,hn,?_⟩
  intro m a U nm cyl
  refine ⟨a,?_⟩
  intro A off σ h sh supp
  obtain_dep ⟨k,hk,act⟩ := key _ _ sh
  exact shield_key hk act supp off nm cyl

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate CompressionDiagonal_d / compressionDiagonal_m () bound in M using Λ :=
  ⟪∀ w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J
      b₂ K₂ H₂ A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂ I₂ J₂,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    booleanStage_sat_l(B,R) → randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
    positivePart_sat_l(D,V,z,I,J) →
    randomStage_sat_l(w,P,I,J,b₂,K₂,H₂,z,A₂,T₂,t₂,W₂,C₂,S₂,c₂,f₂,D₂,V₂,F₂,E₂,k₂,Ψ₂,Φ₂) →
    positivePart_sat_l(D₂,V₂,z,I₂,J₂) →
    ∀ Γ₁ Γ₂ π, compresses_sat_l(w,P,B,D,V,Φ,Ψ,I,Γ₁) →
      inputModes_sat_l(w,P,π) → spatialLifts_sat_l(w,P,B,R,b,A,T,C,D,V,Γ₁,Γ₂,π) →
      compresses_sat_l(w,P,I,D₂,V₂,Φ₂,Ψ₂,I₂,Γ₂)⟫

theoremₛ compression_diagonal (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    CompressionDiagonal_d pairs := by
  intro w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J
    b₂ K₂ H₂ A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂ I₂ J₂ hw py bs stage part stage₂ part₂
    Γ₁ Γ₂ π old mode lifts X hx i hi U cu ne δ hd
  obtain_dep ⟨n,hn,dn,large⟩ := room_to_shrink Z hw py cu ne hd
  obtain_dep ⟨d,dd,len⟩ := shield_length Z hw py mode hi hn
  obtain ⟨xd,nz⟩ := (part.1 _).mp hx
  obtain_dep ⟨q,m,a,H',hq,hm,dm,ha,cyl,wit⟩ := fine_majority Z hw py enum onto stage xd nz dd
  obtain_dep ⟨v,shield⟩ := len _ _ _ dm cyl
  obtain_dep ⟨U₀,U₁,cut,cu₀,cu₁,nu₀,tiny,off⟩ := shrink_away Z hw py cu hn large v
  have one := stage
  obtain_dep ⟨ord,_⟩ := one
  apply restore_compression Z hw hn dn cut cu₁ tiny
  apply append_compression Z hw py enum onto bs stage part stage₂ part₂ hx hi cu₀
    (H₁ := H') ⟨m,hm,a,ha,cyl⟩ _ _ (old q hq i hi U₀ cu₀ nu₀ n hn)
  · exact fun r hr rq => ⟨r,hr,ord.refl _ hr,witness_down ord hq hr rq wit⟩
  intro σ γ sg supp
  obtain_dep ⟨pos,τ,H₀,h,l,c₀,st,motion,adm,cf,named,sh⟩ := lifts _ _ sg
  exact ⟨pos _ hq,τ,H₀,h,l,c₀,st,motion,adm,cf,named,shield _ off _ _ sh supp⟩

def compressionDiagonal : Sentence := ⟨compressionDiagonal_m,compressionDiagonal_m_freeClosed⟩

theoremₛ derives_compressionDiagonal : Derives ZFC compressionDiagonal := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (compressionDiagonal_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (compression_diagonal z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
