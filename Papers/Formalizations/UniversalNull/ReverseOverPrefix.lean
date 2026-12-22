import Formalizations.UniversalNull.ReverseState

/-! The reverse truth and orbit requirements at birth hold over an arbitrary common prefix. Both columns and all their truth values are read by a single name. -/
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
open Forest Insertion Samples Samples.Pricing Samples.Disintegration Birth BooleanZF
variable {Γ Ψ Φ : M.Domain}
open Support

section
variable (I₀ : kpair_convention_l.Interpretation M)

set_predicate FiniteReading_d / finiteReading_m (B H o Y L z t) in M using I₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(t,B,Y) ∧ entry_sat_l(o,z,t) ∧
    (∀ x y d r s l, entry_sat_l(x,r,t) → entry_sat_l(y,s,t) → entry_sat_l(d,l,t) →
      BooleanZF.meet_sat_d(B,H,x,y,d) → BooleanZF.meet_sat_d(Y,L,r,s,l)) ∧
    ∀ x n r s, entry_sat_l(x,r,t) → entry_sat_l(n,s,t) →
      BooleanZF.imp_sat_l(B,H,x,o,n) → BooleanZF.imp_sat_l(Y,L,r,z,s)⟫

set_predicate ReverseOverPrefix_d / reverseOverPrefix_m () bound in M using I₀ :=
  ⟪∀ w P W A R z C S f I A₁ R₁ z₁ Q N k K X T j l B H o E F Ψ h α Φ g β G
    Y L D V b μ ν u U J U₀ J₁ U₁ Λ O,
    Formula.satisfies_isOmega_iff(w) → cond_order_sat_l(P,W,P) →
    BooleanZF.cba_sat_l(A,R,z) → positivePart_sat_l(A,R,z,C,S) →
    Insertion.projection_sat_l(C,S,P,W,f) → section_sat_l(C,S,P,W,f,I) →
    BooleanZF.cba_sat_l(A₁,R₁,z₁) → positivePart_sat_l(A₁,R₁,z₁,Q,N) →
    Insertion.projection_sat_l(Q,N,P,W,k) → section_sat_l(Q,N,P,W,k,K) →
    productStage_sat_l(P,W,A,R,z,C,S,f,A₁,R₁,z₁,Q,N,k,X,T,j,l,B,H,o,E,F,Ψ,h,α,Φ,g,β,G) →
    BooleanZF.cba_sat_l(Y,L,o) → positiveCarrier_sat_l(Y,L,o,D,V,b) →
    FiniteReading_d(A,R,z,Y,L,o,μ) → FiniteReading_d(A₁,R₁,z₁,Y,L,o,ν) →
    Insertion.projection_sat_l(D,V,C,S,u) → section_sat_l(D,V,C,S,u,U) →
    (∀ x y, entry_sat_l(x,y,U) ↔ x ∈ C ∧ entry_sat_l(x,y,μ)) →
    (∀ i x q y, entry_sat_l(i,x,I) → entry_sat_l(i,q,K) → entry_sat_l(x,y,μ) → entry_sat_l(q,y,ν)) →
    (∀ x y v, entry_sat_l(x,v,ν) → entry_sat_l(y,v,ν) → Formula.satisfies_extensionalEq_iff_eq(x,y)) →
    action_sat_l(A,R,J,U₀) → (∀ p ∈ C, p ∈ U₀ ↔ ∃ i, entry_sat_l(i,p,I)) →
    tileAction_sat_l(w,X,T,B,H,j,l,J,h,G,g,J₁,U₁,Λ) →
    (∀ q d, entry_sat_l(q,d,O) ↔ q ∈ Q ∧ entry_sat_l(q,d,ν)) →
    ∃ t s, FiniteReading_d(B,H,o,Y,L,o,t) ∧
      (∀ x y p, entry_sat_l(x,y,h) → entry_sat_l(x,p,μ) → entry_sat_l(y,p,t)) ∧
      (∀ q d v, entry_sat_l(q,d,g) → entry_sat_l(q,v,ν) → entry_sat_l(d,v,t)) ∧
      readsBoolean_sat_l(w,D,V,b,B,H,o,t,s,L) ∧ orbitState_sat_l(w,D,V,b,B,H,o,E,J₁,G,O,s)⟫
end

theoremₛ finite_reading : FiniteReading_d pairs B H o Y L z t ↔ Bh_d pairs B H o Y L z t :=
  ⟨fun v => ⟨v.1,v.2.1,v.2.2.1,v.2.2.2⟩,fun g => ⟨g.function,g.zero,g.meet,g.neg⟩⟩

theoremₛ reverse_over_prefix (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ReverseOverPrefix_d pairs := by
  intro w P W A R z C S f I A₁ R₁ z₁ Q N k K X T j l B H o E F Ψ h α Φ g β G
    Y L D V b μ ν u U J U₀ J₁ U₁ Λ O hw op alg part left sec qbase qpos side sct stage
    big pos one two pr sc col same mono act full motion test
  obtain_dep ⟨t,s,ev,ok⟩ := reverse_state Z hw op alg part left sec qbase qpos side sct stage
    big pos ((finite_reading Z).mp one) ((finite_reading Z).mp two)
    pr sc col same mono act full motion test enum onto
  exact ⟨t,s,(finite_reading Z).mpr ev,ok⟩

def reverseOverPrefix : Sentence := ⟨reverseOverPrefix_m,reverseOverPrefix_m_freeClosed⟩

theoremₛ derives_reverseOverPrefix : Derives ZFC reverseOverPrefix := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (reverseOverPrefix_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (reverse_over_prefix z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
