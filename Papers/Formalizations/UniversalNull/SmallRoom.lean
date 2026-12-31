import Formalizations.UniversalNull.RoomProduct
import Formalizations.UniversalNull.RoomRandom

/-! Use a single injection into k for high-rank data at all diagrams. The displayed Boolean algebras are actual sets with their original order and zero. -/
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
open Forest Insertion Samples BooleanZF Compression Support
open RandomInput Samples.Pricing
variable {Γ Δ Ω Θ Ξ Φ Ψ : M.Domain}
    (ia : M.IsInfiniteCardinal pairs w a) (sk : Ground.Level_d pairs a k)
    (ik : M.IsInfiniteCardinal pairs w k)
open YesMetaZFC.SetTheory.InnerModel

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate SmallRoom_d / smallRoom_m () bound in M using I₀ :=
  ⟪∀ w P u a k Γ, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    (∀ x, ¬ x ∈ u) → Ground.level_sat_l(w,a) → Ground.level_sat_l(a,k) → h_sat_l(k,Γ) →
    ∃ Ξ r, room_sat_l(w,P,u,a,k,Γ,Ξ) ∧ Formula.satisfies_isInjectionFromTo_iff(r,Ξ,k) ∧
      (∀ U L σ E J c, BooleanZF.cba_sat_l(U,L,u) → U ⊆ Ξ →
        Formula.satisfies_cardinalLessOrEqual_iff(U,a) → probability_sat_l(w,U,L,u,σ) →
        positiveCarrier_sat_l(U,L,u,E,J,c) →
        ∃ K B A T t W C S y f H O G N l Ψ Φ ι τ,
        randomStage_sat_l(w,P,E,J,c,K,B,u,A,T,t,W,C,S,y,f,H,O,G,N,l,Ψ,Φ) ∧
        H ∈ Ξ ∧ H ⊆ Ξ ∧ O ∈ Ξ ∧ ι ∈ Ξ ∧ Formula.satisfies_cardinalLessOrEqual_iff(H,a) ∧
        BooleanZF.cbh_sat_l(U,L,u,H,O,u,ι) ∧
        (∀ i j x, entry_sat_l(i,x,ι) → entry_sat_l(j,x,ι) → Formula.satisfies_extensionalEq_iff_eq(i,j)) ∧
        (∀ i x, entry_sat_l(i,x,Φ) ↔ i ∈ E ∧ entry_sat_l(i,x,ι)) ∧
        paidLeg_sat_l(w,U,L,u,H,O,u,ι) ∧ extendsPrices_sat_l(w,U,L,u,H,O,u,ι) ∧
        probability_sat_l(w,H,O,u,τ) ∧ marginal_sat_l(ι,σ,τ) ∧
        randomFamily_sat_l(w,U,L,u,E,Φ,Ψ,H,O,u,ι)) ∧
      ∀ D W A R z C S f A₁ R₁ z₁ Q N l X T j m B H o E F Ψ h α Φ g β G σ,
        BooleanZF.cba_sat_l(A,R,z) → positivePart_sat_l(A,R,z,C,S) →
        BooleanZF.cba_sat_l(A₁,R₁,z₁) → positivePart_sat_l(A₁,R₁,z₁,Q,N) →
        A ⊆ Ξ → A₁ ⊆ Ξ → Formula.satisfies_cardinalLessOrEqual_iff(A,a) →
        Formula.satisfies_cardinalLessOrEqual_iff(A₁,a) →
        productStage_sat_l(D,W,A,R,z,C,S,f,A₁,R₁,z₁,Q,N,l,X,T,j,m,B,H,o,E,F,Ψ,h,α,Φ,g,β,G) →
        Formula.satisfies_isRelation_iff(H) → probability_sat_l(w,B,H,o,σ) →
        B ∈ Ξ ∧ B ⊆ Ξ ∧ H ∈ Ξ ∧ h ∈ Ξ ∧ g ∈ Ξ ∧ Formula.satisfies_cardinalLessOrEqual_iff(B,a)⟫

theoremₛ small_room (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    SmallRoom_d pairs := by
  intro w P u a k Γ hw py empty sa sk layer
  have ia : M.IsInfiniteCardinal pairs w a :=
    ⟨sa.1.1,CantorMass.inc Z (sa.1.1.1.transitive.memberSubset sa.1.2.1)⟩
  obtain_dep ⟨Ξ,room⟩ := make_room Z hw ia sk P u (hereditary_codes Z hw ia sk layer)
  obtain_dep ⟨r,code⟩ := room.2.1
  refine ⟨Ξ,r,room,code,?_,?_⟩
  · intro U L σ E J c
    exact room_random Z hw py ia room enum onto sa empty
  intro D W A R z C S f A₁ R₁ z₁ Q N l X T j m B H o E F Ψ h α Φ g β G σ
  exact room_product Z hw ia room sa

def smallRoom : Sentence := ⟨smallRoom_m,smallRoom_m_freeClosed⟩

theoremₛ derives_smallRoom : Derives ZFC smallRoom := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (smallRoom_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (small_room z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
