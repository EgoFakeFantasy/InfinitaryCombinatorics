import Formalizations.UniversalNull.RectangleHit

/-! Preservation of a state under a common product, including the exact forcing criterion on all old-by-new rectangles. -/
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

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate RectangleReading_d / rectangleReading_m (D V b t X T c u B H h G j l N) in M using I₀ :=
  ⟪∀ x y q d a p s r, entry_sat_l(x,y,h) → entry_sat_l(q,d,G) →
    BooleanZF.meet_sat_d(B,H,y,d,a) → entry_sat_l(p,s,j) → entry_sat_l(p,r,l) →
    (chargeAt_sat_l(X,T,c,u,a,p) ↔ chargeAt_sat_l(D,V,b,t,x,s) ∧ entry_sat_l(r,q,N))⟫

set_predicate ProductCharge_d / productCharge_m () bound in M using I₀ :=
  ⟪∀ w P W A R z C S f I D V b g K t, Formula.satisfies_isOmega_iff(w) →
    cond_order_sat_l(P,W,P) → BooleanZF.cba_sat_l(A,R,z) → positivePart_sat_l(A,R,z,C,S) →
    Insertion.projection_sat_l(C,S,P,W,f) → section_sat_l(C,S,P,W,f,I) →
    cond_order_sat_l(D,V,D) → b ∈ D → (∀ p ∈ D, entry_sat_l(p,b,V)) →
    Insertion.projection_sat_l(D,V,P,W,g) → section_sat_l(D,V,P,W,g,K) →
    namedCharge_sat_l(w,D,V,b,A,R,z,t) → truthOn_sat_l(D,V,b,I,K,t) →
    ∀ A₁ R₁ z₁ Q N k B H o E F α Φ β G h, BooleanZF.cba_sat_l(A₁,R₁,z₁) →
    positivePart_sat_l(A₁,R₁,z₁,Q,N) → Insertion.projection_sat_l(Q,N,P,W,k) →
    BooleanZF.cba_sat_l(B,H,o) → positivePart_sat_l(B,H,o,E,F) →
    Insertion.projection_sat_l(E,F,C,S,α) → section_sat_l(E,F,C,S,α,Φ) →
    Insertion.projection_sat_l(E,F,Q,N,β) → section_sat_l(E,F,Q,N,β,G) →
    tiles_sat_l(P,W,S,N,f,k,α,β) → inclusion_sat_l(A,R,z,B,H,o,h) →
    (∀ x y, x ∈ C → entry_sat_l(x,y,h) → entry_sat_l(x,y,Φ)) →
    ∀ X T c j L l Λ, cond_order_sat_l(X,T,X) → c ∈ X → (∀ p ∈ X, entry_sat_l(p,c,T)) →
    Insertion.projection_sat_l(X,T,D,V,j) → section_sat_l(X,T,D,V,j,L) →
    Insertion.projection_sat_l(X,T,Q,N,l) → section_sat_l(X,T,Q,N,l,Λ) →
    tiles_sat_l(P,W,V,N,g,k,j,l) →
    ∃ v u J, nmap_sat_l(L,t,v) ∧ namedCharge_sat_l(w,X,T,c,B,H,o,u) ∧
      namedAgreement_sat_l(X,T,c,v,h,u) ∧ sideGuide_sat_l(l,G,J) ∧ namedCarry_sat_l(X,T,c,B,H,J,u) ∧
      rectangleReading_sat_l(D,V,b,t,X,T,c,u,B,H,h,G,j,l,N)⟫
end

theoremₛ product_charge (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ProductCharge_d pairs := by
  intro w P W A R z C S f I D V b g K t hw op alg part left sec od hb top right sct nt truth
    A₁ R₁ z₁ Q N k B H o E F α Φ β G h base qpos side big pos pa sa pb sb low inc onpos
    X T c j L l Λ ox hc high pj sj pl sl up
  obtain_dep ⟨v,u,J,tv,nu,ag,read,guide,carry⟩ := common_charge Z hw left side pa sa sb alg part big
    pos inc onpos op od ox hb top hc high sec right sct pj sj pl low up nt truth enum onto
  have oq := part_order Z base (fun _ h => h) qpos
  refine ⟨v,u,J,tv,nu,ag,read,carry,?_⟩
  intro x y q d a p s r xy qd m ps pr
  exact rectangle_hit_iff Z hw pb sb big pos inc od ox hb top hc high pj sj pl nt tv enum onto
    nu ag read guide carry oq sl base qpos xy qd m ps pr

def productCharge : Sentence := ⟨productCharge_m,productCharge_m_freeClosed⟩

theoremₛ derives_productCharge : Derives ZFC productCharge := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (productCharge_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 η).mpr (product_charge z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
