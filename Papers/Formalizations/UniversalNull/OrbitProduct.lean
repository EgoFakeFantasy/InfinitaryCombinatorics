import Formalizations.UniversalNull.ProductTruth
import Formalizations.UniversalNull.OrbitState
import Formalizations.UniversalNull.ProductOrbit

/-! Preserve the reverse state, including the two distinct positivity requirements, along a common product. -/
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

open Support

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate ProjectSection_d / projectSection_m (C S P W f I) in M using I₀ :=
  ⟪Insertion.projection_sat_l(C,S,P,W,f) ∧ section_sat_l(C,S,P,W,f,I)⟫

/-- The bottom algebra of the product can be smaller than the algebra of fixed points.
The side of the forcing name only has to pass the rectangle test. -/
set_predicate OrbitProduct_d / orbitProduct_m () bound in M using I₀ :=
  ⟪∀ w A R z C S D V b P W f I g K J U t, Formula.satisfies_isOmega_iff(w) →
    BooleanZF.cba_sat_l(A,R,z) → positivePart_sat_l(A,R,z,C,S) →
    cond_order_sat_l(D,V,D) → b ∈ D → (∀ p ∈ D, entry_sat_l(p,b,V)) →
    cond_order_sat_l(P,W,P) → projectSection_sat_l(C,S,P,W,f,I) →
    projectSection_sat_l(D,V,P,W,g,K) → action_sat_l(A,R,J,U) →
    (∀ i x, entry_sat_l(i,x,I) → x ∈ U) → orbitState_sat_l(w,D,V,b,A,R,z,C,J,I,K,t) →
    ∀ P₀ W₀ f₀ I₁ g₀ K₀ Q N k, cond_order_sat_l(P₀,W₀,P₀) →
    projectSection_sat_l(C,S,P₀,W₀,f₀,I₁) → projectSection_sat_l(D,V,P₀,W₀,g₀,K₀) →
    (∀ i x y, entry_sat_l(i,x,I₁) → entry_sat_l(i,y,K₀) →
      ∃ j, entry_sat_l(j,x,I) ∧ entry_sat_l(j,y,K)) →
    Insertion.projection_sat_l(Q,N,P₀,W₀,k) →
    ∀ B H o E F α Φ β G h J' U' X T c j L l Λ, BooleanZF.cba_sat_l(B,H,o) →
    positivePart_sat_l(B,H,o,E,F) → projectSection_sat_l(E,F,C,S,α,Φ) →
    projectSection_sat_l(E,F,Q,N,β,G) → inclusion_sat_l(A,R,z,B,H,o,h) →
    (∀ x y, x ∈ C → entry_sat_l(x,y,h) → entry_sat_l(x,y,Φ)) →
    tiles_sat_l(P₀,W₀,S,N,f₀,k,α,β) → denseTiles_sat_l(B,H,E,f₀,k,h,G) →
    action_sat_l(B,H,J',U') → orbitMap_sat_l(J,J',h) →
    (∀ q y, entry_sat_l(q,y,G) → y ∈ U') →
    cond_order_sat_l(X,T,X) → c ∈ X → (∀ p ∈ X, entry_sat_l(p,c,T)) →
    projectSection_sat_l(X,T,D,V,j,L) → projectSection_sat_l(X,T,Q,N,l,Λ) →
    tiles_sat_l(P₀,W₀,V,N,g₀,k,j,l) →
    ∀ A₂ R₂ z₂ Y O μ σ ν τ δ ρ, BooleanZF.cba_sat_l(A₂,R₂,z₂) →
    positivePart_sat_l(A₂,R₂,z₂,Y,O) → projectSection_sat_l(E,F,Y,O,μ,σ) →
    projectSection_sat_l(X,T,Y,O,ν,τ) → denseMeets_sat_l(A₂,R₂,Y,O,δ,ρ) →
    onPrincipals_sat_l(δ,Φ,I,σ) → onPrincipals_sat_l(δ,L,K,τ) →
    composite_sat_l(ρ,σ,G) → composite_sat_l(ρ,τ,Λ) →
    Formula.satisfies_isFunctionFromTo_iff(δ,P,Y) → Formula.satisfies_isFunctionFromTo_iff(ρ,Q,Y) →
    ∃ v u, nmap_sat_l(L,t,v) ∧ namedAgreement_sat_l(X,T,c,v,h,u) ∧
      orbitState_sat_l(w,X,T,c,B,H,o,E,J',σ,τ,u)⟫
end

theoremₛ orbit_product (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    OrbitProduct_d pairs := by
  rintro w A R z C S D V b P W f I g K J U t hw alg part od hb top op ⟨left,sec⟩ ⟨right,sct⟩ act
    fix ⟨nt,truth,hits⟩ P₀ W₀ f₀ I₁ g₀ K₀ Q N k op₀ ⟨l₀,s₀⟩ ⟨r₀,t₀⟩ restrict side
    B H o E F α Φ β G h J' U' X T c j L l Λ big pos ⟨pa,sa⟩ ⟨pb,sb⟩ inc onpos low dense
    action orbit sideFix ox hc high ⟨pj,sj⟩ ⟨pl,sl⟩ up A₂ R₂ z₂ Y O μ σ ν τ δ ρ fixed fixpos
    ⟨src,srcSec⟩ ⟨dst,dstSec⟩ tests route₁ route₂ side₁ side₂ dom aux
  have truth₀ : TruthOn_d M D V b I₁ K₀ t := by
    intro i x y ix iy
    obtain_dep ⟨v,vx,vy⟩ := restrict _ _ _ ix iy
    exact truth _ _ _ vx vy
  have fixed₀ i a (ia : ent i a I₁) : M.mem a U := by
    obtain_dep ⟨y,_,iy⟩ := t₀.1.2.2 _ (s₀.1.input_mem_of_pairMember ia)
    obtain_dep ⟨v,va,_⟩ := restrict _ _ _ ia iy
    exact fix _ _ va
  obtain_dep ⟨v,u,J₀,tv,nu,agree,read,guide,carry⟩ := common_charge Z hw l₀ side pa sa sb alg part
    big pos inc onpos op₀ od ox hb top hc high s₀ r₀ t₀ pj sj pl low up nt truth₀ enum onto
  refine ⟨v,u,tv,agree,nu,?_,?_⟩
  · exact product_truth Z hw left pa sa sb alg part big pos inc onpos op od ox hb top hc high
      sec right sct pj sj pl nt truth tv enum onto nu agree read guide carry fixed fixpos src srcSec
      dst dstSec sl tests route₁ route₂ side₁ side₂
      (fun _ _ e => ⟨dom.input_mem_of_pairMember e,dom.output_mem_of_pairMember e⟩)
      (fun _ _ e => ⟨aux.input_mem_of_pairMember e,aux.output_mem_of_pairMember e⟩)
  exact product_orbit_hits Z hw l₀ sb alg part big pos inc op₀ od ox hb top hc high s₀ r₀ t₀
    pj sj pl up nt truth₀ tv enum onto nu agree read guide carry act action orbit fixed₀ sideFix hits dense

def orbitProduct : Sentence := ⟨orbitProduct_m,orbitProduct_m_freeClosed⟩

theoremₛ derives_orbitProduct : Derives ZFC orbitProduct := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (orbitProduct_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 η).mpr (orbit_product z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
