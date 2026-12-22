import Formalizations.UniversalNull.ChargeLimit
import Formalizations.UniversalNull.CarryMap

/-! A directed extension keeps every earlier hit. On the common complete algebra it suffices to inherit truth on a dense family of events. -/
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
open Samples.Average

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate EarlierCharge_d / earlierCharge_m (w D V b A R z t X T Y H u j l h v F) in M using I₀ :=
  ⟪cond_order_sat_l(D,V,D) ∧ b ∈ D ∧ (∀ r ∈ D, entry_sat_l(r,b,V)) ∧ BooleanZF.cba_sat_l(A,R,z) ∧
    namedCharge_sat_l(w,D,V,b,A,R,z,t) ∧ inclusion_sat_l(A,R,z,Y,H,u,h) ∧
    Insertion.projection_sat_l(X,T,D,V,j) ∧ section_sat_l(X,T,D,V,j,l) ∧
    nmap_sat_l(l,t,v) ∧ entry_sat_l(h,v,F)⟫

set_predicate InheritedEvent_d / inheritedEvent_m (w X T Y H u F y q) in M using I₀ :=
  ⟪∃ D V b A R z t j l h v x p, earlierCharge_sat_l(w,D,V,b,A,R,z,t,X,T,Y,H,u,j,l,h,v,F) ∧
    entry_sat_l(x,y,h) ∧ entry_sat_l(p,q,l) ∧ carriesAt_sat_l(D,V,b,A,R,t,x,p)⟫

set_predicate ReadingLimit_d / readingLimit_m () bound in M using I₀ :=
  ⟪∀ w X T c Y H u F B L o P W E J f I g K,
    Formula.satisfies_isOmega_iff(w) → cond_order_sat_l(X,T,X) → c ∈ X →
    (∀ q ∈ X, entry_sat_l(q,c,T)) → BooleanZF.cba_sat_l(Y,H,u) →
    chargeSystem_sat_l(w,X,T,c,Y,H,u,F) →
    BooleanZF.cba_sat_l(B,L,o) → positivePart_sat_l(B,L,o,P,W) → positivePart_sat_l(Y,H,u,E,J) →
    Insertion.projection_sat_l(E,J,P,W,f) → section_sat_l(E,J,P,W,f,I) →
    Insertion.projection_sat_l(X,T,P,W,g) → section_sat_l(X,T,P,W,g,K) →
    (∀ a ∈ P, ∃ i ∈ P, entry_sat_l(i,a,W) ∧ ∀ y q, entry_sat_l(i,y,I) → entry_sat_l(i,q,K) →
      inheritedEvent_sat_l(w,X,T,Y,H,u,F,y,q)) →
    ∃ s, namedCharge_sat_l(w,X,T,c,Y,H,u,s) ∧
      (∀ h v, entry_sat_l(h,v,F) → namedAgreement_sat_l(X,T,c,v,h,s)) ∧
      (∀ D V b A R z t j l h v, earlierCharge_sat_l(w,D,V,b,A,R,z,t,X,T,Y,H,u,j,l,h,v,F) →
        sameHits_sat_l(D,V,b,t,X,T,c,s,j,h)) ∧ truthOn_sat_l(X,T,c,I,K,s)⟫
end

theoremₛ reading_limit (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ReadingLimit_d pairs := by
  intro w X T c Y H u F B L o P W E J f I g K hw ox hc high ba sys fixed pp part left sec right sct dense
  obtain_dep ⟨s,nu,all⟩ := charge_limit Z hw ox ba hc high enum onto sys
  have hits D V b A R z t j l h v (src : EarlierCharge_d pairs w D V b A R z t X T Y H u j l h v F) :
      SameHits_d M D V b t X T c s j h := by
    obtain_dep ⟨od,hb,top,_,nt,inc,proj,lift,nmap,hv⟩ := src
    exact same_hits Z hw od hb top enum onto nt ox hc high inc proj lift nu nmap (all _ _ hv)
  refine ⟨s,nu,all,hits,carried_dense Z ox hc high enum onto nu part left sec right sct fixed pp ?_⟩
  intro a ha
  obtain_dep ⟨i,hi,ia,inheritAt⟩ := dense _ ha
  refine ⟨i,hi,ia,?_⟩
  intro y q iy iq
  obtain_dep ⟨D,V,b,A,R,z,t,j,l,h,v,x,p,src,xy,pq,car⟩ := inheritAt _ _ iy iq
  have map := hits _ _ _ _ _ _ _ _ _ _ _ src
  obtain_dep ⟨od,hb,top,alg,nt,inc,proj,lift,_⟩ := src
  exact carry_map Z hw od alg hb top enum onto nt ox hc high ba inc proj lift nu map xy pq car

def readingLimit : Sentence := ⟨readingLimit_m,readingLimit_m_freeClosed⟩

theoremₛ derives_readingLimit : Derives ZFC readingLimit := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (readingLimit_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 η).mpr (reading_limit z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
