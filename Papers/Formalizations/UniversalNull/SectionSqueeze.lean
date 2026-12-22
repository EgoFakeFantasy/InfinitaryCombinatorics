import Formalizations.UniversalNull.BoxSqueeze
import Formalizations.UniversalNull.ActualCharge

/-! Dense tests determine section identities for a whole random table. The comparison may be a merely finitely additive state on another Boolean algebra. The two masks may differ. -/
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

open Samples Samples.Pricing Samples.Disintegration Forest Insertion BooleanZF RandomInput

section
variable (L₀ : M.Models ZF)
local_alias "kp₀" => kpair_interpretation_l M (And.left L₀) (KP.exists_pair (ZF.modelsKP L₀))

set_predicate SectionSqueeze_d / sectionSqueeze_m () bound in M using kp₀,L₀,L₀.1 :=
  ⟪∀ w P B R b K H z A T t W C S c f D V F E k Ψ Φ Q X,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
    actualTable_sat_l(w,B,R,b,W,t,A,T,D,F,z,V,K,Q,X) →
    ∃ u, namedCharge_sat_l(w,B,R,b,D,V,z,u) ∧ truthDigits_sat_l(w,B,R,b,u,D,K,X) ∧
    ∀ Y L o Z₀ N O h g a p, BooleanZF.cba_sat_l(Y,L,o) → BooleanZF.cba_sat_l(Z₀,N,O) →
      BooleanZF.cbh_sat_l(Y,L,o,D,V,z,h) → a ∈ D → p ∈ Z₀ →
      Formula.satisfies_isFunctionFromTo_iff(g,Y,Z₀) → entry_sat_l(o,O,g) →
      (∀ x y d r s t, entry_sat_l(x,r,g) → entry_sat_l(y,s,g) → entry_sat_l(d,t,g) →
         BooleanZF.meet_sat_d(Y,L,x,y,d) → BooleanZF.meet_sat_d(Z₀,N,r,s,t)) →
      (∀ x n r s, entry_sat_l(x,r,g) → entry_sat_l(n,s,g) →
         BooleanZF.imp_sat_l(Y,L,x,o,n) → BooleanZF.imp_sat_l(Z₀,N,r,O,s)) →
      ∃ j i, boxArrow_sat_l(Y,D,V,h,a,j) ∧ boxArrow_sat_l(Y,Z₀,N,g,p,i) ∧
        ∀ v G, namedCharge_sat_l(w,B,R,b,Z₀,N,O,v) → G ⊆ Y →
          stableMeets_sat_l(Y,L,G) → refinesPositive_sat_l(Y,L,o,G) →
          (∀ x, BooleanZF.bsup_sat_l(Y,L,Y,x) → matchesAt_sat_l(B,R,b,u,v,j,i,x)) →
          (∀ x ∈ G, matchesAt_sat_l(B,R,b,u,v,j,i,x)) →
          ∀ x ∈ Y, matchesAt_sat_l(B,R,b,u,v,j,i,x)⟫
end

theoremₛ section_squeeze (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    SectionSqueeze_d zf := by
  intro w P B R b K H z A T t W C S c f D V F E k Ψ Φ Q X hw py stage table
  obtain_dep ⟨u,nu,truth,ct⟩ := actual_charge Z hw py stage table enum onto
  obtain_dep ⟨ord,hb,top,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_⟩ := stage
  refine ⟨u,nu,truth,?_⟩
  intro Y L o Z₀ N O h g a p alg bg emb ha hp fg bot meet neg
  have back : Bh_d pairs Y L o Z₀ N O g := ⟨fg,bot,meet,neg⟩
  obtain_dep ⟨j,box⟩ := box_arrow Z ba emb.toBh_d ha
  obtain_dep ⟨i,test⟩ := box_arrow Z bg back hp
  refine ⟨j,i,box,test,?_⟩
  intro v G nv sub closed dense unit same x hx
  exact box_squeeze Z hw alg ord enum onto hb top ba nu ha box bg nv back hp test emb ct
    sub closed dense unit same hx

def sectionSqueeze : Sentence := ⟨sectionSqueeze_m,sectionSqueeze_m_freeClosed⟩

theoremₛ derives_sectionSqueeze : Derives ZFC sectionSqueeze := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (sectionSqueeze_sat_l (ZFC.models_zf_l z) η).mpr (section_squeeze z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
