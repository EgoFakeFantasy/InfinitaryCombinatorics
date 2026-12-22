import Formalizations.UniversalNull.LargerRates
import Formalizations.UniversalNull.SectionRates
import Formalizations.UniversalNull.FibreName

/-! Use the actual surviving quotient as the domain of each state name. Rates on surviving conditions are compared as real numbers. -/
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
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
open Mesh

section
variable (M : Structure.{u})
set_predicate Agrees_d / agrees_m (H L K) in M :=
  ⟪∀ x y r, entry_sat_l(x,y,L) → entry_sat_l(x,r,H) →
    ∃ s, entry_sat_l(y,s,K) ∧ valueEq_sat_l(r,s)⟫
set_predicate Agreement_d / agreement_m (K H L) bound in M :=
  ⟪agrees_sat_l(H,L,K)⟫
end

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate RatedOn_d / ratedOn_m (w X S H) in M using I₀ :=
  ⟪∃ V, restricted_sat_l(X,S,V) ∧ cond_order_sat_l(X,V,X) ∧ rating_sat_l(w,X,V,H)⟫
set_predicate RateTest_d / rateTest_m (H X S w) bound in M using I₀ :=
  ⟪RatedOn_d(w,X,S,H)⟫
set_predicate ExtendTest_d / extendTest_m (K H L X S w) bound in M using I₀ :=
  ⟪RatedOn_d(w,X,S,K) ∧ agrees_sat_l(H,L,K)⟫
end

section
variable (M : Structure.{u})
set_predicate NamedRate_d / namedRate_m (w D V b C S f t) in M :=
  ⟪name_sat_l(D,t) ∧ (∀ p i, entry_sat_l(p,i,f) → p ∈ C) ∧
    ∃ X s k, fibreName_sat_l(D,b,f,X) ∧ check_sat_l(b,S,s) ∧ check_sat_l(b,w,k) ∧
      force_all_anchor_sat_l[⟨rateTest_m,rateTest_m_freeClosed⟩] (rowₛ[t,X,s,k],D,V,D)⟫
set_predicate NamedAgreement_d / namedAgreement_m (D V b t L u) in M :=
  ⟪name_sat_l(D,t) ∧ name_sat_l(D,u) ∧ ∃ l, check_sat_l(b,L,l) ∧
    force_all_anchor_sat_l[⟨agreement_m,agreement_m_freeClosed⟩] (rowₛ[u,t,l],D,V,D)⟫
end

theoremₛ rated_real (rate : RatedOn_d pairs w X S H) (xr : ent x r H) : UnitReal_d pairs w r := by
  obtain_dep ⟨_,_,_,r⟩ := rate
  exact rating_real Z r xr

theoremₛ rated_total (rate : RatedOn_d pairs w X S H) (hx : M.mem x X) : ∃ r, ent x r H := by
  obtain_dep ⟨_,_,ord,r⟩ := rate
  exact rating_total Z ord r hx

include Z in
theoremₛ value_agreement (hr : UnitReal_d pairs w r) (hs : UnitReal_d pairs w s)
    (ht : UnitReal_d pairs w t) (rs : ValueEq_d M r s) (st : ValueEq_d M s t)
    (hw : M.IsOmega w) : ValueEq_d M r t :=
  ⟨value_trans Z hr hs ht rs.1 st.1 hw,value_trans Z ht hs hr st.2 rs.2 hw⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
