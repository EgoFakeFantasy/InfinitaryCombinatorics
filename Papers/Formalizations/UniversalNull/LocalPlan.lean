import Formalizations.UniversalNull.PointMaps
import Formalizations.UniversalNull.RateOver
import Formalizations.UniversalNull.DenseForward
import Formalizations.UniversalNull.FactorOver

/-! A concrete presentation in the bottom extension. The two dense maps identify raw quotients with the two positive algebras. The last two clauses concern the old column only. -/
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
set_predicate LocalPlan_d / localPlan_m (w U T C S P O J H D V b A R a f k h F) in M using I₀ :=
  ⟪cond_order_sat_l(D,V,D) ∧ b ∈ D ∧ (∀ i ∈ D, entry_sat_l(i,b,V)) ∧
    cond_order_sat_l(A,R,A) ∧ a ∈ A ∧ (∀ x ∈ A, entry_sat_l(x,a,R)) ∧
    Insertion.projection_sat_l(A,R,D,V,f) ∧ pointMap_sat_l(U,T,D,V,b,k) ∧
    pointMap_sat_l(C,S,A,R,a,h) ∧
    (∀ u x, entry_sat_l(u,x,H) ↔ ∃ i y j, entry_sat_l(u,i,k) ∧ entry_sat_l(x,y,h) ∧
       entry_sat_l(y,j,f) ∧ entry_sat_l(j,i,V)) ∧
    (∀ p ∈ P, ∀ x, entry_sat_l(p,x,J) → ∃ y, entry_sat_l(x,y,h) ∧
       entry_sat_l(p,y,F) ∧ entry_sat_l(y,b,f)) ∧
    ∀ K, rating_sat_l(w,P,O,K) → ∃ r t, check_sat_l(b,K,r) ∧ namedRate_sat_l(w,D,V,b,A,R,f,t) ∧
      namedAgreement_sat_l(D,V,b,r,F,t)⟫
end


open Samples.Pricing
variable (plan : LocalPlan_d pairs w U T C S P O J H D V b A R a f k h F)
    (ou : Cond_order_d M U T U) (oc : Cond_order_d M C S C)
    {Γ : M.Domain → Prop} (gg : Generic_d M U T U Γ)

include plan in
theoremₛ local_rows : ClosedRows_d M U T C S H := by
  obtain ⟨od,_,top,oa,_,roof,pr,km,hm,rows,_⟩ := plan
  exact closed_projection Z oa pr ((point_map_iff Z oa roof).mp hm).2 od
    ((point_map_iff Z od top).mp km).2 rows

include plan gg in
theoremₛ local_column (hp : M.mem p P) (px : ent p x J) :
    SurvivesRows M C S H Γ x := by
  obtain ⟨od,hb,top,oa,_,roof,pr,km,hm,rows,lift,_⟩ := plan
  have map := ((point_map_iff Z oa roof).mp hm).2
  have low := ((point_map_iff Z od top).mp km).2
  obtain_dep ⟨y,xy,_,yb⟩ := lift _ hp _ px
  refine ⟨(map.domain _ _ xy).1.1,?_⟩
  intro u gu
  obtain_dep ⟨i,ui⟩ := low.total _ (gg.proper _ gu).1 (gg.proper _ gu).2
  have hi := (low.domain _ _ ui).2
  exact (projection_tests Z oa pr map od low rows _ _ _ _ _ ui xy yb).mpr
    ⟨i,below_refl_l od hi.1 hi.2,top _ hi.1⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
