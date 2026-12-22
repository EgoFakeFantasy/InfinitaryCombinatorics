import Formalizations.UniversalNull.AverageOver
import Formalizations.UniversalNull.OrbitState

/-! Index the table states by the positive parts of their supports. A table may live over a larger forcing than the distinguished coordinate. -/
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
open Support Samples.Pricing
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (op : Cond_order_d M P W P)
    (src : ReadingBase_d pairs w P W A R z C S c f J U I)
    (dst : ReadingBase_d pairs w P W B L o D V b g G H K)

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate HighState_d / highState_m (w D V b A R z I K Y) in M using I₀ :=
  ⟪∃ E T a h F Q t, cond_order_sat_l(E,T,E) ∧ a ∈ E ∧ (∀ x ∈ E, entry_sat_l(x,a,T)) ∧
    Insertion.projection_sat_l(E,T,D,V,h) ∧ section_sat_l(E,T,D,V,h,F) ∧
    composite_sat_l(K,F,Q) ∧ fa_sat_l(w,D,V,b,E,T,h) ∧
    namedCharge_sat_l(w,E,T,a,A,R,z,t) ∧ truthOn_sat_l(E,T,a,I,Q,t) ∧
    ∀ x ∈ Y, ∃ p ∈ E, chargeAt_sat_l(E,T,a,t,x,p)⟫

set_predicate TableStates_d / tableStates_m (w D V b A R z C I K N) in M using I₀ :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(N,w) ∧
    (∀ Y ∈ N, Y ⊆ C ∧ highState_sat_l(w,D,V,b,A,R,z,I,K,Y)) ∧
    ∀ x ∈ C, ∃ Y ∈ N, x ∈ Y⟫
end

variable (M : Structure.{u}) in
set_predicate LowerState_d / lowerState_m (t Y w D V b A R z I K) bound in M :=
  ⟪namedCharge_sat_l(w,D,V,b,A,R,z,t) ∧ truthOn_sat_l(D,V,b,I,K,t) ∧
    ∀ x ∈ Y, ∃ p ∈ D, chargeAt_sat_l(D,V,b,t,x,p)⟫

include hw onto src dst in
theoremₛ lower_state (sub : M.MemberSubset Y C) (state : HighState_d pairs w D V b A R z I K Y) :
    ∃ t, LowerState_d M t Y w D V b A R z I K := by
  obtain_dep ⟨E,T,a,h,F,Q,t,oe,ha,high,pr,sec,co,fa,nt,truth,hits⟩ := state
  obtain_dep ⟨base,pos,_,hb,top,_,_,sct,_⟩ := dst
  obtain_dep ⟨_,part,_,_,_,_,_,inc,_⟩ := src
  have od := part_order Z base (fun _ h => h) pos
  have ia i x (ix : ent i x I) := ((part.1 _).mp (inc.1.output_mem_of_pairMember ix)).1
  obtain_dep ⟨u,nu,ok,send⟩ := average_over Z hw od oe pr hb top ha high nt enum onto fa
    base pos sct sec ia co truth
  refine ⟨u,nu,ok,?_⟩
  intro x hx
  obtain_dep ⟨p,hp,hit⟩ := hits x hx
  obtain_dep ⟨d,hd,pd⟩ := pr.1.2.2 _ hp
  exact ⟨d,hd,send x ((part.1 _).mp (sub x hx)).1 p d pd hit⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
