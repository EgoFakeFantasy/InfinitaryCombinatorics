import Formalizations.UniversalNull.ChargeTruth
import Formalizations.UniversalNull.PullFamily
import Formalizations.UniversalNull.BothCharges

/-! The reverse direction uses just one name, generic truth on the common base, and possible positivity along source orbits. -/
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
set_predicate ReadingBase_d / readingBase_m (w P W A R z C S c f J U I) in M using I₀ :=
  ⟪BooleanZF.cba_sat_l(A,R,z) ∧ positivePart_sat_l(A,R,z,C,S) ∧
    Insertion.projection_sat_l(C,S,P,W,f) ∧ c ∈ C ∧ (∀ x ∈ C, entry_sat_l(x,c,S)) ∧
    action_sat_l(A,R,J,U) ∧ Formula.satisfies_cardinalLessOrEqual_iff(J,w) ∧
    section_sat_l(C,S,P,W,f,I) ∧ (∀ p ∈ C, p ∈ U ↔ ∃ i, entry_sat_l(i,p,I))⟫
end

variable (M : Structure.{u}) in
set_predicate OrbitState_d / orbitState_m (w D V b A R z C J I K t) in M :=
  ⟪namedCharge_sat_l(w,D,V,b,A,R,z,t) ∧ truthOn_sat_l(D,V,b,I,K,t) ∧
    ∀ x ∈ C, ∃ l ∈ J, ∃ y, entry_sat_l(x,y,l) ∧ ∃ p ∈ D, chargeAt_sat_l(D,V,b,t,y,p)⟫

variable (op : Cond_order_d M P W P)
    (src : ReadingBase_d pairs w P W A R z C S c f J U I)
    (dst : ReadingBase_d pairs w P W B L o D V b g G H K)

include src in
theoremₛ reading_fixed : FixedBase_d pairs w P W A R z C S c f := by
  obtain_dep ⟨alg,part,pr,hc,top,act,count,sec,fix⟩ := src
  exact ⟨alg,part,pr,hc,top,J,U,I,act,count,sec,fix⟩

include hw op src dst in
theoremₛ orbit_state (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (state : OrbitState_d M w D V b A R z C J I K t) :
    ∃ N, ChargeCover_d pairs w D V b A R z C W f g N := by
  obtain_dep ⟨alg,part,left,_,_,act,small,sec,fix⟩ := src
  obtain_dep ⟨base,pos,right,hb,top,_,_,sct,_⟩ := dst
  have od := part_order Z base (fun _ h => h) pos
  exact orbit_cover Z od hb top left alg part act sec fix enum onto small state.1
    (state_upper Z hw od hb top left alg part sec right sct state.1 enum onto op state.2.1)
    state.2.2

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
