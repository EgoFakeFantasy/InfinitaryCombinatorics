import Formalizations.UniversalNull.OpenInclusion
import Formalizations.UniversalNull.CheckedPrice
import Formalizations.UniversalNull.DenseProbability
import Formalizations.UniversalNull.OrderPrice

/-! Each old strictly positive charge extends over the new completion, preserving its values on all old regular opens. -/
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
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
    (inj : Function.Injective e) (full : ∀ q v, N₁.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {P' Q' S' R' : N₁.Domain}
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l e inj full (KP.exists_pair kp) Z'.1
open Samples
local_alias "im" => image_member_l e inj full
include inj full
variable (oc : Cond_order_d M C S C) (ro : Regular_d M C S A R z)
    (alg : BooleanZF.Cba_d pairs A R z) {B' T' : N₁.Domain}
    (reg : Regular_d N₁ (e C) (e S) B' T' (e z)) (big : BooleanZF.Cba_d target B' T' (e z))

include hw oc ro alg reg big in
theoremₛ price_recompletion (pf : Probability_d pairs w A R z f) :
    ∃ g, Probability_d target (e w) B' T' (e z) g ∧
      ∀ x r s, ent x r f → Entry_d N₁ (e x) s g → ValueEq_d N₁ (e r) s := by
  have hn := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  obtain_dep ⟨h,inc,id,dense⟩ := open_inclusion Z Z' e inj full oc ro alg reg big
  obtain_dep ⟨g,pg,eq⟩ := dense_probability_in_model Z' _ _ _ _ _ _ _ _ _ hn
    (transfer_finite_boolean Z Z' e inj full alg) (finitary Z' big) inc dense
    (transfer_probability Z Z' e inj full hw pf)
  obtain_dep ⟨P,_,fn⟩ := pf.1
  exact ⟨g,pg,fun x r s xr xs => eq _ _ _ _ (id _ ((im).mpr (fn.input_mem_of_pairMember xr)))
    ((edge _ _ _).mp xr) xs⟩

include hw oc in
theoremₛ order_price_up (pf : OrderPrice_d pairs w C S) : OrderPrice_d target (e w) (e C) (e S) := by
  obtain_dep ⟨A,R,z,f,ro,alg,price⟩ := pf
  have ord := image_cond_order_l kp Z'.1 e inj full oc
  obtain_dep ⟨K,V,t,fam,empty,order,ba⟩ := ropen_completion_l (ZFC.models_zf_l Z') ord
  have eq : t = e z := Z'.1.eq_of_same_members t (e z) (fun u =>
    ⟨fun h => (empty _ h).elim,fun h => (by
      obtain ⟨x,hx,_⟩ := (full _ _).mp h
      exact (ro.2.1 x hx).elim)⟩)
  subst t
  have reg : Regular_d N₁ (e C) (e S) K V (e z) := ⟨fam,empty,order⟩
  obtain_dep ⟨g,pg,_⟩ := price_recompletion Z hw Z' e inj full oc ro alg reg ba price
  exact ⟨K,V,e z,g,reg,ba,pg⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
