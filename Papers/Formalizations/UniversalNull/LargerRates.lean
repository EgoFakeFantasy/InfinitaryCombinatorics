import Formalizations.UniversalNull.Recompletion
import Formalizations.UniversalNull.DenseRates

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

include hw in
theoremₛ larger_rating (oc : Cond_order_d M C S C) (rate : Rating_d pairs w C S H) :
    ∃ K, Rating_d target (e w) (e C) (e S) K ∧
      ∀ p r s, ent p r H → Entry_d N₁ (e p) s K → ValueEq_d N₁ (e r) s := by
  obtain_dep ⟨A,R,z,f,ro,alg,pf,law⟩ := rate
  have oc' := image_cond_order_l kp Z'.1 e inj full oc
  obtain_dep ⟨B,T,t,fam,empty,ord,big⟩ := ropen_completion_l (ZFC.models_zf_l Z') oc'
  have eq : t = e z := Z'.1.eq_of_same_members t (e z) fun u =>
    ⟨fun h => (empty _ h).elim,fun h => by
      obtain ⟨x,hx,_⟩ := (full _ _).mp h
      exact (ro.2.1 _ hx).elim⟩
  subst t
  have reg : Regular_d N₁ (e C) (e S) B T (e z) := ⟨fam,empty,ord⟩
  obtain_dep ⟨g,pg,matchV⟩ := price_recompletion Z hw Z' e inj full oc ro alg reg big pf
  obtain_dep ⟨K,new,get⟩ := condition_rates Z' oc' reg big pg
  refine ⟨K,new,?_⟩
  intro p r s pr ps
  obtain_dep ⟨_,X,px,xr⟩ := (law _ _).mp pr
  exact matchV X r s xr ((get _ _ _ (transfer_principal Z Z' e inj full oc px)).mp ps)

include Z Z' in
theoremₛ transfer_value_le (le : ValueLE_d M r s) : ValueLE_d N₁ (e r) (e s) := by
  intro n a b na nb i hi
  obtain ⟨k,x,kx,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full na
  obtain ⟨l,y,ly,eq,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full nb
  obtain rfl := inj eq
  obtain ⟨j,hj,rfl⟩ := (full _ _).mp hi
  exact (le _ _ _ kx ly j hj).imp (im).mpr (congrArg e)

include Z Z' in
theoremₛ transfer_value_eq (eq : ValueEq_d M r s) : ValueEq_d N₁ (e r) (e s) :=
  ⟨transfer_value_le Z Z' e inj full eq.1,transfer_value_le Z Z' e inj full eq.2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
