import Formalizations.UniversalNull.Charge
import Formalizations.UniversalNull.MeshReflection
import Formalizations.UniversalNull.FiniteState
import Formalizations.UniversalNull.CheckedState

/-! Transport a finitely additive probability along a full ground embedding. The new function space may be larger. -/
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
open Samples Samples.Mesh
local_alias "im" => image_member_l e inj full
include inj full

theoremₛ transfer_charge (hw : M.IsOmega w) (pf : Charge_d pairs w A R z f) :
    Charge_d target (e w) (e A) (e R) (e z) (e f) := by
  have hn := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  have unit x r (xr : Entry_d N₁ x r (e f)) : UnitReal_d target (e w) r := by
    obtain ⟨a,u,au,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full xr
    exact transfer_real Z Z' e inj full hw hn (pf.2.1 _ _ au).1
  refine ⟨?_,?_,?_⟩
  · obtain_dep ⟨P,_,ff⟩ := pf.1
    have ef : N₁.IsSetFunctionFromTo target (e f) (e A) (e P) := image_function_l e inj full ff
    let v := e w
    obtainₛ Q,pq := ⟪v ⟶ v⟫ using target
    refine ⟨Q,pq,ef.1,ef.2.1,?_⟩
    intro x hx
    obtain ⟨r,_,xr⟩ := ef.2.2 _ hx
    exact ⟨r,(pq _).mpr (unit _ _ xr).1,xr⟩
  · intro a u au
    obtain ⟨x,r,xr,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full au
    obtain ⟨_,zero,one⟩ := pf.2.1 _ _ xr
    refine ⟨unit _ _ au,?_,?_⟩
    · intro eq m j mj a ha
      obtain ⟨n,k,nk,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full mj
      obtain ⟨b,hb,_⟩ := (full _ _).mp ha
      exact zero (inj eq) n k nk b hb
    · intro top m j mj
      obtain ⟨n,k,nk,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full mj
      exact congrArg e (one (fun a ha => (edge _ _ _).mpr (top _ ((im).mpr ha))) n k nk)
  intro a b c' u v l au bv cl meet join
  obtain ⟨x,r,xr,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full au
  obtain ⟨y,s,ys,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full bv
  obtain ⟨c,t,ct,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full cl
  apply transfer_sum Z Z' e inj full hw hn (pf.2.1 _ _ xr).1 (pf.2.1 _ _ ys).1 (pf.2.1 _ _ ct).1
  apply pf.2.2 _ _ _ _ _ _ xr ys ct
  · exact ⟨(im).mp meet.1,fun d hd => (edge d z R).trans
      ((meet.2 _ ((im).mpr hd)).trans (and_congr (edge d x R).symm (edge d y R).symm))⟩
  exact ⟨(im).mp join.1,fun d hd => (edge c d R).trans
    ((join.2 _ ((im).mpr hd)).trans (and_congr (edge x d R).symm (edge y d R).symm))⟩

theoremₛ transfer_probability (hw : M.IsOmega w) (pf : Probability_d pairs w A R z f) :
    Probability_d target (e w) (e A) (e R) (e z) (e f) := by
  apply price_of_charge Z' (transfer_charge Z Z' e inj full hw (charge_of_price Z pf))
  intro a u au nz
  obtain ⟨x,r,xr,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full au
  have pos := (pf.2.1 _ _ xr).2.2.2
  obtain_dep ⟨n,k,nk,i,hi⟩ := pos (fun eq => nz (congrArg e eq))
  exact ⟨e n,e k,(edge _ _ _).mp nk,e i,(im).mpr hi⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
