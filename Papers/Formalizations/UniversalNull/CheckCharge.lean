import Formalizations.UniversalNull.CheckedPrice
import Formalizations.UniversalNull.CheckedBoolean
import Formalizations.UniversalNull.WeakExtension

/-! Absolute tests for old positive values and Boolean inclusions in a larger universe. -/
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

include Z Z' in
theoremₛ transfer_hit : ChargeHit_d M f x ↔ ChargeHit_d N₁ (e f) (e x) := by
  constructor
  · rintro ⟨r,xr,n,k,nk,i,ik⟩
    exact ⟨e r,(edge _ _ _).mp xr,e n,e k,(edge _ _ _).mp nk,e i,(im).mpr ik⟩
  rintro ⟨u,xu,m,l,ml,j,jl⟩
  obtain_dep ⟨y,r,yr,eq,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full xu
  obtain rfl := inj eq
  obtain_dep ⟨n,k,nk,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full ml
  obtain_dep ⟨i,ik,_⟩ := (full _ _).mp jl
  exact ⟨r,yr,n,k,nk,i,ik⟩

theoremₛ transfer_inclusion (inc : Inclusion_d pairs A R z B S o h) :
    Inclusion_d target (e A) (e R) (e z) (e B) (e S) (e o) (e h) := by
  refine ⟨image_injection_l e inj full inc.1,(edge _ _ _).mp inc.2.1,?_,?_⟩
  · intro x y a b xa yb xy
    obtain_dep ⟨p,q,pq,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full xa
    obtain_dep ⟨r,s,rs,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full yb
    exact (edge _ _ _).mp (inc.2.2.1 _ _ _ _ pq rs ((edge _ _ _).mpr xy))
  intro x y a b xa yb xy
  obtain_dep ⟨p,q,pq,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full xa
  obtain_dep ⟨r,s,rs,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full yb
  exact (transfer_imp Z Z' e inj full).mp (inc.2.2.2 _ _ _ _ pq rs
    ((transfer_imp Z Z' e inj full).mpr xy))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
