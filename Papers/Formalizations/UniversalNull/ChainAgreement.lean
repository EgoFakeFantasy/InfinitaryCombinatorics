import Formalizations.UniversalNull.QuotientRatings
import Formalizations.UniversalNull.LargerRates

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

def UnitTable (w H : M.Domain) : Prop := ∀ x r, ent x r H → UnitReal_d pairs w r

omit inj full in
theoremₛ agree_chain (hw : M.IsOmega w)
    (first : Agrees_d M H I K) (second : Agrees_d M K J G) (comp : Composite_d M I J L)
    (unitH : UnitTable Z w H) (unitK : UnitTable Z w K) (unitG : UnitTable Z w G) :
    Agrees_d M H L G := by
  intro x z r xz xr
  obtain_dep ⟨y,xy,yz⟩ := (comp x z).mp xz
  obtain_dep ⟨s,ys,rs⟩ := first _ _ _ xy xr
  obtain_dep ⟨t,zt,st⟩ := second _ _ _ yz ys
  exact ⟨t,zt,value_agreement Z (unitH _ _ xr) (unitK _ _ ys) (unitG _ _ zt) rs st hw⟩

theoremₛ transfer_table (hw : M.IsOmega w) (table : UnitTable Z w H) :
    UnitTable Z' (e w) (e H) := by
  have hn := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  intro x r xr
  obtain ⟨a,t,at',rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full xr
  exact Samples.Mesh.transfer_real Z Z' e inj full hw hn (table _ _ at')

include Z Z' in
theoremₛ transfer_agreement (ok : Agrees_d M H I K) : Agrees_d N₁ (e H) (e I) (e K) := by
  intro x y r xy xr
  obtain ⟨a,b,ab,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full xy
  obtain ⟨p,t,pt,eq,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full xr
  obtain rfl := inj eq
  obtain_dep ⟨s,bs,ts⟩ := ok _ _ _ ab pt
  exact ⟨e s,(edge _ _ _).mp bs,transfer_value_eq Z Z' e inj full ts⟩

include Z Z' in
theoremₛ transfer_composite (comp : Composite_d M I J L) : Composite_d N₁ (e I) (e J) (e L) := by
  intro x z
  constructor
  · intro xz
    obtain ⟨a,b,ab,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full xz
    obtain_dep ⟨c,ac,cb⟩ := (comp _ _).mp ab
    exact ⟨e c,(edge _ _ _).mp ac,(edge _ _ _).mp cb⟩
  rintro ⟨y,xy,yz⟩
  obtain ⟨a,c,ac,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full xy
  obtain ⟨p,b,pb,eq,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full yz
  obtain rfl := inj eq
  exact (edge _ _ _).mp ((comp _ _).mpr ⟨_,ac,pb⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
