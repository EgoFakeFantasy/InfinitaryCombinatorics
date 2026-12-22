import Formalizations.UniversalNull.QuotientDomain
import Formalizations.UniversalNull.Fibre
import Formalizations.UniversalNull.Generic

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
variable (pr : Projection_d pairs C S D V f)
    (co : ∀ x u, ent x u h ↔ M.mem x X ∧ ∃ p, KPair_d M x p u)
    {Ξ : M.Domain → Prop} {Γ Y' X' F' : N₁.Domain}
    (trace : ∀ y, N₁.mem y Γ ↔ ∃ p, Ξ p ∧ e p = y)
    (cuts : FibreOrders_d N₁ (e C) (e U) (e X) (e f) (e g) (e V) Γ X' Y' F')

include Z Z' pr trace cuts in
theoremₛ grid_old_quotient (y : N₁.Domain) :
    N₁.mem y Y' ↔ ∃ p, M.mem p C ∧ Accepted M f (projected M D V g Ξ) p ∧ e p = y := by
  refine (cuts.2.1 y).trans ?_
  constructor
  · rintro ⟨yc,i,yi,u,gu,j,uj,ji⟩
    obtain ⟨p,hp,rfl⟩ := (full _ _).mp yc
    obtain ⟨p',k,pk,eq,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full yi
    obtain rfl := inj eq
    obtain ⟨a,ga,rfl⟩ := (trace _).mp gu
    obtain ⟨a',l,al,eq,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full uj
    obtain rfl := inj eq
    exact ⟨_,hp,⟨_,pk,pr.1.output_mem_of_pairMember pk,_,_,ga,al,(edge _ _ _).mpr ji⟩,rfl⟩
  rintro ⟨p,hp,⟨i,pi,_,a,j,ga,aj,ji⟩,rfl⟩
  exact ⟨(im).mpr hp,e i,(edge _ _ _).mp pi,e a,(trace _).mpr ⟨a,ga,rfl⟩,
    e j,(edge _ _ _).mp aj,(edge _ _ _).mp ji⟩

include Z Z' co trace cuts in
theoremₛ grid_new_quotient (y : N₁.Domain) :
    N₁.mem y X' ↔ ∃ x, M.mem x X ∧ Accepted M h Ξ x ∧ e x = y := by
  refine (cuts.1 y).trans ?_
  constructor
  · rintro ⟨yx,p,u,gu,key⟩
    obtain ⟨x,hx,rfl⟩ := (full _ _).mp yx
    obtain ⟨a,ga,rfl⟩ := (trace _).mp gu
    obtain ⟨q,b,k,rfl,eq⟩ := image_kpair_pull_l kp Z'.1 e inj full key
    obtain rfl := inj eq
    exact ⟨x,hx,⟨_,(co _ _).mpr ⟨hx,q,k⟩,ga⟩,rfl⟩
  rintro ⟨x,hx,⟨a,xa,ga⟩,rfl⟩
  obtain_dep ⟨_,p,k⟩ := (co _ _).mp xa
  exact ⟨(im).mpr hx,e p,e a,(trace _).mpr ⟨a,ga,rfl⟩,image_kpair_l e full k⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
