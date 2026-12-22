import Formalizations.UniversalNull.FibreRead
import Formalizations.UniversalNull.Recompletion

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

include Z Z' in
theoremₛ transfer_restriction (res : Restricted_d M X S R) :
    Restricted_d N₁ (e X) (e S) (e R) := by
  intro a b
  constructor
  · intro ab
    obtain ⟨p,q,pq,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full ab
    obtain ⟨hp,hq,ps⟩ := (res p q).mp pq
    exact ⟨(im).mpr hp,(im).mpr hq,(edge _ _ _).mp ps⟩
  rintro ⟨ha,hb,ab⟩
  obtain ⟨p,hp,rfl⟩ := (full _ _).mp ha
  obtain ⟨q,hq,rfl⟩ := (full _ _).mp hb
  exact (edge _ _ _).mp ((res p q).mpr ⟨hp,hq,(edge _ _ _).mpr ab⟩)

omit inj full in
include Z in
theoremₛ suborder (oc : Cond_order_d M C S C) (sub : M.MemberSubset X C) :
    ∃ V, Restricted_d M X S V ∧ Cond_order_d M X V X := by
  obtain_dep ⟨V,res,ord,_⟩ := preord_order_l zf (Q := X) (T := S)
    ⟨fun _ h => oc.refl _ (sub _ h),fun _ _ _ h k l => oc.trans _ _ _ (sub _ h) (sub _ k) (sub _ l)⟩
  exact ⟨V,res,ord⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
