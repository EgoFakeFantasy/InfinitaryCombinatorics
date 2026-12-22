import Formalizations.UniversalNull.MaskSection
import Formalizations.UniversalNull.OldRestriction
import Formalizations.UniversalNull.QuotientDomain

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

include Z Z' inj full in
theoremₛ mask_order (res : Restricted_d N₁ P' (e S) S') :
    ∀ x y, N₁.mem (e x) P' → N₁.mem (e y) P' → (Entry_d N₁ (e x) (e y) S' ↔ ent x y S) :=
  fun _ _ hx hy => (res _ _).trans
    ⟨fun h => (edge _ _ _).mpr h.2.2,fun h => ⟨hx,hy,(edge _ _ _).mp h⟩⟩

include Z Z' inj full in
theoremₛ mask_suborder {Ω : M.Domain → Prop} (oc : Cond_order_d M C S C)
    (src : ∀ y, N₁.mem y P' ↔ ∃ p, M.mem p C ∧ Accepted M f Ω p ∧ e p = y) :
    ∃ T', Restricted_d N₁ P' (e S) T' ∧ Cond_order_d N₁ P' T' P' := by
  apply suborder Z' (image_cond_order_l kp Z'.1 e inj full oc)
  intro y hy
  obtain_dep ⟨p,hp,_,rfl⟩ := (src _).mp hy
  exact (image_member_l e inj full).mpr hp

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
