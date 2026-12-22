import Formalizations.UniversalNull.GridFibreRead
import Formalizations.UniversalNull.GridState
import Formalizations.UniversalNull.OldRestriction
import Formalizations.UniversalNull.FaStep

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
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C) (ou : Cond_order_d M U T U)
    (pr : Projection_d pairs C S D V f) (right : Projection_d pairs U T D V g)
    (grid : Grid_d M C S U T f g X R)
    (co : ∀ x u, ent x u h ↔ M.mem x X ∧ ∃ p, KPair_d M x p u)
    {Ξ : M.Domain → Prop} (gg : Generic_d M U T U Ξ) {Γ : N₁.Domain}
    (trace : ∀ y, N₁.mem y Γ ↔ ∃ p, Ξ p ∧ e p = y)

include Z' od oc ou pr right grid co gg trace in
theoremₛ grid_fibre_map :
    ∃ X' R' Y' F',
      (∀ y, N₁.mem y X' ↔ ∃ x, M.mem x X ∧ Accepted M h Ξ x ∧ e x = y) ∧
      Restricted_d N₁ X' (e R) R' ∧ Cond_order_d N₁ X' R' X' ∧
      (∀ y, N₁.mem y Y' ↔ ∃ p, M.mem p C ∧ Accepted M f (projected M D V g Ξ) p ∧ e p = y) ∧
      FibreOrders_d N₁ (e C) (e U) (e X) (e f) (e g) (e V) Γ X' Y' F' ∧
      ∀ S', Restricted_d N₁ Y' (e S) S' → Dmap_d X' R' X' Y' S' Y' F' := by
  have cg := check_grid Z Z' e inj full grid
  obtain_dep ⟨X',Y',F',cuts⟩ := fibre_orders Z' cg Γ (e V)
  have od' := image_cond_order_l kp Z'.1 e inj full od
  have oc' := image_cond_order_l kp Z'.1 e inj full oc
  have ou' := image_cond_order_l kp Z'.1 e inj full ou
  have map := dense_fibre Z' oc' ou' od' (check_projection Z Z' e inj full pr)
    (check_projection Z Z' e inj full right) cg (checked_filter Z Z' e inj full trace gg) cuts
  have sub : N₁.MemberSubset X' (e X) := fun _ hx => ((cuts.1 _).mp hx).1
  obtain_dep ⟨R',res,ox⟩ := suborder Z' (Insertion.order Z' cg oc' ou') sub
  refine ⟨X',R',Y',F',grid_new_quotient Z Z' e inj full co trace cuts,res,ox,
    grid_old_quotient Z Z' e inj full pr trace cuts,cuts,?_⟩
  intro S' rel
  exact change_source Z' (change_target Z' map (fun _ h => ((cuts.2.1 _).mp h).1) rel) sub res

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
