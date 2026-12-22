import Formalizations.UniversalNull.CanRandomPlan
import Formalizations.UniversalNull.SquareColumns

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
open Samples.Pricing RandomInput
variable {Φ Ψ Λ Φ₁ Ψ₁ Λ₁ Δ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (pq : Projection_d pairs E J D V q) (paid : Fa_d pairs w D V b E J q)
    (one : RandomStage_d pairs w P D V b K B z A T t W C S y f H O G N k Ψ Φ)
    (two : RandomStage_d pairs w P E J c K₁ B₁ z A₁ T₁ t₁ W₁ X R y₁ g H₁ O₁ G₁ N₁ l Ψ₁ Φ₁)
    (lo : ∀ i, M.mem i a ↔ M.mem i H ∧ i ≠ z)
    (hi : ∀ i, M.mem i a₁ ↔ M.mem i H₁ ∧ i ≠ z)

include hw py onto one in
theoremₛ stage_slot (ri : ent r i Ψ) (pos : ∃ x, M.mem x r) :
    ∃ u, Slot_d M D V b A t k r C u ∧ Rpr_d C S C u i := by
  obtain_dep ⟨od,hb,top,_,_,names,pool,step,_,_,_,_,_,_,_,reg,_,_,ev,_⟩ := one
  obtain_dep ⟨cl,U,cu,event⟩ := (ev.2 _ _).mp ri
  obtain_dep ⟨x,slot⟩ := full_slot Z hw py od names pool step enum onto cl ev.1 pos
  obtain_dep ⟨_,s,_,xs,_⟩ := slot.2
  have sp := spans_of_slot Z od top names ev.1 slot xs hb
  exact ⟨x,slot,span_event Z hw py od top names step enum onto ev.1 cu xs slot.1 sp reg event⟩

include hw one in
theoremₛ stage_empty (ri : ent r i Ψ) (none : ¬ ∃ x, M.mem x r) : i = z := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,reg,alg,_,_,map,_⟩ := one
  exact empty_clopen_event Z hw alg reg.2.1 map ri none

include hw py onto one two in
theoremₛ stage_transfer (marks : MatchedSlots_d M w P D V b A t k C E J c A₁ t₁ l X Λ)
    (hom : BooleanZF.Cbh_d pairs H O z H₁ O₁ z F)
    (send : ∀ u v i a y, ent u v Λ → Rpr_d C S C u i → Rpr_d X R X v a → ent i y F → y = a)
    (ri : ent r i Ψ) (rj : ent r j Ψ₁) : ent i j F := by
  by_cases pos : ∃ x, M.mem x r
  · obtain_dep ⟨u,su,ui⟩ := stage_slot Z hw py enum onto one ri pos
    obtain_dep ⟨v,sv,vj⟩ := stage_slot Z hw py enum onto two rj pos
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,reg,_,_,ev,_⟩ := one
    have uv := (marks _ _).mpr ⟨r,((ev.2 _ _).mp ri).1,su,sv⟩
    obtain_dep ⟨Y,_,iy⟩ := hom.function.2.2 _ ((reg.1 _).mpr ui.1)
    exact send _ _ _ _ _ uv ui vj iy ▸ iy
  rw [stage_empty Z hw one ri pos,stage_empty Z hw two rj pos]
  exact hom.zero

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
