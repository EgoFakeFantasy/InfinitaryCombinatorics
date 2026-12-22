import Formalizations.UniversalNull.CheckedFloor
import Formalizations.UniversalNull.ChangedInput

/-! Using the full mask, a charged lower bound gives forcing conditions witnessing positivity for the original and the changed input names. -/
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
open Forest Insertion Samples Samples.Pricing Samples.Average Samples.Mesh Birth
open BooleanZF RandomInput
variable {χ : M.Domain}
    (op : OrderedOpens_d M H z)
    (alg : BooleanZF.Boolean_d pairs D V z)
    (masks : BooleanZF.Boolean_d pairs I J z)
    (qi : Inclusion_d pairs I J z D V z h)
    (new : Forest.Regular_d M N O B S z)
    (ri : Inclusion_d pairs I J z B S z ρ)
    (cost : Charge_d pairs w K H z σ)
    (input : ChangedInput_d pairs w K H z σ X N O b B S D V F h ρ g f u χ t)

include alg masks qi ri in
theoremₛ whole_mask :
    ∃ a y W, ent a y h ∧ ent a W ρ ∧ M.mem W B ∧ M.mem y D ∧
      ∀ x, M.mem x D → ent x y V := by
  obtain_dep ⟨a,top⟩ := masks.imp _ _ masks.bot_mem masks.bot_mem
  obtain_dep ⟨y,hy,ay⟩ := qi.1.1.2.2 _ top.1
  obtain_dep ⟨W,hw',aw⟩ := ri.1.1.2.2 _ top.1
  have unit := qi.2.2.2 _ _ _ _ qi.2.1 ay top
  exact ⟨a,y,W,ay,aw,hw',hy,fun x hx =>
    (unit.2 _ hx).mpr (fun _ m => (meet_bounds_d pairs alg.order m).2)⟩

include Z hw op alg masks qi new ri cost input in
theoremₛ floor_hit (hx : M.mem x D) (low : MarkFloor_d M w X x L)
    (paid : ChargeHit_d M σ L) :
    (∃ p, M.mem p N ∧ ChargeAt_d M N O b u x p) ∧
      ∀ v, ent v x χ → ∃ p, M.mem p N ∧ ChargeAt_d M N O b t v p := by
  obtain_dep ⟨a,y,W,ay,aw,wb,hy,top⟩ := whole_mask Z alg masks qi ri
  have meet := meet_of_le_l pairs alg.order hx hy (top x hx)
  obtain_dep ⟨r,_,xr⟩ := input.1.1.1.choose_spec.2.2.2 _ hx
  have hit : ChargeHit_d M f x := ⟨r,xr,
    floor_price Z hw op cost input.1.2.1 low paid xr⟩
  constructor
  · obtain_dep ⟨p,pw,hp⟩ := (input.1.2.2.2.2.2 _ hx _ _ _ _ ay aw meet).mp hit
    exact ⟨p,(((new.1 _).mp wb).1 _ pw).1,hp⟩
  intro v vx
  obtain_dep ⟨p,pw,hp⟩ := (input.2.2.2.2.2 _ _ _ _ _ _ vx ay aw meet).mp hit
  exact ⟨p,(((new.1 _).mp wb).1 _ pw).1,hp⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
