import Formalizations.UniversalNull.ReopenedInput
import Formalizations.UniversalNull.ChargeKernel

/-! On the open set where an old event can have positive conditional value, every old mask above that event must hold. -/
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
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
open Samples.Disintegration Samples.Average Birth Samples.Mesh RandomInput
variable (reg : Forest.Regular_d M D V B S z) (alg : BooleanZF.Cba_d pairs B S z)
    (src : BooleanZF.Boolean_d pairs A R z) (masks : BooleanZF.Boolean_d pairs I J z)
    (qi : Inclusion_d pairs I J z A R z q) (ri : Inclusion_d pairs I J z B S z ρ)
    (input : ReopenedInput_d pairs w X Y z σ T D V b B S A R F q ρ g f u)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {W' W'' : M.Domain}

include Z od hb top reg alg src masks qi ri input onto in
theoremₛ mask_support_at (ay : ent a y q) (aw : ent a W ρ)
    (hd : M.mem d A) (dy : ent d y R) (hp : M.mem p D)
    (pos : ChargeAt_d M D V b u d p) : M.mem p W := by
  have ha := qi.1.1.input_mem_of_pairMember ay
  have hy := qi.1.1.output_mem_of_pairMember ay
  have hW := ri.1.1.output_mem_of_pairMember aw
  obtain_dep ⟨a',na⟩ := masks.imp _ _ ha masks.bot_mem
  obtain_dep ⟨y',_,ay'⟩ := qi.1.1.2.2 _ na.1
  obtain_dep ⟨W',_,aw'⟩ := ri.1.1.2.2 _ na.1
  have ny := qi.2.2.2 _ _ _ _ ay ay' na
  have nW := ri.2.2.2 _ _ _ _ aw aw' na
  obtain_dep ⟨U,nu⟩ := alg.imp _ _ nW.1 alg.bot_mem
  obtain rfl := alg.double_neg _ _ _ hW nW nu
  obtain_dep ⟨r,m⟩ := src.meet _ _ hd ny.1
  have eq := (src.neg_test_l pairs hd hy ny m).mp dy
  apply (ropen_neg_values_l zf od reg.1 reg.2.2 alg.toBoolean_d reg.2.1 nW.1 nu p).mpr
  refine ⟨hp,proper Z hp,?_⟩
  intro t tp tw
  have nt := input.2.2.1.1
  have pos' : ChargeAt_d M D V b u d t := by
    apply (must_hit Z od hb top enum onto nt tp.1).mpr
    intro Ω gs gt
    exact (must_hit Z od hb top enum onto nt hp).mp pos Ω gs (gs.upward _ _ gt hp tp.2.2)
  obtain_dep ⟨s,rs,n,k,nk,i,ik⟩ := (input.2.2.2.2.2 _ hd _ _ _ _ ay' aw' m).mpr ⟨t,tw,pos'⟩
  exact (input.1.2.1 _ _ rs).2.1 eq _ _ nk i ik

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
