import Formalizations.UniversalNull.AdditivePrices
import Formalizations.UniversalNull.DirectedPrices

/-! Continuity of just one side gives a lower bound. Subtracting the bound for the complement from the common total gives the other bound. -/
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
open BooleanZF Compression Birth Samples RandomInput
variable (hw : M.IsOmega w) (alg : Cba_d pairs B S z)
local_alias "meetB" => Meet_d pairs B S
local_alias "negB" => fun x => Imp_d pairs B S x z
local_alias "supB" => Bsup_d pairs B S
open Samples.Mesh Samples.Pricing Forest Insertion
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (nat : N₀.IsOmega (ι w)) {f' g' s' t' : N₀.Domain}
local_alias "tar" => kpair_interpretation_l N₀ (And.left Z') (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj all
open Samples.Average
local_alias "arr" => Entry_d N₀
variable (pf : AdditivePrices Z Z' ι w B S z f') (pg : AdditivePrices Z Z' ι w B S z g')
local_alias "leAt" => PriceBound N₀ f' g'
local_alias "equalAt" => EqualPrice_d N₀ f' g'
variable (cf : ContinuousPrices Z Z' ι w B S f')

include hw alg nat pf pg in
theoremₛ subtract_equal (hx : M.mem x B) (hy : M.mem y B) (yx : ent y x S)
    (neg : Imp_d pairs B S y z n) (m : meetB x n d)
    (bx : equalAt (ι x)) (byy : equalAt (ι y)) : equalAt (ι d) := by
  intro u v du dv
  exact ⟨subtract_bound Z hw alg Z' ι nat pf pg hx hy yx neg m
      (fun _ _ a b => (bx _ _ a b).1) (fun _ _ a b => (byy _ _ b a).2) _ _ du dv,
    subtract_bound Z hw alg Z' ι nat pg pf hx hy yx neg m
      (fun _ _ a b => (bx _ _ b a).2) (fun _ _ a b => (byy _ _ a b).1) _ _ dv du⟩

include hw alg nat pf pg cf in
theoremₛ squeeze_bounds (pp : M.MemberSubset P B)
    (approach : ∀ x, M.mem x B → ∃ I, M.MemberSubset I P ∧ Rising_d M I S ∧ supB I x)
    (ag : ∀ v, M.mem v P → equalAt (ι v))
    (same : ∀ v, supB B v → equalAt (ι v)) (hx : M.mem x B) : equalAt (ι x) := by
  have lower y (hy : M.mem y B) : leAt (ι y) := by
    obtain_dep ⟨I,sub,dir,sup⟩ := approach _ hy
    intro a b ya yb
    refine cf I (fun v h => pp _ (sub _ h)) dir _ sup _ _ ya (pg.2.1 _ _ yb) ?_
    intro v hv
    have vb := pp _ (sub _ hv)
    obtain_dep ⟨r,vr⟩ := pf.1 _ vb
    obtain_dep ⟨s,vs⟩ := pg.1 _ vb
    exact ⟨r,vr,value_trans Z' (pf.2.1 _ _ vr) (pg.2.1 _ _ vs) (pg.2.1 _ _ yb)
      (ag _ (sub _ hv) _ _ vr vs).1 (additive_mono Z hw alg Z' ι nat pg vb hy vs yb (sup.2.1 _ hv)) nat⟩
  obtain_dep ⟨t,top⟩ := alg.sup B (fun _ h => h)
  obtain_dep ⟨n,neg⟩ := alg.imp _ _ hx alg.bot_mem
  obtain_dep ⟨d,neg'⟩ := alg.imp _ _ neg.1 alg.bot_mem
  obtain rfl := alg.double_neg _ _ _ hx neg neg'
  intro a b xa xb
  refine ⟨lower _ hx _ _ xa xb,?_⟩
  exact subtract_bound Z hw alg Z' ι nat pg pf top.1 neg.1 (top.2.1 _ neg.1) neg'
    (meet_comm_d pairs (meet_of_le_l pairs alg.order hx top.1 (top.2.1 _ hx)))
    (fun _ _ a b => (same _ top _ _ b a).2) (lower _ neg.1) _ _ xb xa

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
