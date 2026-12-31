import Formalizations.UniversalNull.CheckTrials
import Formalizations.UniversalNull.TraceConditional

/-! The conditional samples concentrate on each member of the base
filter. Their positive frequencies cover the entire actual quotient. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
open Average Forest
namespace Disintegration
open Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

variable (ord : Cond_order_d M D V D) (reg : Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z) (big : BooleanZF.Cba_d pairs A R o)
    (emb : BooleanZF.Cbh_d pairs B S z A R o L)
    (mono : ∀ Y Y' y, ent Y y L → ent Y' y L → Y = Y')
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
    (inj : Function.Injective e) (full : ∀ q v, N₁.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
    {Γ H' Q' : N₁.Domain} (trace : ∀ v, N₁.mem v Γ ↔ ∃ p, Ω p ∧ e p = v)
    (cut : TraceBase_d N₁ (e B) (e L) Γ H')
local_alias "target" => kpair_interpretation_l N₁ (And.left Z') (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l e inj full (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l e inj full
open YesMetaZFC.SetTheory.Internal
variable (hw : M.IsOmega w) (pan : Panel_d pairs A R o J F)
    (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (positive : Samples.Positive_d pairs w A o H F)
    (exhaust : Exhaust_d pairs w B S z L H F)
    (quot : Quotient_d N₁ (e A) (e R) (e o) (e B) (e L) Γ Q')

include alg big emb mono in
theoremₛ reflects (xx : ent X x L) (yy : ent Y y L) (xy : ent x y R) : ent X Y S := by
  have hx := emb.function.input_mem_of_pairMember xx
  have hy := emb.function.input_mem_of_pairMember yy
  have ha := emb.function.output_mem_of_pairMember xx
  obtain ⟨W,m⟩ := alg.meet X Y hx hy
  obtain ⟨a,aa,wa⟩ := emb.function.2.2 _ m.1
  have ma := emb.meet _ _ _ _ _ _ xx yy wa m
  have eq := big.order.antisymm _ _ aa ha (BooleanZF.meet_bounds_d pairs big.order ma).1
    ((ma.2 x ha).mpr ⟨big.order.refl x ha,xy⟩)
  have wx := mono W X x (eq ▸ wa) xx
  exact wx ▸ (BooleanZF.meet_bounds_d pairs alg.order m).2

include ord reg alg big emb mono inj full gen trace cut hw pan tr ultra positive exhaust quot in
theoremₛ positive_trials :
    ∃ T K, Trials_d target (e w) (e J) T K ∧
      (∀ V, N₁.mem V K ↔ N₁.MemberSubset V T ∧ Conditioned_d N₁ (e F) (e R) H' (e H) T V) ∧
      Focus_d N₁ (e F) (e R) H' K ∧
      ∀ x, N₁.mem x Q' → ∃ n, N₁.mem n (e w) ∧ Frequent_d target K (e F) n x := by
  have seed := trace_good Z ord reg alg big emb mono Z' e inj full gen trace cut
  have pf := check_panel Z Z' e inj full big pan
  have ref := check_refines Z e inj full tr
  have space : ∃ T, TrialSpace_d target (e w) (e J) T := by
    let a := e J
    let b := e w
    obtainₛ T,rule := ⟪U ∈ 𝒫(a) | finite_sat_l(b,U) ∧ ∃ j, j ∈ U⟫ using target
    exact ⟨T,rule⟩
  obtain_dep ⟨T,ts⟩ := space
  have has := check_available Z Z' e inj full ts seed.1 seed.2.1 tr ultra positive
  obtain_dep ⟨K,filt,rule⟩ := condition_trials Z' (checked_algebra Z Z' e inj full big) seed ref ts has
  refine ⟨T,K,filt,rule,conditioned_focus Z' pf seed ref rule,?_⟩
  intro v hv
  obtain_dep ⟨c,hc,_,rfl,cmp⟩ := (quotient_read Z Z' e inj full trace quot v).mp hv
  have gb := generic_completion Z ord reg gen
  obtain_dep ⟨X,⟨xb,hit⟩,n,hn,stable⟩ := generic_lower Z hw alg big emb pan tr ultra
    positive exhaust hc gb (fun Y y gy => cmp Y y gy.1 gy.2)
  obtain_dep ⟨x,_,xx⟩ := emb.function.2.2 _ xb
  have xh := (trace_read Z Z' e inj full trace cut _).mpr ⟨X,x,xb,xx,hit,rfl⟩
  refine ⟨e n,(mem).mpr hn,conditioned_freq Z' rule xh ?_⟩
  intro u hu le
  obtain_dep ⟨Y,y,yb,yy,yes,rfl⟩ := (trace_read Z Z' e inj full trace cut _).mp hu
  have yx := reflects Z alg big emb mono yy xx ((edge _ _ _).mpr le)
  exact check_often Z Z' e inj full (stable Y yb (gb.proper _ ⟨yb,yes⟩).2 yx y yy)

end Disintegration
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
