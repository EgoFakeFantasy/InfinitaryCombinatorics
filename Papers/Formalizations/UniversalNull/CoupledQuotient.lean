import Formalizations.UniversalNull.BalancedLimit
import Formalizations.UniversalNull.Disintegrated

/-! Simultaneous agreement on a ground relation of prescribed prices.
The map f associates each old element to its actual regular open class. -/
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

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Coupled_d / coupled_m (Γ L o R A B w P) bound in M using K₀ :=
  ⟪∃ H Q U V C S z f g, traceBase_sat_l(B,L,Γ,H) ∧ quotient_sat_l(A,R,o,B,L,Γ,Q) ∧
    locus_sat_l(A,R,o,U,Q) ∧ (∀ W, W ∈ U ↔ state_sat_l(A,R,o,W) ∧ H ⊆ W) ∧
    restricted_sat_l(Q,R,V) ∧ Forest.regular_sat_l(Q,V,C,S,z) ∧ BooleanZF.cba_sat_l(C,S,z) ∧
    Formula.satisfies_isFunctionFromTo_iff(f,A,C) ∧
    (∀ x X, entry_sat_l(x,X,f) ↔ x ∈ A ∧ class_sat_l(U,Q,x,X)) ∧ probability_sat_l(w,C,S,z,g) ∧
    ∀ x r, entry_sat_l(x,r,P) → x ∈ A ∧ ∀ X s, entry_sat_l(x,X,f) → entry_sat_l(X,s,g) →
      valueEq_sat_l(r,s)⟫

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

include ord reg alg big emb mono inj full gen trace hw pan tr ultra positive exhaust in
theoremₛ couple (want : ∀ x r, ent x r P → M.mem x A ∧ Balanced_d pairs w B z L H F x r) :
    Coupled_d target Γ (e L) (e o) (e R) (e A) (e B) (e w) (e P) := by
  obtain_dep ⟨H',h⟩ := trace_exists Z' (image_function_l e inj full emb.function) Γ
  obtain_dep ⟨Q,U,V',C,S',z',f,g,T,K,O,hq,locus,ext,res,fam,cba,ff,graph,prob,filt,rule,maxO,sub,val⟩ :=
    quotient_trials Z ord reg alg big emb mono Z' e inj full gen trace h hw pan tr ultra positive exhaust
  have seed := trace_good Z ord reg alg big emb mono Z' e inj full gen trace h
  refine ⟨H',Q,U,V',C,S',z',f,g,h,hq,locus,ext,res,fam,cba,ff,graph,prob,?_⟩
  intro v t vt
  obtain_dep ⟨x,r,xr,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full vt
  obtain_dep ⟨xa,bal⟩ := want x r xr
  refine ⟨(mem).mpr xa,?_⟩
  intro X s xx xs
  exact agree Z ord reg Z' e inj full gen trace h hw tr filt rule maxO sub seed.2.2.1 bal
    (prob.2.1 _ _ xs).1 (val _ _ _ xx xs)

end Disintegration
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
