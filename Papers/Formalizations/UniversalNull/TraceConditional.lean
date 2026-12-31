import Formalizations.UniversalNull.TraceGeneric
import Formalizations.UniversalNull.LiftProbability
import Formalizations.UniversalNull.ClassLaw

/-! Evaluate a quotient probability in a generic extension. The quotient
agrees with Qread_d on all elements, including every new argument to its
membership predicate. -/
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
namespace Pricing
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

include Z Z' inj full trace in
theoremₛ quotient_read (quot : Quotient_d N₁ (e A) (e R) (e o) (e B) (e L) Γ Q') :
    Qread_d e Ω B A R o L Q' := by
  intro v
  rw [quot v]
  constructor
  · rintro ⟨va,nz,cmp⟩
    obtain ⟨x,hx,rfl⟩ := (full A v).mp va
    refine ⟨x,hx,fun eq => nz (congrArg e eq),rfl,?_⟩
    intro Y y yb hit yy
    exact (image_cmp_l zf Z'.1 e inj full).mp
      (cmp _ (mem.mpr yb) _ ((edge _ _ _).mp yy) ((trace_hit e trace inj full Y).mpr hit))
  rintro ⟨x,hx,nz,rfl,cmp⟩
  refine ⟨mem.mpr hx,fun eq => nz (inj eq),?_⟩
  intro u ub y uy hit
  obtain ⟨Y,d,yd,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full uy
  exact (image_cmp_l zf Z'.1 e inj full).mpr
    (cmp _ _ (mem.mp ub) ((trace_hit e trace inj full Y).mp hit) yd)

include reg alg big emb Z' inj full gen trace in
theoremₛ accepted (quot : Quotient_d N₁ (e A) (e R) (e o) (e B) (e L) Γ Q') :
    ∀ v, N₁.mem v (e A) → (∃ u, N₁.mem u Γ ∧
      Supports_d N₁ (e A) (e R) (e B) (e L) v u) → N₁.mem v Q' := by
  rintro v hv ⟨u,hu,s⟩
  obtain ⟨x,hx,rfl⟩ := (full A v).mp hv
  obtain ⟨p,gp,rfl⟩ := (trace u).mp hu
  have sup : Supports_d M A R B L x p := fun Y yb y ya yy xy => mem.mp
    (s _ (mem.mpr yb) _ (mem.mpr ya) ((edge _ _ _).mp yy) ((edge _ _ _).mp xy))
  have nz : x ≠ o := fun eq => reg.2.1 p
    (sup z alg.bot_mem o big.bot_mem emb.zero (eq ▸ big.order.refl x hx))
  obtain ⟨X,adj⟩ := BooleanZF.Cbh_d.adjoint_value_l pairs zf emb alg big.toBoolean_d hx
  have px := (supports_iff Z reg alg emb adj).mp sup
  refine (quotient_read Z Z' e inj full trace quot _).mpr ⟨x,hx,nz,rfl,?_⟩
  intro Y y yb hit yy
  apply (badj_cmp_l zf alg.toBoolean_d big.toBoolean_d emb.toBh_d adj yy).mpr
  exact ropen_hit_cmp_l zf reg.1 reg.2.2 alg.toBoolean_d reg.2.1 gen adj.2.1 yb ⟨p,gp,px⟩ hit

include ord reg alg big emb mono inj full gen trace in
theoremₛ quotient_is_conditional (hw : M.IsOmega w)
    (q : QuotientPrice_d target Γ (e L) (e o) (e R) (e A) (e B) (e w)) :
    ∃ t, Conditional_d target t Γ (e L) (e o) (e R) (e A) (e B) (e w) := by
  obtain_dep ⟨Q,V',C,S',z',g,quot,res,fam,ba,prob⟩ := q
  obtain_dep ⟨H,h⟩ := trace_exists Z' (image_function_l e inj full emb.function) Γ
  have seed := trace_good Z ord reg alg big emb mono Z' e inj full gen trace h
  have base := checked_algebra Z Z' e inj full big
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  obtain_dep ⟨U,locus,ext,_⟩ := quotient_locus Z' nat base quot h seed
  obtain_dep ⟨t,out,_⟩ := class_law Z' base locus res fam ba prob
    (fun W wu => trace_extends Z ord reg alg big emb Z' e inj full gen trace h
      (locus.1 W wu) (ext W wu))
    (accepted Z reg alg big emb Z' e inj full gen trace quot)
  exact ⟨t,out⟩

end Pricing
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
