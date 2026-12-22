import Formalizations.UniversalNull.TrialProbability
import Formalizations.UniversalNull.QuotientTrials

/-! Work in the actual generic extension. The same price on the full
regular open completion supplies the conditional payoffs on all old events. -/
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

include Z in
theoremₛ quotient_exists (A R o B L Γ : M.Domain) : ∃ Q, Quotient_d M A R o B L Γ Q := by
  obtainₛ Q,cut := ⟪x ∈ A | x ≠ o ∧
    ∀ Y ∈ B, ∀ y, entry_sat_l(Y,y,L) → (∃ p ∈ Γ, p ∈ Y) → cmp_sat_l(A,R,o,x,y)⟫
  exact ⟨Q,cut⟩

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

include ord reg alg big emb mono inj full gen trace cut hw pan tr ultra positive exhaust in
theoremₛ quotient_trials :
    ∃ Q U V' C S' z' f g T K O,
      Quotient_d N₁ (e A) (e R) (e o) (e B) (e L) Γ Q ∧
      Locus_d target (e A) (e R) (e o) U Q ∧
      (∀ W, N₁.mem W U ↔ State_d target (e A) (e R) (e o) W ∧ N₁.MemberSubset H' W) ∧
      Restricted_d N₁ Q (e R) V' ∧ Regular_d N₁ Q V' C S' z' ∧ BooleanZF.Cba_d target C S' z' ∧
      N₁.IsSetFunctionFromTo target f (e A) C ∧
      (∀ x X, Entry_d N₁ x X f ↔ N₁.mem x (e A) ∧ Class_d N₁ U Q x X) ∧
      Probability_d target (e w) C S' z' g ∧
      Trials_d target (e w) (e J) T K ∧
      (∀ Y, N₁.mem Y K ↔ N₁.MemberSubset Y T ∧ Conditioned_d N₁ (e F) (e R) H' (e H) T Y) ∧
      FilterZF.Maximal_d (ℳ := N₁) T O ∧ N₁.MemberSubset K O ∧
      ∀ x X r, Entry_d N₁ x X f → Entry_d N₁ X r g → Limit_d target (e w) O (e F) x r := by
  have seed := trace_good Z ord reg alg big emb mono Z' e inj full gen trace cut
  have ba := checked_algebra Z Z' e inj full big
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  obtain_dep ⟨Q,hq⟩ := quotient_exists Z' (e A) (e R) (e o) (e B) (e L) Γ
  obtain_dep ⟨U,locus,ext,all⟩ := quotient_locus Z' nat ba hq cut seed
  obtain_dep ⟨V',res,order⟩ := restrict_order Z' ba (Q := Q) (fun x hx => ((hq x).mp hx).1)
  obtain_dep ⟨C,S',z',fam,empty,rel,cba⟩ := ropen_completion_l (ZFC.models_zf_l Z') order
  have fam' : Regular_d N₁ Q V' C S' z' := ⟨fam,empty,rel⟩
  obtain_dep ⟨f,ff,graph⟩ := class_map Z' ba locus res fam'
  obtain_dep ⟨T,K,filt,rule,focus,freq⟩ :=
    positive_trials Z ord reg alg big emb mono Z' e inj full gen trace cut hw pan tr ultra positive exhaust hq
  obtain_dep ⟨O,g,maxO,sub,prob,val⟩ := trial_probability Z' nat ba seed locus hq cut res fam' cba
    ff graph (check_panel Z Z' e inj full big pan) filt focus freq
  exact ⟨Q,U,V',C,S',z',f,g,T,K,O,hq,locus,fun W =>
    ⟨fun h => ⟨locus.1 _ h,ext W h⟩,fun h => all _ h.1 h.2⟩,res,fam',cba,ff,graph,prob,
    filt,rule,maxO,sub,val⟩

include ord reg alg big emb mono inj full gen trace cut hw pan tr ultra positive exhaust in
theoremₛ disintegrated :
    QuotientPrice_d target Γ (e L) (e o) (e R) (e A) (e B) (e w) ∧
    ∃ t T K O, Conditional_d target t Γ (e L) (e o) (e R) (e A) (e B) (e w) ∧
      Trials_d target (e w) (e J) T K ∧
      (∀ Y, N₁.mem Y K ↔ N₁.MemberSubset Y T ∧ Conditioned_d N₁ (e F) (e R) H' (e H) T Y) ∧
      FilterZF.Maximal_d (ℳ := N₁) T O ∧ N₁.MemberSubset K O ∧
      ∀ x r, N₁.mem x (e A) → Payoff_d target (e w) t x r →
        Limit_d target (e w) O (e F) x r := by
  have ba := checked_algebra Z Z' e inj full big
  obtain_dep ⟨Q,U,V',C,S',z',f,g,T,K,O,hq,locus,ext,res,fam',cba,ff,graph,prob,filt,rule,maxO,sub,val⟩ :=
    quotient_trials Z ord reg alg big emb mono Z' e inj full gen trace cut hw pan tr ultra positive exhaust
  obtain_dep ⟨t,out,matchPay⟩ := class_law Z' ba locus res fam' cba prob
    (fun W wu => trace_extends Z ord reg alg big emb Z' e inj full gen trace cut
      (locus.1 W wu) (((ext W).mp wu).2))
    (accepted Z reg alg big emb Z' e inj full gen trace hq)
  refine ⟨⟨Q,V',C,S',z',g,hq,res,fam',cba,prob⟩,t,T,K,O,out,filt,rule,maxO,sub,?_⟩
  intro x r xa pay
  obtain_dep ⟨X,_,xx⟩ := ff.2.2 _ xa
  exact val x X r xx ((matchPay x X r xa ((graph _ _).mp xx).2).mp pay)

end Disintegration
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
