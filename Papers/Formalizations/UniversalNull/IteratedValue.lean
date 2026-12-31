import Formalizations.UniversalNull.ConditionalEstimate
import Formalizations.UniversalNull.TruthRealizations
import Formalizations.UniversalNull.ExpectedSections

/-! Compute the integral of a bounded conditional expectation using the given integrated charge, without choosing its presentation in advance. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}
variable (alg : Cba_d pairs B S z) (tab : Pricing.Table_d M w A B T)
    (hx : M.mem x A) (n : Mesh Z hw)

open Forest Insertion Samples.Disintegration
variable (ord : Cond_order_d M D R D) (reg : Forest.Regular_d M D R B S z)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b R)
    (st : State_d pairs B S z U)
    (fv : fn V n.val A) (pg : Profile_d pairs w n.val g)
    (read : ∀ i, M.mem i n.val → ∀ v r, ent i v V → ent i r g → Reading_d pairs w T U v r)
    (truth : TruthDigits_d M w D R b t A B T)
    (nt : NamedCharge_d M w D R b A E o t)
local_alias "atD" => extension_l M zf D R D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D R D
local_alias "ezD" => preserves_zfc_l ord Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D R D Ω s (e x)
variable (cuts : DigitCuts_d pairs w A E o X x n.val V)
    (pan : Panel_d pairs B S z J F)
    (paid : Profile_d pairs w n.val h)
    (co : ∀ i r, ent i r h ↔ ∃ v, ent i v V ∧ ent v r σ)
    (mix : ∀ v r, ent v r σ → ∃ q s, Column_d pairs w J F T v q ∧
      Mean_d pairs w H q s ∧ ValueEq_d M r s)
variable (integral : ConditionalValue Z ord b t w A E o X x Q y)
    (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (price : Charge_d pairs w A E o σ)
    (avail : ∀ n, M.mem n w → ∃ V, DigitCuts_d pairs w A E o X x n V)
    (direct : Expected_d pairs w A E o σ X x s)

variable (int : IntegratesTo_d pairs w D R b B S z A E o γ t σ)
    (tab' : Pricing.Table_d M w C B Q)
    (real : Realizations Z D R w C L c d Q) (hy : M.mem y C)
    (outer : Expected_d pairs w B S z γ Q y r)

include hw reg onto hb top nt integral price avail direct int alg tab' real hy in
theoremₛ integrate_conditional :
    ∃ r, Expected_d pairs w B S z γ Q y r ∧ ValueEq_d M r s := by
  obtain_dep ⟨T,J,I,H,F,h,u,truth,rep,charge,means,ag⟩ := int
  obtain_dep ⟨panel,tr,ultra,_,cost,lim,agree⟩ := rep
  obtain_dep ⟨f,col⟩ := column_exists Z enum onto ord hw reg alg tab' hy real panel
  obtain_dep ⟨r,mr⟩ := mean_exists Z hw tr col.1
  have hr := mean_real Z hw tr col.1 mr
  refine ⟨r,⟨hr,J,I,H,F,f,r,panel,tr,ultra,?_,col,mr,same_digit_value Z hr⟩,?_⟩
  · intro v hv a va
    obtain_dep ⟨a',_,va'⟩ := cost.1.choose_spec.2.2.2 _ hv
    exact ⟨a',lim _ _ va',agree _ _ _ va va'⟩
  have mix : ∀ v r, ent v r σ → ∃ q s, Column_d pairs w J F T v q ∧
      Mean_d pairs w H q s ∧ ValueEq_d M r s := by
    intro v r vr
    obtain_dep ⟨s,_,vs⟩ := charge.1.choose_spec.2.2.2 _ (price.1.choose_spec.2.input_mem_of_pairMember vr)
    obtain_dep ⟨q,cv,ms⟩ := means _ _ vs
    exact ⟨q,s,cv,ms,ag _ _ _ vr vs⟩
  exact conditional_identity Z hw ord reg enum onto hb top truth nt panel mix integral
    tr ultra price avail direct col mr

include hw reg onto hb top nt integral price avail direct int alg tab' real hy outer in
theoremₛ iterated_value (base : Charge_d pairs w B S z γ) : ValueEq_d M r s := by
  obtain_dep ⟨a,exp,eq⟩ := integrate_conditional Z hw alg ord reg enum onto hb top nt integral
    price avail direct int tab' real hy
  have apart := separate_payoffs Z hy ord reg enum onto real
  have unique := expected_unique Z hw base (fun n hn => digit_cuts Z hw alg ⟨n,hn⟩ apart) outer exp
  exact value_agreement Z outer.1 exp.1 direct.1 unique eq hw

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
