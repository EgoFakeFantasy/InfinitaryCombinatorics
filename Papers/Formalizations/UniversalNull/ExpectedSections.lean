import Formalizations.UniversalNull.SeparateDigits
import Formalizations.UniversalNull.SectionIntegral
import Formalizations.UniversalNull.ChangedInput

/-! The old-section tables and the named-charge digit tables use the same notion of expectation. -/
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
variable (cuts : DigitCuts_d pairs w B S z T x n.val V)
    (pan : Panel_d pairs B S z J F)
    (col : Column_d pairs w J F T x f)
    (cost : Charge_d pairs w B S z σ)
    (paid : Profile_d pairs w n.val h)
    (read : ∀ i r, ent i r h ↔ ∃ v, ent i v V ∧ ent v r σ)
open Forest Insertion
variable (ord : Cond_order_d M D R D) (reg : Forest.Regular_d M D R B S z)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b R)

include hw in
theoremₛ section_expected (int : SectionIntegral_d pairs w B S z σ T u) (xr : ent x r u) :
    Expected_d pairs w B S z σ T x r := by
  obtain_dep ⟨J,I,H,F,pan,tr,ultra,ag,cols⟩ := int
  obtain_dep ⟨f,col,mr⟩ := cols _ _ xr
  have hr := mean_real Z hw tr col.1 mr
  refine ⟨hr,J,I,H,F,f,r,pan,tr,ultra,?_,col,mr,same_digit_value Z hr⟩
  obtain_dep ⟨_,_,_,ff,lim⟩ := limits_exist Z hw ultra B F
  intro y hy a ya
  obtain_dep ⟨b,_,yb⟩ := ff.2.2 _ hy
  exact ⟨b,lim _ _ yb,ag _ _ _ ya (lim _ _ yb)⟩

theoremₛ charge_expected (cost : Charge_d pairs w A V o f)
    (int : IntegratesTo_d pairs w D R b B S z A V o g t f) :
    ∃ T, TruthDigits_d M w D R b t A B T ∧
      ∀ x r, ent x r f → Expected_d pairs w B S z g T x r := by
  obtain_dep ⟨T,J,I,H,G,h,u,truth,rep,charge,means,ag⟩ := int
  obtain_dep ⟨pan,tr,ultra,_,price,lim,equal⟩ := rep
  refine ⟨T,truth,?_⟩
  intro x r xr
  obtain_dep ⟨s,_,xs⟩ := charge.1.choose_spec.2.2.2 x (cost.1.choose_spec.2.input_mem_of_pairMember xr)
  obtain_dep ⟨q,col,mr⟩ := means _ _ xs
  refine ⟨(cost.2.1 _ _ xr).1,J,I,H,G,q,s,pan,tr,ultra,?_,col,mr,ag _ _ _ xr xs⟩
  intro y hy a ya
  obtain_dep ⟨b,_,yb⟩ := price.1.choose_spec.2.2.2 _ hy
  exact ⟨b,lim _ _ yb,equal _ _ _ ya yb⟩

include hw cost in
theoremₛ expected_unique (available : ∀ n, M.mem n w → ∃ V, DigitCuts_d pairs w B S z T x n V)
    (left : Expected_d pairs w B S z σ T x r) (right : Expected_d pairs w B S z σ T x s) :
    ValueEq_d M r s := by
  apply compare_means Z hw left.1 right.1 (1+(1+(1+1))) (1+(1+(1+1)))
  intro n
  obtain_dep ⟨V,cuts⟩ := available n.val n.mem
  obtain_dep ⟨h,pr,co⟩ := cut_profile Z hw n cuts cost
  refine ⟨h,h,pr,pr,?_,?_,?_⟩
  · simpa only [add_mul,one_mul] using expected_estimate Z hw n cuts pr co left
  · simpa only [add_mul,one_mul] using expected_estimate Z hw n cuts pr co right
  intro i hi a b ia ib
  have ea : a = atVoter Z pr hi := (pr i hi).choose_spec.2.2 a ia
  have eb : b = atVoter Z pr hi := (pr i hi).choose_spec.2.2 b ib
  subst a b
  exact same_digit_value Z (voter_real Z pr hi)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
