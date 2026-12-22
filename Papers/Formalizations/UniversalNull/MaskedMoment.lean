import Formalizations.UniversalNull.MaskedVote
import Formalizations.UniversalNull.ExpectedSections
import Formalizations.UniversalNull.PullIntegral

/-! A masked moment may be presented on a different algebra and computed with a different panel. Recover its value on one common panel. -/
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

    (ba : Cba_d pairs A E o)
    (nt : NamedCharge_d M w D R b A E o t)
    (nu : NamedCharge_d M w D R b A E o u)
local_alias "atD" => extension_l M zf D R D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D R D
local_alias "ezD" => preserves_zfc_l ord Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D R D Ω s (e x)
open Samples.Pricing
open Compression Samples.Disintegration RandomInput
variable (nc : NamedCharge_d M w D R b C L c v)
    (ta : TruthDigits_d M w D R b t A B T)
    (tb : TruthDigits_d M w D R b v C B U) (hy : M.mem y C)
variable (mask : NameMask_d M D R b t v W x y) (wb : M.mem W B)
    (pan : Panel_d pairs B S z J F) (col : Column_d pairs w J F T x f)
    (row : Column_d pairs w J F U y g)
    (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (pr : Probability_d pairs w B S z σ)
    (cost : ∀ x r s, ent x r σ → Limit_d pairs w H F x s → ValueEq_d M r s)

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate MaskedMoment_d / maskedMoment_m (w D R b B S z σ t x W r) in M using Λ :=
  ⟪∃ C L c v U y, namedCharge_sat_l(w,D,R,b,C,L,c,v) ∧ y ∈ C ∧
    nameMask_sat_l(D,R,b,t,v,W,x,y) ∧ truthDigits_sat_l(w,D,R,b,v,C,B,U) ∧
    expected_sat_l(w,B,S,z,σ,U,y,r)⟫

theoremₛ real_moment (mom : MaskedMoment_d pairs w D R b B S z σ t x W r) :
    UnitReal_d pairs w r := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,est⟩ := mom
  exact est.1

include nc mask in
theoremₛ moment_of_integral (charge : Charge_d pairs w C L c μ)
    (int : IntegratesTo_d pairs w D R b B S z C L c σ v μ) (yr : ent y r μ) :
    MaskedMoment_d pairs w D R b B S z σ t x W r := by
  obtain_dep ⟨U,truth,law⟩ := charge_expected Z charge int
  exact ⟨C,L,c,v,U,y,nc,charge.1.choose_spec.2.input_mem_of_pairMember yr,
    mask,truth,law y r yr⟩

include hw alg hx ord reg onto hb top nt ta wb pan col tr ultra pr cost in
theoremₛ moment_on_panel (mom : MaskedMoment_d pairs w D R b B S z σ t x W r)
    (cut : CutMean_d pairs s W f H F J w) : ValueEq_d M s r := by
  obtain_dep ⟨C,L,c,v,U,y,nc,hy,mask,tb,est⟩ := mom
  have real := truth_realizations Z ord reg hb top tb nc
  obtain_dep ⟨g,row⟩ := column_exists Z enum onto ord hw reg alg tb.1 hy real pan
  obtain_dep ⟨a,ma⟩ := mean_exists Z hw tr row.1
  have ha := mean_real Z hw tr row.1 ma
  have sa := masked_mean Z hw alg hx ord reg enum onto hb top nt nc ta tb hy mask wb pan col row tr ultra cut ma
  have own : Expected_d pairs w B S z σ U y a := by
    refine ⟨ha,J,I,H,F,g,a,pan,tr,ultra,?_,row,ma,same_digit_value Z ha⟩
    obtain_dep ⟨_,_,_,ff,lim⟩ := limits_exist Z hw ultra B F
    intro d hd u du
    obtain_dep ⟨v,_,dv⟩ := ff.2.2 _ hd
    exact ⟨v,lim _ _ dv,cost _ _ _ du (lim _ _ dv)⟩
  have apart := separate_payoffs Z hy ord reg enum onto real
  have ar := expected_unique Z hw (charge_of_price Z pr)
    (fun n hn => digit_cuts Z hw alg ⟨n,hn⟩ apart) own est
  obtain_dep ⟨h,ph,ms⟩ := cut
  exact eq_chain Z hw (mean_real Z hw tr ph.1 ms) ha est.1 sa ar

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
