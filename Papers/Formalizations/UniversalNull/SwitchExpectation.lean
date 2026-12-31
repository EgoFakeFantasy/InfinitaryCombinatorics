import Formalizations.UniversalNull.CheckedSwitch
import Formalizations.UniversalNull.MappedMoment
import Formalizations.UniversalNull.SwitchedVotes

/-! A masked moment on the full random algebra is an ordinary expectation of a switched column on the source algebra. No division by the mass of the mask is used. -/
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
open Forest Insertion Samples.Disintegration RandomInput

variable (ord : Cond_order_d M D R D) (reg : Forest.Regular_d M D R B S z)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b R)
    (alg : Cba_d pairs B S z) (nt : NamedCharge_d M w D R b K L c t)
    (truth : TruthDigits_d M w D R b t K B U)
    (src : Boolean_d pairs A E o) (inc : Bh_d pairs A E o B S z h)
    (tab : Pricing.Table_d M w K A T) (hx : M.mem x K)
    (move : ∀ n, M.mem n w → ∀ k, M.mem k w → ∀ X Y, Mark_d M T x n k X →
      ent X Y h → Mark_d M U x n k Y)
    (pan : Panel_d pairs A E o J F) (big : Panel_d pairs B S z J G)
    (pass : ∀ j, M.mem j J → ∀ X Y, ent X Y h →
      (Samples.Vote_d M F X j ↔ Samples.Vote_d M G Y j))

include truth inc tab hx move pan big pass in
theoremₛ pull_mark_column (col : Column_d pairs w J G U x f) :
    Column_d pairs w J F T x f := by
  refine ⟨col.1,?_⟩
  intro j hj a r ja jr
  obtain_dep ⟨d,_,jd⟩ := big.choose_spec.2.1.2.2 _ hj
  have read := col.2 _ hj _ _ jd jr
  refine ⟨read.1,?_⟩
  intro n hn k hk
  obtain_dep ⟨X,hX,mx,one⟩ := tab _ hx _ hn _ hk
  obtain_dep ⟨Y,_,xy⟩ := inc.function.2.2 _ hX
  have my := move _ hn _ hk _ _ mx xy
  have test := (vote_at Z pan ja X).symm.trans ((pass _ hj _ _ xy).trans (vote_at Z big jd Y))
  obtain_dep ⟨Y',_,_,two⟩ := truth.1 _ hx _ hn _ hk
  rw [read.2 _ hn _ hk]
  constructor
  · rintro ⟨W,wd,mw⟩
    exact ⟨X,test.mpr (((two _ mw).symm.trans (two _ my)) ▸ wd),mx⟩
  rintro ⟨V,va,mv⟩
  exact ⟨Y,test.mp ((one _ mv).symm ▸ va),my⟩

include hw ord reg onto hb top alg nt truth src inc tab hx move in
theoremₛ switch_expectation (pr : Charge_d pairs w A E o p) (ps : Probability_d pairs w B S z σ)
    (margin : Marginal_d M h p σ) (mask : ent a W h) (sw : SwitchedTable_d pairs w K A E o a T Q)
    (mom : MaskedMoment_d pairs w D R b B S z σ t x W r) :
    Expected_d pairs w A E o p Q x r := by
  obtain_dep ⟨J,I,H,G,tr,big,_,ultra,law⟩ := votes_for_charge Z hw alg.toBoolean_d (charge_of_price Z ps)
  obtain_dep ⟨F,pan,pass⟩ := project_panel_finite Z big src inc
  have cost := projected_cost Z hw pr (charge_of_price Z ps) inc margin tr ultra pass law
  obtain_dep ⟨f,col⟩ := column_exists Z enum onto ord hw reg alg truth.1 hx
    (truth_realizations Z ord reg hb top truth nt) big
  have low := pull_mark_column Z truth inc tab hx move pan big pass col
  obtain_dep ⟨g,cut⟩ := restrict_votes Z hw low.1 F a
  obtain_dep ⟨s,ms⟩ := mean_exists Z hw tr cut.1
  have cm := map_cut_mean Z (r := s) (X := a) (f := f) (H := H) (F := F) (J := J)
    (w := w) ⟨g,cut,ms⟩ (fun j hj => pass _ hj _ _ mask)
  have eq := moment_on_panel Z hw alg hx ord reg enum onto hb top nt truth
    (inc.function.output_mem_of_pairMember mask) big col tr ultra ps law mom cm
  refine ⟨real_moment Z mom,J,I,H,F,g,s,pan,tr,ultra,?_,
    switched_column Z tab hx sw pan low cut,ms,eq.2,eq.1⟩
  obtain_dep ⟨_,_,_,ff,lim⟩ := limits_exist Z hw ultra A F
  intro x hx v xv
  obtain_dep ⟨d,_,xd⟩ := ff.2.2 _ hx
  exact ⟨d,lim _ _ xd,cost _ _ _ xv (lim _ _ xd)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
