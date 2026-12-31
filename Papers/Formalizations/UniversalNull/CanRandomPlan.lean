import Formalizations.UniversalNull.LowerMarks
import Formalizations.UniversalNull.FibreInside
import Formalizations.UniversalNull.ChoosePlan
import Formalizations.UniversalNull.PoolPlan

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
open RandomInput
variable {Λ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (oe : Cond_order_d M E J E) (hc : M.mem c E) (high : ∀ v, M.mem v E → ent v c J)
    (pq : Projection_d pairs E J D V q) (paid : Fa_d pairs w D V b E J q)
    (names : FactorNames_d M D V A T t) (step : Two_step_d M D V D b A T W C S)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (ck : Check_d M b w k)
    (names₁ : FactorNames_d M E J A₁ T₁ t₁) (step₁ : Two_step_d M E J E c A₁ T₁ W₁ X R)
    (big : Cond_order_d M X R X)
    (pr₁ : Projection_d pairs X R E J g) (old : Section_d pairs X R E J g L)
    (co : ∀ x p, ent x p g ↔ M.mem x X ∧ ∃ s, KPair_d M x p s)
    (cl : Check_d M c w l)
    (comp : Composite_d M g q h)

include hw py oc hb top onto oe hc high pq names step coord ck names₁ step₁ big pr₁ old
    co cl comp in
theoremₛ can_random_plan_over
    (marks : MatchedSlots_d M w P D V b A t k C E J c A₁ t₁ l X Λ) :
    CanPlan Z od w b C S f X R h E J q L Λ := by
  intro Ω gs e chk inj full U' lower Q' dst P' src
  have ez := ezD gs
  obtain_dep ⟨G',rg,ou,_⟩ := live_cut Z ez e inj full lower oc
  obtain_dep ⟨R',rr,oq',oq⟩ := live_cut Z ez e inj full dst big
  obtain_dep ⟨S',rs,small,op⟩ := live_cut Z ez e inj full src oe
  obtain ⟨hc',great⟩ := quotient_top Z pq gs e src op hc high
  obtain_dep ⟨H',view⟩ := pool_view Z od oe pq gs hb top e chk inj full src op small enum onto W₁
  obtain_dep ⟨lst,all⟩ := extension_countable_l zf (B := D) (R := V) (z := D) (G := Ω) enum onto
  obtain_dep ⟨Z₀,N',O',B',R₀',z',a',k',rand,ro,alg,pos,low,below⟩ :=
    lower_marks Z hw py od oc gs top e chk inj full lower rg step coord names ck marks
  have dst' := cut_steps Z e inj src co pr₁ comp dst
  have source : ∀ x, (atD Ω).mem x P' → ∃ p, M.mem p E ∧ e p = x := by
    intro x hx
    obtain_dep ⟨p,hp,_,eq⟩ := (src _).mp hx
    exact ⟨p,hp,eq⟩
  obtain_dep ⟨H,D₀,V₀,n,B₀,O₀,a,p,i,h',Φ,plan,mark⟩ :=
    pool_plan_over Z hw py ez e inj full oe names₁ step₁ big small view lst all source op dst' oq old co oq'
      rand ro alg pos low high cl hc' great (fun _ _ h => ((rr _ _).mp h).2.2) below
  exact ⟨H,⟨G',R',S',rg,ou,rr,oq',rs,small,D₀,V₀,n,B₀,O₀,a,p,i,h',Φ,plan⟩,mark⟩

/- Specialization retaining the priced interface. -/
include hw py oc hb top onto oe hc high pq paid names step coord ck names₁ step₁ big pr₁ old
    co cl comp in
theoremₛ can_random_plan
    (marks : MatchedSlots_d M w P D V b A t k C E J c A₁ t₁ l X Λ) :
    CanPlan Z od w b C S f X R h E J q L Λ := by
  exact can_random_plan_over Z hw py od oc hb top enum onto oe hc high pq names step coord ck names₁ step₁ big pr₁ old co cl comp marks

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
