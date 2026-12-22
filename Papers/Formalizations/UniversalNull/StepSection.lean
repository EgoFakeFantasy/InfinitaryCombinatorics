import Formalizations.UniversalNull.AdjointSection
import Formalizations.UniversalNull.RandomStage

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

include od oc top in
theoremₛ step_section (step : Two_step_d M D V D b A T W C S) (nt : Name_d M D T)
    (ct : KPair_d M c b t) (hc : M.mem c C) (high : ∀ p, M.mem p C → ent p c S)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s) :
    ∃ L, Section_d pairs C S D V f L ∧ ∀ i x, ent i x L ↔ M.mem i D ∧ KPair_d M x i t := by
  obtainₛ L,fl,read := ⟪i ∈ D ↦ x ∈ C | kpair_sat_l(x,i,t)⟫ using pairs
  case total => exact fun i _ => (pairs).total i t
  case unique => exact fun _ _ _ _ => (pairs).unique
  case bound =>
    intro i x hi xt
    obtain_dep ⟨y,yt,yc⟩ := two_step_lift_l od zf step oc nt hc ct (r := i)
      ⟨hi,proper Z hi,top _ hi⟩
    exact (pairs).unique yt xt ▸ yc.1
  have proj i x (ix : ent i x L) := (coord x i).mpr
    ⟨fl.output_mem_of_pairMember ix,t,((read _ _).mp ix).2⟩
  refine ⟨L,⟨fl,proj,?_⟩,read⟩
  intro p i j q pi jq
  obtain_dep ⟨hp,s,ps⟩ := (coord _ _).mp pi
  obtain ⟨hj,qt⟩ := (read _ _).mp jq
  have hi := ((two_step_mem_l step ps).mp hp).2.1
  have rel := ((two_step_le_l step hp hc ps ct).mp (high _ hp)).2
  exact (two_step_le_l step hp (fl.output_mem_of_pairMember jq) ps qt).trans
    ⟨fun h => h.1.2.2,fun h => ⟨⟨hi.1,hi.2.1,h⟩,rel⟩⟩

theoremₛ stage_section {Φ Ψ Λ} (stage :
    RandomStage_d pairs w P e J d X Y z A T t N C K c f D V F U Λ Ψ Φ) :
    ∃ L, Section_d pairs C K e J f L ∧ (∀ i x, ent i x L ↔ M.mem i e ∧ KPair_d M x i t) ∧
      ∀ i x a, ent i x L → ent i a Φ → Rpr_d C K C x a := by
  obtain_dep ⟨ord,_,roof,_,_,names,_,step,big,ct,hc,high,_,pr,coord,ro,_,emb,_,_,_,_,read⟩ := stage
  obtain_dep ⟨L,sec,col⟩ := step_section Z ord big roof step names.2.1 ct hc high coord
  refine ⟨L,sec,col,?_⟩
  intro i x a ix ia
  obtain_dep ⟨_,u,pu,ua⟩ := (read _ _).mp ia
  exact section_principal Z ord pr sec ix pu ((ro.1 _).mp (emb.1.function.output_mem_of_pairMember ua))
    ((emb.2.1 _ _).mp ua).2

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
