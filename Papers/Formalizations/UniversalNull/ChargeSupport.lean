import Formalizations.UniversalNull.ChargeTrials
import Formalizations.UniversalNull.OrderPrice

/-! A countable family of charges whose supports cover precisely the surviving conditions prices their common quotient. -/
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
open Forest Insertion Samples
open Samples.Pricing Birth Samples.Average Samples.Mesh
variable (alg : BooleanZF.Boolean_d pairs A R z) (locus : Locus_d pairs A R z U Q)
    (ch : Charge_d pairs w A R z f)
    (live : ∀ x r, ent x r f → NonzeroValue_d M r → M.mem x Q)
variable (res : Restricted_d M Q R V) (oq : Cond_order_d M Q V Q)
    (reg : Regular_d M Q V C S o) (big : BooleanZF.Cba_d pairs C S o)

include hw alg locus ch live res reg big in
theoremₛ charge_panel : ∃ J I H G, Trials_d pairs w J I H ∧ Panel_d pairs C S o J G ∧
    ∀ b, M.mem b C → ∀ x, M.mem x b → ∀ r, ent x r f → NonzeroValue_d M r →
      ∃ n, M.mem n w ∧ Frequent_d pairs H G n b := by
  obtain_dep ⟨J,I,H,F,tr,pan,yes,freq⟩ := charge_trials Z hw alg locus ch live
  obtain_dep ⟨G,pg,law⟩ := panel_on_quotient Z hw res reg big pan yes
  refine ⟨J,I,H,G,tr,pg,?_⟩
  obtain_dep ⟨_,_,fg,_⟩ := pg
  intro b hb x xb r xr pos
  obtain_dep ⟨n,hn,fr⟩ := freq _ _ xr pos
  refine ⟨n,hn,frequency_mono Z tr ?_ fr⟩
  intro j hj vote
  obtain_dep ⟨Y,_,jy⟩ := fg.2.2 _ hj
  exact ⟨Y,jy,(law j Y jy).2 x vote b hb xb⟩

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Detecting_d / detecting_m (w A R z Q T) in M using I₀ :=
  ⟪(∃ f, f ∈ T) ∧ Formula.satisfies_cardinalLessOrEqual_iff(T,w) ∧
    (∀ f ∈ T, charge_sat_l(w,A,R,z,f)) ∧
    ∀ x, x ∈ Q ↔ ∃ f ∈ T, ∃ r, entry_sat_l(x,r,f) ∧ nonzeroValue_sat_l(r)⟫

include hw alg locus res reg big in
theoremₛ detecting_price (family : Detecting_d pairs w A R z Q T) :
    ∃ g, Probability_d pairs w C S o g := by
  obtain_dep ⟨⟨f₀,hf₀⟩,⟨j,inj⟩,charges,hit⟩ := family
  obtain_dep ⟨N,fnN,ret⟩ := ZF.injection_retract_l pairs zf inj (fun _ h => h) hf₀
  obtainₛ W,prod' := ⟪w × C⟫ using pairs
  obtainₛ B,cut := ⟪u ∈ W | ∃ i b f, kpair_sat_l(u,i,b) ∧ entry_sat_l(i,f,N) ∧
    ∃ x ∈ b, ∃ r, entry_sat_l(x,r,f) ∧ nonzeroValue_sat_l(r)⟫
  have levels i (hi : M.mem i w) : ∃ J I L G, Trials_d pairs w J I L ∧ Panel_d pairs C S o J G ∧
      ∀ b, M.mem b C → ent i b B → ∃ n, M.mem n w ∧ Frequent_d pairs L G n b := by
    obtain_dep ⟨f,hf,if'⟩ := fnN.2.2 _ hi
    obtain_dep ⟨J,I,L,G,tr,pg,ok⟩ := charge_panel Z hw alg locus (charges _ hf)
      (fun _ _ xr pos => (hit _).mpr ⟨f,hf,_,xr,pos⟩) res reg big
    refine ⟨J,I,L,G,tr,pg,?_⟩
    rintro b hb ⟨u,key,hu⟩
    obtain_dep ⟨_,_,_,g,k,ig,x,xb,r,xr,pos⟩ := (cut _).mp hu
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key k
    obtain rfl := fnN.1.2 _ _ _ if' ig
    exact ok _ hb _ xb _ xr pos
  obtain_dep ⟨_,_,_,_,_,g,_,_,_,_,_,pf,_⟩ := countableBlend_in_model Z w C S o B hw
    (finitary Z big) levels (by
      intro b hb ne
      obtain_dep ⟨x,xb⟩ := nonempty_open Z reg ne
      obtain_dep ⟨f,hf,r,xr,pos⟩ := (hit x).mp ((((reg.1 _).mp hb).1 _ xb).1)
      obtain_dep ⟨i,hi,fi⟩ := inj.1.2.2 _ hf
      obtain_dep ⟨u,key⟩ := (pairs).total i b
      exact ⟨i,hi,u,key,(cut _).mpr ⟨(prod' _).mpr ⟨i,hi,b,hb,key⟩,i,b,f,key,
        ret _ _ fi,x,xb,r,xr,pos⟩⟩)
  exact ⟨g,pf⟩

include hw alg locus res oq in
theoremₛ detecting_order (family : Detecting_d pairs w A R z Q T) :
    OrderPrice_d pairs w Q V := by
  obtain_dep ⟨C,S,o,fam,empty,ord,bc⟩ := ropen_completion_l zf oq
  have ro : Regular_d M Q V C S o := ⟨fam,empty,ord⟩
  obtain_dep ⟨g,pg⟩ := detecting_price Z hw alg locus res ro bc family
  exact ⟨C,S,o,g,ro,bc,pg⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
