import Formalizations.UniversalNull.DenseRectangles
import Formalizations.UniversalNull.EventClosure
import Formalizations.UniversalNull.CompatibleRead
import Formalizations.UniversalNull.SampleSupport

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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable (ord : Cond_order_d M e J e) (names : FactorNames_d M e J A T t)
    (step : Two_step_d M e J e d A T N C K) (dst : Cond_order_d M C K C)
    (ro : Regular_d M C K D V z)
    (eval : Evaluates_d M w P e J d A C D L Λ) (hk : M.mem k w)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Publishes_d / publishes_m (w P k μ s R e J d A L C H) in M using I₀ :=
  ⟪∀ q ∈ s, ∀ y ∈ C, entry_sat_l(q,y,H) → ∃ p h U u,
    kpair_sat_l(y,p,h) ∧ CantorMass.clopen_sat_l(w,P,U) ∧ check_sat_l(d,U,u) ∧
    RandomInput.rect_sat_l(e,J,A,L,u,p,h) ∧ ∀ j ∈ U, ∀ b ∈ P, Prefix.unary_sat_l(w,k,b,j) →
      ∃ a ∈ s, entry_sat_l(a,q,R) ∧ ∀ p' ∈ e, entry_sat_l(p',p,J) → atLabel_sat_l(μ,b,a,p')⟫

include ord names step dst ro eval in
theoremₛ birth_support (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (column : ∀ r X, ent r X Φ → ∀ x, M.mem x X → ∀ p h, KPair_d M x p h → Cmp_d M e J e p r)
    (cl : ∀ q Y, ent q Y Ψ → EventClosure_d M C K H q Y)
    (table : Publishes_d pairs w P k μ s R e J d A L C H) :
    SampleSupport_d pairs w P μ s R e J k D V z Φ Ψ Λ := by
  intro m hm a ha r hr q hq U tube X Y W rx qy uw l hl nz lx ly lw
  obtain_dep ⟨x,hx,xl⟩ := positive_member Z ro hl nz
  obtain_dep ⟨cu,u,check,event⟩ := (eval.2 _ _).mp uw
  obtain_dep ⟨y,yx,h,hh,yh,p,g,hp,rect⟩ :=
    event_rectangle Z dst ro event (((ro.2.2 _ _).mp lw).2.2 _ xl)
  obtain_dep ⟨j,jy,f,hf,qf,jf⟩ :=
    ((cl _ _ qy x).mp (((ro.2.2 _ _).mp ly).2.2 _ xl)).2 y yx
  obtain_dep ⟨p',g',U',u',fp,cu',check',rect',read⟩ := table q hq f hf qf
  have jh := dst.trans j y h jy.1 yx.1 hh jy.2.2 yh
  obtain_dep ⟨_,_,_,_,v,vu,vu'⟩ := common_rectangle Z ord names step eval.1 enum onto hh hf hp cu
    check rect fp cu' check' rect' ⟨j,⟨jy.1,jy.2.1,jh⟩,jf⟩
  obtain_dep ⟨_,b,hb,bv,ag⟩ := (tube v).mp vu
  obtain_dep ⟨a',ha',aq,marked⟩ := read _ vu' _ hb bv
  obtain_dep ⟨t',i,ji,_⟩ := (step.conditions _).mp jy.1
  have tp := ((two_step_le_l step jy.1 hf ji fp).mp jf).1.2.2
  have jl := ((ro.1 _).mp hl).2.1 _ _ yx.1 jy (((ro.1 _).mp hl).2.1 _ _ hx yx xl)
  obtain_dep ⟨b',bt,br⟩ := column _ _ rx _ (((ro.2.2 _ _).mp lx).2.2 _ jl) _ _ ji
  exact ⟨b,hb,ag,a',ha',aq,b',bt.1,br,marked _ bt.1
    (ord.trans _ _ _ bt.1 ((two_step_mem_l step ji).mp jy.1).2.1.1
      ((two_step_mem_l step fp).mp hf).2.1.1 bt.2.2 tp)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
