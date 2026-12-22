import Formalizations.UniversalNull.MappedExpectation
import Formalizations.UniversalNull.PartExpectation

/-! Replace the integrand on an old Boolean algebra of opens without assuming that it remains complete in the extension. -/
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
variable (op : OrderedOpens_d M E z)
    (ag : MarkAgreement_d M w T x U y)
    (avail : ∀ J F, Panel_d pairs B E z J F → ∃ f, Column_d pairs w J F T x f)
    (est : Expected_d pairs w B E z σ U y r)

include Z op ag in
theoremₛ open_agreement (st : State_d pairs B E z W)
    (p : Reading_d pairs w T W x r) (q : Reading_d pairs w U W y s) : ValueEq_d M r s := by
  have near n i j (ni : ent n i r) (nj : ent n j s) :
      (∀ a, M.mem a i → M.mem a j ∨ a = j) ∧ (∀ a, M.mem a j → M.mem a i ∨ a = i) := by
    have hn := p.1.1.input_mem_of_pairMember ni
    have hi := p.1.1.output_mem_of_pairMember ni
    have hj := q.1.1.output_mem_of_pairMember nj
    obtain ⟨X,hx,mx⟩ := (p.2 _ hn _ hi).mp ni
    obtain ⟨Y,hy,my⟩ := (q.2 _ hn _ hj).mp nj
    obtain ⟨a,ax,ay,_⟩ := three_open_votes Z op st hx hy hy
    exact ag _ hn _ hi _ hj _ _ mx my ⟨a,ax,ay⟩
  exact ⟨fun _ _ _ a b => (near _ _ _ a b).1,fun _ _ _ b a => (near _ _ _ a b).2⟩

include hw op ag avail est in
theoremₛ replace_moment : Expected_d pairs w B E z σ T x r := by
  obtain_dep ⟨hr,J,I,H,F,g,s,pan,tr,ultra,agree,col,ms,rs⟩ := est
  obtain_dep ⟨f,cf⟩ := avail _ _ pan
  obtain_dep ⟨t,mt⟩ := mean_exists Z hw tr cf.1
  have st : ValueEq_d M s t := by
    apply mean_eq Z hw tr ultra col.1 cf.1 ms mt
    intro j hj
    obtain_dep ⟨W,_,jw⟩ := pan.choose_spec.2.1.2.2 _ hj
    have eq := open_agreement Z op ag (pan.choose_spec.2.2 _ _ jw)
      (reading_at Z cf hj jw) (reading_at Z col hj jw)
    exact ⟨eq.2,eq.1⟩
  exact ⟨hr,J,I,H,F,f,t,pan,tr,ultra,agree,cf,mt,value_agreement Z hr
    (mean_real Z hw tr col.1 ms) (mean_real Z hw tr cf.1 mt) rs st hw⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
