import Formalizations.UniversalNull.FlatCharge
import Formalizations.UniversalNull.StageColumnsSection
import Formalizations.UniversalNull.SectionExtension

/-! The projection of the joint random filter is the prescribed first generic. Evaluate all column names along that projection. -/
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
open Forest Insertion BooleanZF
variable {Φ Ψ Λ : M.Domain} {Ω : M.Domain → Prop}
    (od : Cond_order_d M B R B) (gen : Generic_d M B R B Ω)
    (gb : Ω b)
    (step : Two_step_d M B R B b A T W C S) (oc : Cond_order_d M C S C)
local_alias "firstM" => extension_l M zf B R B Ω
variable (ι : M.Domain → (firstM).Domain)
    (chk : ∀ x s, Check_d M b x s → Qval_d M B R B Ω s (ι x))
    {Q' L' P' : (firstM).Domain}
    (va : Qval_d M B R B Ω A Q') (vt : Qval_d M B R B Ω T L')
    (ord : Cond_order_d firstM Q' L' Q')
    {Ξ : (firstM).Domain → Prop} (gg : Generic_d firstM Q' L' Q' Ξ)
local_alias "twoM" => extension_l firstM (preserves_zf_l od zf gen) Q' L' Q' Ξ
local_alias "both" => Compose_generic_d M B R B C Ω Ξ
local_alias "jointM" => extension_l M zf C S C both
variable (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (vals : FactorValue Z B R b A T t Ω ι Q' L' P')
local_alias "input" => InputFilter Z B R D Ω Ξ
local_alias "outM" => extension_l M zf I J I input
local_alias "pform" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
open Samples Samples.Pricing Samples.Disintegration
local_alias "ez" => preserves_zfc_l od Z gen
local_alias "jointord" => (full_stage_order Z stage part).1
variable (flat : FlatStage_d pairs B R C S D V z I J s u)
    {v' : (firstM).Domain} (sv : Qval_d M B R B Ω s v')
    (nt : NamedCharge_d firstM (ι w) Q' L' P' (ι Y) (ι L) (ι o) v')
variable (sec : ProjectSection_d pairs I J B R l Φ)
    (map : Nmap_d M Φ σ v)
    (nu : NamedCharge_d M w B R b Y L o σ)
    (e : M.Domain → (outM).Domain)
    (ce : ∀ x a, Check_d M C x a → Qval_d M I J I input a (e x))
    {σ' : (firstM).Domain} (vσ : Qval_d M B R B Ω σ σ')

include gen gb stage part vals gg sec ce in
theoremₛ mapped_input :
    ∃ m : (firstM).Domain → (outM).Domain, Function.Injective m ∧
      (∀ x u, (outM).mem u (m x) ↔ ∃ a, (firstM).mem a x ∧ m a = u) ∧
      (∀ x, m (ι x) = e x) ∧
      ∀ a y d, Qval_d M B R B Ω y a → Nmap_d M Φ y d → Qval_d M I J I input d (m a) := by
  obtain ⟨chk,_,_,va,vt,_⟩ := vals
  have gi := input_generic Z gen va vt gb stage part gg
  obtain ⟨oi,hc,high⟩ := full_stage_order Z stage part
  obtain_dep ⟨p,gp⟩ := gi.inhabited
  have gc := gi.upward _ _ gp hc (high _ (gi.proper _ gp).1)
  have eq : projected M B R l input = Ω := by
    rw [← section_pull Z stage.1 sec.2 gi]
    funext x
    apply propext
    constructor
    · rintro ⟨y,xy,gy⟩
      exact (input_column Z gen va vt gb stage gg xy).mp gy
    intro gx
    obtain_dep ⟨y,_,xy⟩ := sec.2.1.2.2 _ (gen.proper _ gx).1
    exact ⟨y,xy,(input_column Z gen va vt gb stage gg xy).mpr gx⟩
  have ext := section_extension Z stage.1 oi sec.1 stage.2.1 stage.2.2.1 gi sec.2 gc e ce
  rw [eq] at ext
  obtain_dep ⟨r,cr,_,_,m,mi,mf,over,read⟩ := ext
  refine ⟨m,mi,mf,?_,read⟩
  intro x
  obtain_dep ⟨a,ca,_⟩ := zf_check_l M zf stage.2.1 x
  rw [qval_unique_l (chk x a ca) (cr x a ca)]
  exact over x

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
