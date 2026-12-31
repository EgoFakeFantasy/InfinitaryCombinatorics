import Formalizations.UniversalNull.FlatTransport
import Formalizations.UniversalNull.PointMaps
import Formalizations.UniversalNull.FactorFilter
import Formalizations.UniversalNull.CompletionPoints

/-! A code for lifting a name over a full random factor to its positive Boolean completion. -/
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

variable (Λ₀ : kpair_convention_l.Interpretation M) in
set_predicate FlatStage_d / flatStage_m (B R C S D V z I J s u) in M using Λ₀ :=
  ⟪∃ h a, openPart_sat_l(C,S,D,V,z,I,J,h) ∧ pointMap_sat_l(C,S,I,J,C,h) ∧
    flat_sat_l(B,R,B,C,s,a) ∧ nmap_sat_l(h,a,u)⟫

include stage part in
theoremₛ full_stage_order :
    Cond_order_d M I J I ∧ M.mem C I ∧ ∀ x, M.mem x I → ent x C J := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,hc,_,_,_,_,ro,ba,_⟩ := stage
  obtain ⟨_,ht,high⟩ := positive_opens Z hc ro ba part.1
  exact ⟨part_order Z ba (fun _ h => h) part,ht,fun x hx => (part.2 _ _).mpr ⟨hx,ht,high x hx⟩⟩

include stage part in
theoremₛ flatten_stage (s : M.Domain) :
    ∃ u, Name_d M I u ∧ FlatStage_d pairs B R C S D V z I J s u := by
  have ⟨oi,_,hi⟩ := full_stage_order Z stage part
  obtain_dep ⟨_,_,_,_,_,_,_,_,big,_,_,_,_,_,_,ro,ba,_⟩ := stage
  obtain_dep ⟨h,op,dense⟩ := completion_points Z big ro ba part
  obtain_dep ⟨a,fl⟩ := flat_exists_l M zf B R B C s
  obtain_dep ⟨u,map⟩ := nmap_exists_l M zf h a
  have name := nmap_name_l M zf (fun _ _ ax => (dense.domain _ _ ax).2.1) map
  exact ⟨u,name,h,a,op,(point_map_iff Z oi hi).mpr ⟨op.2.2.2.1,dense⟩,fl,map⟩

include gb stage part vals ord gg in
theoremₛ flat_stage_value (flat : FlatStage_d pairs B R C S D V z I J s u)
    {v : (firstM).Domain} (sv : Qval_d M B R B Ω s v)
    {a : (twoM).Domain} (va' : Qval_d firstM Q' L' Q' Ξ v a) :
    ∃ m : (twoM).Domain → (outM).Domain,
      (∀ x y, (twoM).mem x y ↔ (outM).mem (m x) (m y)) ∧
      Function.Injective m ∧ Function.Surjective m ∧
      (∀ x y, Gval_d firstM Q' L' Q' Ξ (ι x) y ↔ Gval_d M I J I input x (m y)) ∧
      Qval_d M I J I input u (m a) := by
  obtain_dep ⟨h,d,op,pt,fl,map⟩ := flat
  have ⟨oi,_,hi⟩ := full_stage_order Z stage part
  have dense := ((point_map_iff Z oi hi).mp pt).2
  obtain_dep ⟨ck,_,_,va,vt,_⟩ := vals
  have gi := input_generic Z gen va vt gb stage part gg
  obtain_dep ⟨_,_,_,_,_,_,_,st,big,_,_,_,_,_,_,ro,_⟩ := stage
  have gc := (two_step_compose_l od zf gen st big gb va vt gg).1
  obtain_dep ⟨l,mem,li,lo,over,read⟩ := double_values Z od gen gb st big ι ck va vt ord gg
  obtain_dep ⟨j,eval',rel,ji,jo,base⟩ :=
    completion_values Z big op dense gc gi (input_filter_iff Z ro)
  exact ⟨j ∘ l,fun _ _ => (mem _ _).trans (rel _ _),ji.comp li,jo.comp lo,
    fun _ _ => (over _ _).trans (base _ _),eval' _ _ _ (read _ _ _ _ fl sv va') map⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
