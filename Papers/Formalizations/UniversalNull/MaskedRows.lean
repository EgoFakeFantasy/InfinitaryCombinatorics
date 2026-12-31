import Formalizations.UniversalNull.MaskedConditional
import Formalizations.UniversalNull.PartExpectation

/-! Panel representations of the two masked means can be independent. Only the expectations of corresponding threshold events must agree. -/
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
    (st : State_d pairs B S z U)
    (fv : fn V n.val A) (pg : Profile_d pairs w n.val g)
    (read : ∀ i, M.mem i n.val → ∀ v r, ent i v V → ent i r g → Reading_d pairs w T U v r)
    (truth : TruthDigits_d M w D R b t A B T)
    (nt : NamedCharge_d M w D R b A E o t)
local_alias "atD" => extension_l M zf D R D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D R D
local_alias "ezD" => preserves_zfc_l ord Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D R D Ω s (e x)
variable (cuts : DigitCuts_d pairs w A E o X x n.val V)
    (pan : Panel_d pairs B S z J F)
    (paid : Profile_d pairs w n.val h)
    (co : ∀ i r, ent i r h ↔ ∃ v, ent i v V ∧ ent v r σ)
    (mix : ∀ v r, ent v r σ → ∃ q s, Column_d pairs w J F T₀ v q ∧
      Mean_d pairs w H q s ∧ ValueEq_d M r s)
variable (integral : ConditionalValue Z ord b t w A E o X x Q y)
    (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)

variable (resultTab : Pricing.Table_d M w A₀ B Q) (hy : M.mem y A₀)
    (si : SwitchedTable_d pairs w A B S z W T T₀)
    (so : SwitchedTable_d pairs w A₀ B S z W Q T₁)
variable (outer : Expected_d pairs w B S z μ T₁ y r)

/-- The thresholds of X at x, priced by the masked inner state, approximate r.
The inner state can have total mass zero. -/
def ThresholdMeans (B S z μ T₀ A E o X x r : M.Domain) : Prop :=
  ∃ hr : UnitReal_d pairs w r, ∀ n : Mesh Z hw, ∀ V, DigitCuts_d pairs w A E o X x n.val V →
    ∃ h, ∃ pr : Profile_d pairs w n.val h,
      Near (digit hr n * n) (total Z pr n (fun _ h => h) n.small)
        ((1+((1+(1+(1+(1+1)))+(1+1))))*n) ∧
      ∀ i d a, ent i d V → ent i a h → Expected_d pairs w B S z μ T₀ d a

include hw alg ord reg onto hb top nt truth pan tr si in
theoremₛ masked_prices :
    ∃ P f, fn f A P ∧ ∀ x r, ent x r f → AtPrice_d pairs r x T₀ H F J w := by
  obtainₛ P,space := ⟪w ⟶ w⟫ using pairs
  let ρ := (((((Definable.nilEnv w).push w).push J).push F).push H).push T₀
  let φ : BinarySchema 5 := {code := closedₛ[atPrice_m_freeClosed] atPrice_m}
  have read x r : φ.denote ρ x r ↔ AtPrice_d pairs r x T₀ H F J w :=
    readₛ atPrice_sat_l pairs Z.1 ((ρ.push x).push r)
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := P) (by
    intro x hx
    have avail := column_exists Z enum onto ord hw reg alg truth.1 hx (truth_realizations Z ord reg hb top truth nt) pan
    obtain_dep ⟨g,col⟩ := restrict_panel_column Z hw hx pan si truth.1 avail
    obtain_dep ⟨r,mr⟩ := mean_exists Z hw tr col.1
    exact ⟨r,(space _).mpr mr.1,(read x r).mpr ⟨g,col,mr⟩⟩)
  exact ⟨P,f,fn,fun x r xr => (read _ _).mp (law _ _ xr)⟩

include hw alg reg onto hb top nt truth integral resultTab hy si so outer in
theoremₛ threshold_means : ThresholdMeans Z hw B S z μ T₀ A E o X x r := by
  obtain_dep ⟨hr,J,I,H,F,f,s,pan,tr,ultra,lim,col,ms,eq⟩ := outer
  obtain_dep ⟨P,σ,ff,paid⟩ := masked_prices Z hw alg ord reg enum onto hb top truth nt pan tr si
  have valid v a (va : ent v a σ) : UnitReal_d pairs w a := by
    obtain_dep ⟨g,c,m⟩ := paid _ _ va
    exact mean_real Z hw tr c.1 m
  have mix : ∀ v r, ent v r σ → ∃ q s, Column_d pairs w J F T₀ v q ∧
      Mean_d pairs w H q s ∧ ValueEq_d M r s := by
    intro v r vr
    obtain_dep ⟨q,cv,m⟩ := paid _ _ vr
    exact ⟨q,r,cv,m,same_digit_value Z (valid _ _ vr)⟩
  refine ⟨hr,?_⟩
  intro n V cuts
  obtainₛ h,fh,rule := ⟪σ ∘ V⟫ via cuts.1, ff
  have co i a : ent i a h ↔ ∃ v, ent i v V ∧ ent v a σ :=
    (rule _ _).trans ⟨And.right,fun ⟨v,iv,va⟩ => ⟨cuts.1.input_mem_of_pairMember iv,v,iv,va⟩⟩
  have pr : Profile_d pairs w n.val h := by
    intro i hi
    obtain_dep ⟨a,_,ia⟩ := fh.2.2 _ hi
    obtain_dep ⟨v,_,va⟩ := (co _ _).mp ia
    exact ⟨a,ia,valid _ _ va,fun _ ib => fh.1.2 _ _ _ ib ia⟩
  refine ⟨h,pr,?_,?_⟩
  · have near := masked_conditional_estimate Z hw n ord reg enum onto hb top truth nt cuts pan pr co mix
      integral tr ultra resultTab hy si so col ms
    have drift := (close_digit hr (mean_real Z hw tr col.1 ms) eq n).scale n
    rw [add_mul (1 : Mesh Z hw)]
    exact drift.trans near
  intro i d a id ia
  obtain_dep ⟨v,iv,va⟩ := (co _ _).mp ia
  obtain rfl := cuts.1.1.2 _ _ _ iv id
  obtain_dep ⟨g,c,m⟩ := paid _ _ va
  exact ⟨valid _ _ va,J,I,H,F,g,a,pan,tr,ultra,lim,c,m,same_digit_value Z (valid _ _ va)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
