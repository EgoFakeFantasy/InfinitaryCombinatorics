import Formalizations.UniversalNull.ChangedMasks

/-! One conditional state for all old events and all masks. For the old event x, the masked integral is computed by the section table at the meet of its substituted value and the original mask. -/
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
open Samples.Disintegration Samples.Average Birth Samples.Mesh RandomInput
variable (reg : Forest.Regular_d M D V B S z) (alg : BooleanZF.Cba_d pairs B S z)
    (src : BooleanZF.Boolean_d pairs A R z) (masks : BooleanZF.Boolean_d pairs I J z)
    (qi : Inclusion_d pairs I J z A R z q) (ri : Inclusion_d pairs I J z B S z ρ)
    (input : ReopenedInput_d pairs w X Y z σ T D V b B S A R F q ρ g f u)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {W' W'' : M.Domain}
variable {χ : M.Domain} (hom : BooleanZF.Bh_d pairs A R z A R z χ)
    (old : Charge_d pairs w X Y z σ) (fixed : ∀ x y, ent x y F → ent y y χ)
    (nt : NamedCharge_d M w D V b A R z t)
    (view : NamedCompositeView Z (D := D) (V := V) b u χ t)

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate ChangedInput_d / changedInput_m (w X Y z σ T D V b B S A R F q ρ g f u χ t)
    in M using Λ :=
  ⟪reopenedInput_sat_l(w,X,Y,z,σ,T,D,V,b,B,S,A,R,F,q,ρ,g,f,u) ∧
    namedCharge_sat_l(w,D,V,b,A,R,z,t) ∧
    (∃ k, check_sat_l(b,σ,k) ∧ namedAgreement_sat_l(D,V,b,k,F,t)) ∧
    (∃ v, charge_sat_l(w,A,R,z,v) ∧ composite_sat_l(χ,f,v) ∧
      integratesTo_sat_l(w,D,V,b,B,S,z,A,R,z,g,t,v)) ∧
    changedMasks_sat_l(D,V,b,A,R,q,ρ,χ,u,t) ∧
    ∀ x x' a y d W, entry_sat_l(x,x',χ) → entry_sat_l(a,y,q) → entry_sat_l(a,W,ρ) →
      BooleanZF.meet_sat_d(A,R,x',y,d) →
      ((∃ r, entry_sat_l(d,r,f) ∧ nonzeroValue_sat_l(r)) ↔ ∃ p ∈ W, chargeAt_sat_l(D,V,b,t,x,p))⟫

include Z in
theoremₛ same_digit_value (hr : UnitReal_d pairs w r) : ValueEq_d M r r := by
  have a : ValueLE_d M r r := fun _ _ _ nk nl _ h => .inl (hr.1.1.2 _ _ _ nk nl ▸ h)
  exact ⟨a,a⟩

include hw od hb top reg alg src masks qi ri input onto hom old fixed in
theoremₛ changed_input :
    ∃ t, ChangedInput_d pairs w X Y z σ T D V b B S A R F q ρ g f u χ t := by
  obtain_dep ⟨t,nt,view,support⟩ := named_restriction Z od hb top src src hom input.2.2.1 enum onto
  have masked := changed_masks Z hw od hb top reg alg src masks qi ri input enum onto hom nt view
  have square : ∀ x y r, ent x y F → ent x r σ → ∃ a s,
      ent y a χ ∧ ent x a F ∧ ent x s σ ∧ ValueEq_d M r s :=
    fun _ y r xy xr => ⟨y,r,fixed _ _ xy,xy,xr,same_digit_value Z (old.2.1 _ _ xr).1⟩
  have ext := pulled_agreement Z hw od hb top input.2.2.1 nt enum onto view old old square input.2.2.2.2.1
  obtain_dep ⟨v,pv,co⟩ := restrict_charge Z src src hom input.1
  have margin : Marginal_d M χ v f := by
    intro x y r s xy xr ys
    obtain rfl := pv.1.choose_spec.2.1.2 _ _ _ xr ((co _ _).mpr ⟨y,xy,ys⟩)
    exact same_digit_value Z (pv.2.1 _ _ xr).1
  have joint := pulled_integral Z hw od hb top reg alg hom input.2.2.1 nt enum onto view
    pv input.1 margin input.2.2.2.1
  refine ⟨t,input,nt,ext,⟨v,pv,co,joint⟩,masked,?_⟩
  intro x x' a y d W xx' ay aw m
  have wb := ri.1.1.output_mem_of_pairMember aw
  apply (input.2.2.2.2.2 x' (hom.function.output_mem_of_pairMember xx') a y d W ay aw m).trans
  exact exists_congr (fun p => and_congr_right (fun hp =>
    (support _ _ xx' p ((((reg.1 _).mp wb).1 p hp).1)).symm))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
