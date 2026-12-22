import Formalizations.UniversalNull.ChangedInput
import Formalizations.UniversalNull.Reopening
import Formalizations.UniversalNull.CheckCharge

/-! Keep the substitution on the old algebra when the forcing extension recomputes the full random input. Its finite Boolean operations suffice. -/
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
set_predicate ChangedReopening_d / changedReopening_m (w K H z D V F I J h g Λ₀ Δ X χ)
    bound in M using Λ :=
  ⟪(∃ P N O B S, RandomInput.full_sat_l(w,P,N,O) ∧ regular_sat_l(N,O,B,S,z) ∧ BooleanZF.cba_sat_l(B,S,z)) ∧
    ∀ P N O B S, RandomInput.full_sat_l(w,P,N,O) → regular_sat_l(N,O,B,S,z) → BooleanZF.cba_sat_l(B,S,z) →
    ∃ p ρ, cellPrice_sat_l(w,P,N,B,S,z,p) ∧ inclusion_sat_l(I,J,z,B,S,z,ρ) ∧
      interpretsMasks_sat_l(w,P,N,I,Λ₀,Δ,ρ) ∧ marginal_sat_l(ρ,g,p) ∧
      ∀ σ, charge_sat_l(w,K,H,z,σ) →
        ∃ f u t, changedInput_sat_l(w,K,H,z,σ,X,N,O,P,B,S,D,V,F,h,ρ,p,f,u,χ,t)⟫

include hw onto in
theoremₛ changed_reopening {Λ₀ Δ : M.Domain}
    (orig : Reopening_d pairs w K H z D V F I J h g Λ₀ Δ X)
    (alg : BooleanZF.Boolean_d pairs D V z) (mask : BooleanZF.Boolean_d pairs I J z)
    (qi : Inclusion_d pairs I J z D V z h)
    (hom : BooleanZF.Bh_d pairs D V z D V z χ) (keep : ∀ x y, ent x y F → ent y y χ) :
    ChangedReopening_d pairs w K H z D V F I J h g Λ₀ Δ X χ := by
  refine ⟨orig.1,?_⟩
  intro P N O B S rnd reg ba
  obtain_dep ⟨p,ρ,price,ri,rep,margin,all⟩ := orig.2 _ _ _ _ _ rnd reg ba
  refine ⟨p,ρ,price,ri,rep,margin,?_⟩
  intro σ old
  obtain_dep ⟨f,u,input⟩ := all _ old
  obtain_dep ⟨t,new⟩ := changed_input Z hw rnd.2.2.1 rnd.2.1.2.1 rnd.2.2.2.2 reg ba
    alg mask qi ri input enum onto hom old keep
  exact ⟨f,u,t,new⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
