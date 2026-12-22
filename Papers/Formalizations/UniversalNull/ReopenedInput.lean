import Formalizations.UniversalNull.PullAgreement
import Formalizations.UniversalNull.RandomConditioning

/-! One name on the old algebra, with agreement on the base, integral recovery and the exact masked support test. -/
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
    (src : BooleanZF.Boolean_d pairs A R z) (dst : BooleanZF.Boolean_d pairs K L z)
    (hom : BooleanZF.Bh_d pairs A R z K L z h)
    (nt : NamedCharge_d M w D V b K L z t) (nu : NamedCharge_d M w D V b A R z u)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (view : NamedCompositeView Z (D := D) (V := V) b t h u)
variable {F' H' Z₀ J' Q' Y' W' X' : M.Domain}

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate ReopenedInput_d / reopenedInput_m (w X Y z σ T D V b B S A R F q ρ g f u) in M using I₀ :=
  ⟪charge_sat_l(w,A,R,z,f) ∧ sectionIntegral_sat_l(w,X,Y,z,σ,T,f) ∧
    namedCharge_sat_l(w,D,V,b,A,R,z,u) ∧ integratesTo_sat_l(w,D,V,b,B,S,z,A,R,z,g,u,f) ∧
    (∃ k, check_sat_l(b,σ,k) ∧ namedAgreement_sat_l(D,V,b,k,F,u)) ∧
    ∀ x ∈ A, ∀ a y d J, entry_sat_l(a,y,q) → entry_sat_l(a,J,ρ) →
      BooleanZF.meet_sat_d(A,R,x,y,d) →
       ((∃ r, entry_sat_l(d,r,f) ∧ nonzeroValue_sat_l(r)) ↔ ∃ p ∈ J, chargeAt_sat_l(D,V,b,u,x,p))⟫

include Z hw hom in
theoremₛ marginal_hit (pf : Charge_d pairs w A R z f) (pg : Charge_d pairs w K L z Q)
    (margin : Marginal_d M h f Q) (xy : ent x y h) : ChargeHit_d M f x ↔ ChargeHit_d M Q y := by
  constructor
  · rintro ⟨r,xr,pos⟩
    obtain_dep ⟨s,_,ys⟩ := pg.1.choose_spec.2.2.2 _ (hom.function.output_mem_of_pairMember xy)
    exact ⟨s,ys,le_positive Z hw (pf.2.1 _ _ xr).1 (pg.2.1 _ _ ys).1 (margin _ _ _ _ xy xr ys).1 pos⟩
  rintro ⟨s,ys,pos⟩
  obtain_dep ⟨r,_,xr⟩ := pf.1.choose_spec.2.2.2 _ (hom.function.input_mem_of_pairMember xy)
  exact ⟨r,xr,le_positive Z hw (pg.2.1 _ _ ys).1 (pf.2.1 _ _ xr).1 (margin _ _ _ _ xy xr ys).2 pos⟩

include Z hw od hb top reg alg src dst hom onto in
theoremₛ reopen_input
    (price : Charge_d pairs w X Y z σ) (ext : Charge_d pairs w X' Y' z τ)
    (square : ∀ x y r, ent x y F → ent x r σ → ∃ a s,
      ent y a h ∧ ent x a F' ∧ ent x s τ ∧ ValueEq_d M r s)
    (masks : ∀ a y J, ent a y q → ent a J ρ → M.mem J B ∧ ∃ y', ent y y' h ∧ ent J y' H')
    (pf : Charge_d pairs w A R z f) (sect : SectionIntegral_d pairs w X Y z σ T f)
    (margin : Marginal_d M h f Q)
    (cond : ConditionedInput_d pairs w X' Y' z τ T₁ D V b B S K L F' H' g Q t) :
    ∃ u, ReopenedInput_d pairs w X Y z σ T D V b B S A R F q ρ g f u := by
  obtain_dep ⟨pq,_,_,_,_,n,mean,support,ag⟩ := cond
  obtain_dep ⟨u,nu,cmp,at'⟩ := named_restriction Z od hb top src dst hom n enum onto
  have joint := pulled_integral Z hw od hb top reg alg hom n nu enum onto cmp pf pq margin mean
  have first := pulled_agreement Z hw od hb top n nu enum onto cmp price ext square ag
  refine ⟨u,pf,sect,nu,joint,first,?_⟩
  intro x hx a y d J ay aj m
  obtain_dep ⟨jb,y',yy,aj'⟩ := masks _ _ _ ay aj
  obtain_dep ⟨x',hx',xx⟩ := hom.function.2.2 _ hx
  obtain_dep ⟨d',_,dd⟩ := hom.function.2.2 _ m.1
  have mem : M.MemberSubset J D := fun p hp => (((reg.1 _).mp jb).1 p hp).1
  apply (marginal_hit Z hw hom pf pq margin dd).trans
  apply (support x' hx' J y' d' aj' (hom.meet _ _ _ _ _ _ xx yy dd m)).trans
  exact exists_congr (fun p => and_congr_right (fun hp => (at' _ _ xx _ (mem _ hp)).symm))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
