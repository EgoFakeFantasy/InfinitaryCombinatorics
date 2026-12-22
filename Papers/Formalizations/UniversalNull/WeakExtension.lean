import Formalizations.UniversalNull.WeakLimit
import Formalizations.UniversalNull.QuotientRatings

/-! Extend a finitely additive state and give value one to a compatible filter base. No strict positivity is assumed. -/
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
open Samples.Pricing Samples.Disintegration Birth Samples.Average Samples.Mesh
variable (alg : BooleanZF.Boolean_d pairs A R z) (big : BooleanZF.Boolean_d pairs B S o)
    (inc : Inclusion_d pairs A R z B S o h) (ch : Charge_d pairs w A R z f)
    (base : Base_d M B S o D)
    (compat : ∀ x y, ent x y h → ChargeHit_d M f x → ∀ d, M.mem d D →
      ∀ m, BooleanZF.Meet_d pairs B S y d m → m ≠ o)
    (pan : Panel_d pairs A R z J F)
    (good : ∀ j, M.mem j J → ∀ x, Vote_d M F x j → ChargeHit_d M f x)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Carried_d / carried_m (B S D g) in M using I₀ :=
  ⟪∀ d ∈ D, ∀ x a r, entry_sat_l(x,r,g) → BooleanZF.meet_sat_d(B,S,x,d,a) →
    entry_sat_l(a,r,g)⟫

include hw alg big inc ch base compat in
theoremₛ extend_charge_carried :
    ∃ g, Charge_d pairs w B S o g ∧ Agrees_d M f h g ∧ Carried_d pairs B S D g ∧
      ∀ d, M.mem d D → ∀ r, ent d r g → ∀ n k, ent n k r → k = n := by
  obtain_dep ⟨J,I,H,F,tr,pan,good,ultra,eq⟩ := votes_for_charge Z hw alg ch
  obtain_dep ⟨G,pg,keep,yes⟩ := panel_over Z hw alg big inc base compat pan good
  obtain_dep ⟨g,cg,lim,full⟩ := panel_charge Z hw big pg tr ultra
  obtain_dep ⟨_,_,ff⟩ := cg.1
  have carry : Carried_d pairs B S D g := by
    intro d hd x a r xr m
    obtain_dep ⟨s,_,as'⟩ := ff.2.2 _ m.1
    have same := same_limit Z hw tr ultra (lim _ _ xr) (lim _ _ as') (by
      intro j hj
      obtain_dep ⟨_,_,fg,states⟩ := pg
      obtain_dep ⟨V,jv,dv⟩ := yes d hd j hj
      have both := (states _ _ jv).2.2.1 x (ff.input_mem_of_pairMember xr) d (base.1 _ hd) a m
      constructor
      · rintro ⟨U,ju,xu⟩
        exact ⟨V,jv,both.mpr ⟨fg.1.2 _ _ _ ju jv ▸ xu,dv⟩⟩
      rintro ⟨U,ju,au⟩
      exact ⟨V,jv,(both.mp (fg.1.2 _ _ _ ju jv ▸ au)).1⟩)
    exact same.symm ▸ as'
  refine ⟨g,cg,?_,carry,fun _ hd _ dr => full _ _ dr (yes _ hd)⟩
  obtain_dep ⟨_,v,_,fn,orig⟩ := limits_exist Z hw ultra A F
  intro x y r xy xr
  obtain_dep ⟨s,_,ys⟩ := ff.2.2 _ (inc.1.1.output_mem_of_pairMember xy)
  obtain_dep ⟨u,_,xu⟩ := fn.2.2 _ (inc.1.1.input_mem_of_pairMember xy)
  have same := same_limit Z hw tr ultra (orig x u xu) (lim y s ys) (keep _ _ xy)
  exact ⟨s,ys,same ▸ eq x r u xr (orig _ _ xu)⟩

include hw alg big inc ch base compat in
theoremₛ extend_charge_over :
    ∃ g, Charge_d pairs w B S o g ∧ Agrees_d M f h g ∧
      ∀ d, M.mem d D → ∀ r, ent d r g → ∀ n k, ent n k r → k = n := by
  obtain_dep ⟨g,cg,agree,_,full⟩ := extend_charge_carried Z hw alg big inc ch base compat
  exact ⟨g,cg,agree,full⟩

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate WeakExtension_d / weakExtension_m () bound in M using I₀ :=
  ⟪∀ w A R z B S o h f D, Formula.satisfies_isOmega_iff(w) →
    finiteBoolean_sat_l(A,R,z) → finiteBoolean_sat_l(B,S,o) →
    inclusion_sat_l(A,R,z,B,S,o,h) → charge_sat_l(w,A,R,z,f) → Birth.base_sat_l(B,S,o,D) →
    (∀ x y, entry_sat_l(x,y,h) → (∃ r, entry_sat_l(x,r,f) ∧ nonzeroValue_sat_l(r)) →
      ∀ d ∈ D, ∀ m, BooleanZF.meet_sat_d(B,S,y,d,m) → ¬ Formula.satisfies_extensionalEq_iff_eq(m,o)) →
    ∃ g, charge_sat_l(w,B,S,o,g) ∧ agrees_sat_l(f,h,g) ∧
      ∀ d ∈ D, ∀ r, entry_sat_l(d,r,g) → ∀ n k, entry_sat_l(n,k,r) →
        Formula.satisfies_extensionalEq_iff_eq(k,n)⟫

def weakExtension : Sentence := ⟨weakExtension_m,weakExtension_m_freeClosed⟩

theoremₛ derives_weakExtension : Derives ZFC weakExtension := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  apply (weakExtension_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 η).mpr
  intro w A R a B S o h f D hw alg big inc ch base compat
  exact extend_charge_over z hw ((boolean_iff z).mp alg) ((boolean_iff z).mp big) inc ch base compat

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
