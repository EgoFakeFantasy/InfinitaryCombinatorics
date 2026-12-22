import Formalizations.UniversalNull.ConditionalSupport

/-! A joint charge with a strictly positive exhaustive marginal has one conditional name. Every rectangle has positive mass exactly when its base admits a condition forcing the other side positive. Constant conditional values are preserved simultaneously. -/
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

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate WeakDisintegration_d / weakDisintegration_m () bound in M using I₀ :=
  ⟪∀ w D V b B S z A R o L g f, Formula.satisfies_isOmega_iff(w) →
    cond_order_sat_l(D,V,D) → b ∈ D → (∀ p ∈ D, entry_sat_l(p,b,V)) →
    Forest.regular_sat_l(D,V,B,S,z) → BooleanZF.cba_sat_l(B,S,z) →
    BooleanZF.cba_sat_l(A,R,o) → BooleanZF.cbh_sat_l(B,S,z,A,R,o,L) →
    (∀ Y W y, entry_sat_l(Y,y,L) → entry_sat_l(W,y,L) → Formula.satisfies_extensionalEq_iff_eq(Y,W)) →
    probability_sat_l(w,B,S,z,g) → exhaustive_sat_l(w,B,S,z,g) → charge_sat_l(w,A,R,o,f) →
    (∀ Y y r s, entry_sat_l(Y,y,L) → entry_sat_l(Y,r,g) → entry_sat_l(y,s,f) → valueEq_sat_l(r,s)) →
    ∃ t, namedCharge_sat_l(w,D,V,b,A,R,o,t) ∧
      (∀ x ∈ A, ∀ Y y a, entry_sat_l(Y,y,L) → BooleanZF.meet_sat_d(A,R,x,y,a) →
        ((∃ r, entry_sat_l(a,r,f) ∧ nonzeroValue_sat_l(r)) ↔ ∃ p ∈ Y, chargeAt_sat_l(D,V,b,t,x,p))) ∧
      ∀ C c k, check_sat_l(b,C,c) →
        (∀ i x r, entry_sat_l(i,x,k) → entry_sat_l(i,r,C) →
          x ∈ A ∧ factor_sat_l(w,B,z,L,A,R,f,x,r)) → namedAgreement_sat_l(D,V,b,c,k,t)⟫

theoremₛ weak_disintegration (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    WeakDisintegration_d pairs := by
  intro w D V b B S z A R o L g f hw od hb top reg alg big emb mono pg exh ch margin
  obtain_dep ⟨J,I,H,F,pan,tr,uf,ex,live,source,factors,good⟩ :=
    marginal_trials Z hw big emb pg exh ch margin
  obtain_dep ⟨t,nt,view⟩ :=
    choose_conditional Z hw od hb top reg alg big emb mono pan tr uf live enum onto
  refine ⟨t,nt,?_,?_⟩
  · intro x hx Y y a yy m
    exact conditional_support Z hw od hb top reg alg big emb mono ch pan tr uf ex source
      enum onto good nt view hx yy m
  intro C c k hc spec
  exact factor_agreement Z hw od hb top reg alg big emb mono tr enum onto factors nt view hc spec

def weakDisintegration : Sentence := ⟨weakDisintegration_m,weakDisintegration_m_freeClosed⟩

theoremₛ derives_weakDisintegration : Derives ZFC weakDisintegration := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (weakDisintegration_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (weak_disintegration z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
