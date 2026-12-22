import Formalizations.UniversalNull.Reintegrate

/-! Conditioning a finite charge over a complete subalgebra with strictly positive exhaustive marginal. A single integral against the prescribed marginal recovers all event values, including meets with arbitrary elements of the base. -/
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
set_predicate IntegratesTo_d / integratesTo_m (w D V b B S z A R o g t f) in M using I₀ :=
  ⟪∃ T J I H G h u, truthDigits_sat_l(w,D,V,b,t,A,B,T) ∧
    Samples.represents_sat_l(w,B,S,z,g,J,I,H,G,h) ∧ charge_sat_l(w,A,R,o,u) ∧
    (∀ x r, entry_sat_l(x,r,u) → ∃ q, Pricing.column_sat_l(w,J,G,T,x,q) ∧
      Average.mean_sat_l(w,H,q,r)) ∧
    ∀ x r s, entry_sat_l(x,r,f) → entry_sat_l(x,s,u) → valueEq_sat_l(r,s)⟫

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate JointDisintegration_d / jointDisintegration_m () bound in M using I₀ :=
  ⟪∀ w D V b B S z A R o L g f, Formula.satisfies_isOmega_iff(w) →
    cond_order_sat_l(D,V,D) → b ∈ D → (∀ p ∈ D, entry_sat_l(p,b,V)) →
    Forest.regular_sat_l(D,V,B,S,z) → BooleanZF.cba_sat_l(B,S,z) →
    BooleanZF.cba_sat_l(A,R,o) → BooleanZF.cbh_sat_l(B,S,z,A,R,o,L) →
    (∀ Y W y, entry_sat_l(Y,y,L) → entry_sat_l(W,y,L) → Formula.satisfies_extensionalEq_iff_eq(Y,W)) →
    probability_sat_l(w,B,S,z,g) → exhaustive_sat_l(w,B,S,z,g) → charge_sat_l(w,A,R,o,f) →
    (∀ Y y r s, entry_sat_l(Y,y,L) → entry_sat_l(Y,r,g) → entry_sat_l(y,s,f) → valueEq_sat_l(r,s)) →
    ∃ t, namedCharge_sat_l(w,D,V,b,A,R,o,t) ∧
      integratesTo_sat_l(w,D,V,b,B,S,z,A,R,o,g,t,f) ∧
      (∀ x ∈ A, ∀ Y y a, entry_sat_l(Y,y,L) → BooleanZF.meet_sat_d(A,R,x,y,a) →
        ((∃ r, entry_sat_l(a,r,f) ∧ nonzeroValue_sat_l(r)) ↔ ∃ p ∈ Y, chargeAt_sat_l(D,V,b,t,x,p))) ∧
      ∀ C c k, check_sat_l(b,C,c) →
        (∀ i x r, entry_sat_l(i,x,k) → entry_sat_l(i,r,C) →
          x ∈ A ∧ factor_sat_l(w,B,z,L,A,R,f,x,r)) → namedAgreement_sat_l(D,V,b,c,k,t)⟫

theoremₛ joint_disintegration (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    JointDisintegration_d pairs := by
  intro w D V b B S z A R o L g f hw od hb top reg alg big emb mono pg exh ch margin
  obtain_dep ⟨J,I,H,F,pan,tr,uf,ex,live,source,factors,good,agree⟩ :=
    full_marginal_trials Z hw big emb pg exh ch margin
  obtain_dep ⟨t,nt,view⟩ :=
    choose_conditional Z hw od hb top reg alg big emb mono pan tr uf live enum onto
  obtain_dep ⟨T,tab,digits⟩ := state_digits Z od hb top reg nt
  obtain_dep ⟨G,panel,lift⟩ := project_panel Z alg emb pan
  obtain_dep ⟨h,rep⟩ := project_representation Z hw alg emb pg ch margin tr uf panel lift agree
  obtain_dep ⟨u,cu,cols,eq⟩ := integrated_conditionals Z hw od hb top reg alg big emb mono ch pan tr
    uf ex enum onto tab digits panel lift nt view agree
  have truth := force_digits Z od hb top enum onto tab digits nt
  refine ⟨t,nt,⟨T,J,I,H,G,h,u,truth,rep,cu,cols,eq⟩,?_,?_⟩
  · intro x hx Y y a yy m
    exact conditional_support Z hw od hb top reg alg big emb mono ch pan tr uf ex source
      enum onto good nt view hx yy m
  intro C c k hc spec
  exact factor_agreement Z hw od hb top reg alg big emb mono tr enum onto factors nt view hc spec

def jointDisintegration : Sentence := ⟨jointDisintegration_m,jointDisintegration_m_freeClosed⟩

theoremₛ derives_jointDisintegration : Derives ZFC jointDisintegration := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (jointDisintegration_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (joint_disintegration z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
