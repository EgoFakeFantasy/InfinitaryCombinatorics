import Formalizations.UniversalNull.MeanPositive
import Formalizations.UniversalNull.MeanSum

/-! A normalized positive averaging operation, including strict
positivity at a uniform lower bound on a frequent event. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
namespace Average
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Integration_d / integration_m () bound in M using K₀ :=
  ⟪∀ w J I H, Formula.satisfies_isOmega_iff(w) → trials_sat_l(w,J,I,H) →
    FilterZF.maximal_sat_d(I,H) →
    (∀ f, profile_sat_l(w,J,f) → ∃ r, mean_sat_l(w,H,f,r)) ∧
    (∀ f r, profile_sat_l(w,J,f) → mean_sat_l(w,H,f,r) →
      unitReal_sat_l(w,r) ∧
      (∀ s, unitReal_sat_l(w,s) → (∀ j ∈ J, entry_sat_l(j,s,f)) → valueEq_sat_l(r,s)) ∧
      ∀ k ∈ w, ∀ n ∈ w, ∀ F x, frequent_sat_l(H,F,k,x) →
        (∀ j ∈ J, vote_sat_l(F,x,j) → ∀ a i, entry_sat_l(j,a,f) →
          entry_sat_l(n,i,a) → ∃ q, q ∈ i) → nonzeroValue_sat_l(r)) ∧
    ∀ f g r s, profile_sat_l(w,J,f) → profile_sat_l(w,J,g) →
      mean_sat_l(w,H,f,r) → mean_sat_l(w,H,g,s) →
      ((∀ j ∈ J, ∀ a b, entry_sat_l(j,a,f) → entry_sat_l(j,b,g) → valueLE_sat_l(a,b)) →
        valueLE_sat_l(r,s)) ∧
      ∀ h t, profile_sat_l(w,J,h) → mean_sat_l(w,H,h,t) →
        (∀ j ∈ J, ∀ a b c, entry_sat_l(j,a,f) → entry_sat_l(j,b,g) → entry_sat_l(j,c,h) →
          realSum_sat_l(w,a,b,c)) → realSum_sat_l(w,r,s,t)⟫

theoremₛ integration_in_model : Integration_d pairs := by
  intro w J I H hw tr ultra
  refine ⟨fun _ pf => mean_exists Z hw tr pf,?_,?_⟩
  · intro f r pf mr
    refine ⟨mean_real Z hw tr pf mr,fun _ hs => mean_constant Z hw tr ultra pf mr hs,?_⟩
    intro k hk n hn F x freq low
    let m : Mesh Z hw := ⟨n,hn⟩
    apply mean_positive Z hw tr pf mr m ⟨k,hk⟩ freq
    intro j hj v
    exact (pos_iff _).mpr (low j hj v _ _ (voter_entry Z pf hj) (digit_entry (voter_real Z pf hj) m))
  intro f g r s pf pg mr ms
  refine ⟨fun le => mean_le Z hw tr ultra pf pg mr ms
    (fun j hj => le j hj _ _ (voter_entry Z pf hj) (voter_entry Z pg hj)),?_⟩
  intro h t ph mt add
  exact mean_sum Z pf pg ph (fun j hj => add j hj _ _ _ (voter_entry Z pf hj)
    (voter_entry Z pg hj) (voter_entry Z ph hj)) hw tr ultra mr ms mt

def integration : Sentence := ⟨integration_m,integration_m_freeClosed⟩

theoremₛ derives_integration : Derives ZFC integration := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (integration_sat_l I₀ z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr
    (integration_in_model z)

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
