import ConeSequence

/-! Object ZFC theorems for the two kinds of witnesses and their transport. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Cones
open YesMetaZFC.SetTheory.Internal InternalRelation
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ξ₀ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Laws_d / laws_m () in M using I :=
  ⟪∀ X Y R,
    (∀ D E, COB_d(X,Y,R,D,E) ↔ Tukey_d(X,Y,R,D,D,E)) ∧
    (∀ D E A, preord_sat_l(D,E) → Cofinal_d(D,E,A) →
      (COB_d(X,Y,R,D,E) ↔ COB_d(X,Y,R,A,E)) ∧
      ((∃ f, Escape_d(X,Y,R,D,E,f)) ↔ ∃ g, Escape_d(X,Y,R,A,E,g))) ∧
    (∀ D E b d, Formula.satisfies_isOrdinal_iff(b) → Formula.satisfies_isOrdinal_iff(d) →
      Index_d(D,E,b,d) → COB_d(X,Y,R,D,E) →
      (∀ μ ∈ b, ¬ Unbounded_d(X,Y,R,μ)) ∧ Dominates_d(X,Y,R,d)) ∧
    (∀ α b, Formula.satisfies_isCofinality_iff(b,α) →
      (LCU_d(X,Y,R,α) ↔ LCU_d(X,Y,R,b)) ∧
      (LCU_d(X,Y,R,α) → Unbounded_d(X,Y,R,b) ∧ ∀ μ ∈ b, ¬ Dominates_d(X,Y,R,μ))) ∧
    (∀ D E α β b d, Index_d(D,E,b,d) → COB_d(X,Y,R,D,E) →
      Formula.satisfies_isCofinality_iff(b,α) → LCU_d(X,Y,R,α) →
      Formula.satisfies_isCofinality_iff(d,β) → LCU_d(X,Y,R,β) → Numbers_d(X,Y,R,b,d))⟫

set_predicate Transport_d / transport_m () in M using I :=
  ⟪∀ X Y R P Q T, Tukey_d(X,Y,R,P,Q,T) →
    (∀ B C U, Tukey_d(P,Q,T,B,C,U) → Tukey_d(X,Y,R,B,C,U)) ∧
    (∀ U V, Opposite_d(X,Y,R,U) → Opposite_d(P,Q,T,V) → Tukey_d(Q,P,V,Y,X,U)) ∧
    (∀ D E, COB_d(P,Q,T,D,E) → COB_d(X,Y,R,D,E)) ∧
    (∀ γ, LCU_d(X,Y,R,γ) → Formula.satisfies_isLimitOrdinal_iff(γ) → LCU_d(P,Q,T,γ))⟫
end

theoremₛ transport (m : Tukey_d pairs X Y R P Q T) (l : LCU_d pairs X Y R γ)
    (lim : M.IsLimitOrdinal γ) : LCU_d pairs P Q T γ := by
  obtain_dep ⟨E,e⟩ := line Z γ
  rw [line_iff Z lim e,escape_reduces Z] at l ⊢
  exact ((tukey_iff Z).mp m).dual.trans Z l

noncomputable def laws : Sentence := ⟨laws_m,laws_m_freeClosed⟩
noncomputable def transfers : Sentence := ⟨transport_m,transport_m_freeClosed⟩

theoremₛ derives_laws : Derives ZFC laws := by
  apply Values.derive_on_countable_grounds
  intro N C _ _ η
  let I := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  exact (laws_sat_l I C.1 η).mpr fun _ _ _ =>
    ⟨fun _ _ => cob_iff C,fun _ _ _ pre cof =>
        ⟨cofinal_cones C pre cof,cofinal_escape C pre cof⟩,
      fun _ _ _ _ => cob_bounds C,fun _ _ cf => ⟨lcu_cf C cf,lcu_bounds C cf⟩,
      fun _ _ _ _ _ _ => exact_of_lcu_cob C⟩

theoremₛ derives_transport : Derives ZFC transfers := by
  apply Values.derive_on_countable_grounds
  intro N C _ _ η
  let I := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  exact (transport_sat_l I C.1 η).mpr fun _ _ _ _ _ _ m =>
    ⟨fun _ _ _ => compose C m,fun _ _ o p => tukey_dual C o p m,
      fun _ _ h => (cob_iff C).mpr (compose C m ((cob_iff C).mp h)),fun _ => transport C m⟩

end Cones
end InfinitaryCombinatorics.CountableSupport
