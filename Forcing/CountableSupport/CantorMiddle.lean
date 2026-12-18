import CantorIncidence

/-! Existence of both incidence cardinals from a cofinal family. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

open InternalRelation

section
variable (J : kpair_convention_l.Interpretation M)

private set_predicate CovSize_d / covSize_m (w P c) in M using J :=
  ⟪∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,c) ∧ cover_sat_l(w,P,A)⟫

private set_predicate NonSize_d / nonSize_m (w P c) in M using J :=
  ⟪∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,c) ∧ positive_sat_l(w,P,A)⟫
end

/-- Both incidence minima exist below the cofinality of the
inclusion order. Nothing about the value of the continuum is used. -/
theoremₛ middle (hw : M.IsOmega w) (power : pow P w) (cof : Cof_d pairs w P l) :
    ∃ v n, Cov_d pairs w P v ∧ Non_d pairs w P n := by
  have base := ((cof_iff pairs).mp cof).2.1
  let ρ := ((Definable.nilEnv w).push w).push P
  let φ : UnarySchema 2 := { code := closedₛ covSize_m (.bound 2) (.bound 1) .newest }
  have read c : φ.denote ρ c ↔ CovSize_d pairs w P c :=
    readₛ covSize_sat_l pairs Z.1 (ρ.push c) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨v,hv⟩ := exists_minimum Z (S := membership pairs w P) φ ρ read cof.1.1
    ((incidence Z hw power).upper Z cof.1.1 base)
  let φ : UnarySchema 2 := { code := closedₛ nonSize_m (.bound 2) (.bound 1) .newest }
  have read c : φ.denote ρ c ↔ NonSize_d pairs w P c :=
    readₛ nonSize_sat_l pairs Z.1 (ρ.push c) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨n,hn⟩ := exists_minimum Z (S := (membership pairs w P).dual) φ ρ read cof.1.1
    ((avoidance Z hw power).upper Z cof.1.1 base)
  exact ⟨v,n,(cov_iff pairs).mpr hv,(non_iff pairs).mpr hn⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
