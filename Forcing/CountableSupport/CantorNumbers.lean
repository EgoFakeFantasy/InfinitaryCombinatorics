import CantorReduction
import RelationalMinima

/-! Additivity, covering, uniformity and cofinality of the internal null ideal. -/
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

section
variable (J : kpair_convention_l.Interpretation M)

set_predicate Unbounded_d / unbounded_m (w P A) in M using J :=
  ⟪(∀ X ∈ A, null_sat_l(w,P,X)) ∧ ∀ Y, null_sat_l(w,P,Y) → ∃ X ∈ A, ¬ (X ⊆ Y)⟫

set_predicate Add_d / add_m (w P c) in M using J :=
  ⟪Formula.satisfies_isCardinal_iff(c) ∧
    (∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,c) ∧ Unbounded_d(w,P,A)) ∧
    ∀ k ∈ c, ∀ A, Formula.satisfies_cardinalLessOrEqual_iff(A,k) → ¬ Unbounded_d(w,P,A)⟫

set_predicate Base_d / base_m (w P A) in M using J :=
  ⟪(∀ X ∈ A, null_sat_l(w,P,X)) ∧ ∀ Y, null_sat_l(w,P,Y) → ∃ X ∈ A, Y ⊆ X⟫

set_predicate Cof_d / cof_m (w P c) in M using J :=
  ⟪Formula.satisfies_isCardinal_iff(c) ∧
    (∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,c) ∧ Base_d(w,P,A)) ∧
    ∀ k ∈ c, ∀ A, Formula.satisfies_cardinalLessOrEqual_iff(A,k) → ¬ Base_d(w,P,A)⟫

set_predicate Cover_d / cover_m (w P A) in M using J :=
  ⟪(∀ X ∈ A, null_sat_l(w,P,X)) ∧ ∀ x ∈ P, ∃ X ∈ A, x ∈ X⟫

set_predicate Cov_d / cov_m (w P c) in M using J :=
  ⟪Formula.satisfies_isCardinal_iff(c) ∧
    (∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,c) ∧ Cover_d(w,P,A)) ∧
    ∀ k ∈ c, ∀ A, Formula.satisfies_cardinalLessOrEqual_iff(A,k) → ¬ Cover_d(w,P,A)⟫

set_predicate Positive_d / positive_m (w P A) in M using J :=
  ⟪(∀ x ∈ A, x ∈ P) ∧ ∀ Y, null_sat_l(w,P,Y) → ∃ x ∈ A, x ∉ Y⟫

set_predicate Non_d / non_m (w P c) in M using J :=
  ⟪Formula.satisfies_isCardinal_iff(c) ∧
    (∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,c) ∧ Positive_d(w,P,A)) ∧
    ∀ k ∈ c, ∀ A, Formula.satisfies_cardinalLessOrEqual_iff(A,k) → ¬ Positive_d(w,P,A)⟫

set_predicate Spectrum_d / spectrum_m (w P a v n l) in M using J :=
  ⟪Add_d(w,P,a) ∧ Cov_d(w,P,v) ∧ Non_d(w,P,n) ∧ Cof_d(w,P,l)⟫

theorem add_iff : Add_d J w P c ↔ (inclusion J w P).dual.Minimum J c :=
  (InternalRelation.minimum_iff (I := J) (a := c) (S := (inclusion J w P).dual)).symm

theorem cof_iff : Cof_d J w P c ↔ (inclusion J w P).Minimum J c :=
  (InternalRelation.minimum_iff (I := J) (a := c) (S := (inclusion J w P))).symm

theorem cov_iff : Cov_d J w P c ↔ (membership J w P).Minimum J c :=
  (InternalRelation.minimum_iff (I := J) (a := c) (S := (membership J w P))).symm

theorem non_iff : Non_d J w P c ↔ (membership J w P).dual.Minimum J c :=
  (InternalRelation.minimum_iff (I := J) (a := c) (S := (membership J w P).dual)).symm
end

theoremₛ union_iff (sub : ∀ X, M.mem X A → Null_d pairs w P X) (un : M.IsUnionOf U A) :
    Unbounded_d pairs w P A ↔ ¬ Null_d pairs w P U := by
  constructor
  · intro h small
    obtain_dep ⟨X,hx,bad⟩ := h.2 U small
    exact bad (fun x e => (un x).mpr ⟨X,hx,e⟩)
  intro no
  refine ⟨sub,fun Y hy => ?_⟩
  apply Classical.byContradiction
  intro none
  apply no
  apply null_sub Z hy
  intro x hx
  obtain_dep ⟨X,hX,e⟩ := (un x).mp hx
  exact Classical.byContradiction fun out => none ⟨X,hX,fun le => out (le x e)⟩

theoremₛ positive_iff : Positive_d pairs w P X ↔ M.MemberSubset X P ∧ ¬ Null_d pairs w P X := by
  constructor
  · rintro ⟨sub,h⟩
    refine ⟨sub,fun small => ?_⟩
    obtain_dep ⟨x,hx,out⟩ := h X small
    exact out hx
  rintro ⟨sub,no⟩
  exact ⟨sub,fun Y hy => Classical.byContradiction fun none =>
    no (null_sub Z hy (fun x hx => Classical.byContradiction fun out => none ⟨x,hx,out⟩))⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
