import CantorNumbers
import CategoryMembership

/-! Incidence, its dual, and the four basic inequalities for the null ideal. -/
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

open InternalRelation WidthCoding

variable (M : Structure.{u}) in
private set_predicate Point_d / point_m (x X) in M :=
  ⟪∀ y, y ∈ X ↔ Formula.satisfies_extensionalEq_iff_eq(y,x)⟫

variable (M : Structure.{u}) in
private set_predicate Outside_d / outside_m (X x) in M :=
  ⟪x ∉ X⟫

theoremₛ incidence (hw : M.IsOmega w) (power : pow P w) :
    (membership pairs w P).Reduces (inclusion pairs w P) pairs := by
  obtain_dep ⟨I,mem⟩ := ideal Z w P
  obtain_dep ⟨b,fb,same⟩ := BaireCategory.identity_map Z mem
  let ρ := Definable.nilEnv P
  let φ : BinarySchema 0 := { code := closedₛ point_m (.bound 1) .newest }
  have rel x X : φ.denote ρ x X ↔ Point_d M x X :=
    readₛ point_sat_l M Z.1 ((ρ.push x).push X) (.bound 1) .newest
  obtain_dep ⟨a,fa,one⟩ := select_map Z φ ρ (P := fun x => M.mem x P)
    (X := P) (fun _ => Iff.rfl) mem rel (by
      intro x hx
      obtain_dep ⟨X,u⟩ := KP.exists_singleton kp x
      exact ⟨X,singleton Z hw power hx (fun y => (u y).mp),u⟩)
  refine ⟨a,b,fa,fb,?_⟩
  intro x X Y V _ _ xx yv le
  have eq := same Y V yv
  subst V
  exact le x ((one x X xx x).mpr rfl)

theoremₛ avoidance (hw : M.IsOmega w) (power : pow P w) :
    (membership pairs w P).dual.Reduces (inclusion pairs w P) pairs := by
  obtain_dep ⟨I,mem⟩ := ideal Z w P
  obtain_dep ⟨a,fa,same⟩ := BaireCategory.identity_map Z mem
  let ρ := Definable.nilEnv P
  let φ : BinarySchema 0 := { code := closedₛ outside_m (.bound 1) .newest }
  have rel X x : φ.denote ρ X x ↔ Outside_d M X x :=
    readₛ outside_sat_l M ((ρ.push X).push x) (.bound 1) .newest
  obtain_dep ⟨b,fb,out⟩ := select_map Z φ ρ mem (Q := fun x => M.mem x P)
    (Y := P) (fun _ => Iff.rfl) rel (by
      intro X hx
      apply Classical.byContradiction
      intro none
      exact proper Z hw power (null_sub Z hx
        (fun x xp => Classical.byContradiction fun h => none ⟨x,xp,h⟩)))
  refine ⟨a,b,fa,fb,?_⟩
  intro X V Y x _ _ xv yx le
  have eq := same X V xv
  subst V
  exact fun h => out Y x yx (le x h)

theoremₛ add_le_cov (hw : M.IsOmega w) (power : pow P w)
    (add : Add_d pairs w P a) (cov : Cov_d pairs w P v) : a = v ∨ M.mem a v := by
  obtain_dep ⟨A,size,sub,hit⟩ := cov.2.1
  refine ((add_iff pairs).mp add).le Z cov.1.1 ⟨A,size,sub,?_⟩
  intro X small
  apply Classical.byContradiction
  intro none
  apply proper Z hw power
  apply null_sub Z small
  intro x hx
  obtain_dep ⟨Y,hy,xy⟩ := hit x hx
  exact Classical.byContradiction fun h => none ⟨Y,hy,fun le => h (le x xy)⟩

theoremₛ inequalities (hw : M.IsOmega w) (power : pow P w)
    (spec : Spectrum_d pairs w P a v n l) :
    (a = v ∨ M.mem a v) ∧ (a = n ∨ M.mem a n) ∧
    (v = l ∨ M.mem v l) ∧ (n = l ∨ M.mem n l) := by
  obtain ⟨add,cov,non,cof⟩ := spec
  have inc' := incidence Z hw power
  have a' := (add_iff pairs).mp add
  have n' := (non_iff pairs).mp non
  have l' := (cof_iff pairs).mp cof
  exact ⟨add_le_cov Z hw power add cov,inc'.dual.le Z a' n',
    inc'.le Z ((cov_iff pairs).mp cov) l',(avoidance Z hw power).le Z n' l'⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
