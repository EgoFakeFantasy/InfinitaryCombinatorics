import CheckedInduction
import YesMetaZFC.Model.Forcing.Boolean.Trivial
import YesMetaZFC.Model.SetTheory.ProjectBounded

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Miller

variable (P : ∀ N : Structure.{u}, N.Models ZFC → N.Domain → N.Domain → Prop)
    (φ : Formula 1 2)
    (read : ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2),
      Formula.satisfies η φ ↔ P N C (η.bound 1) (η.bound 0))

include read in
theorem checked_zero {ω X b i B R : M.Domain} {G : M.Domain → Prop}
    (zero : ∀ x, ¬ M.mem x i) (row : Row_stage_d M i B R b) (gen : Generic_d M B R B G)
    (initial : P M Z ω X) : CheckedAt Z P ω X b B R G := by
  have empty p (hp : M.mem p B) a (ha : M.mem a p) : False := by
    obtain_dep ⟨j, s, pair⟩ := (row.rows p hp).graph a ha
    exact zero j ((row.rows p hp).domain j s ⟨a, pair, ha⟩)
  have eq : G = (· = b) := by
    obtain_dep ⟨p, gp⟩ := gen.inhabited
    have gb := gen.upward p b gp row.base (row.top p (gen.proper p gp).1)
    funext q
    exact propext ⟨fun h => Z.1.eq_of_same_members q b fun a =>
      iff_of_false (empty q (gen.proper q h).1 a) (empty b row.base a), fun h => h.symm ▸ gb⟩
  subst G
  have ez := preserves_zfc_l row.order Z gen
  obtain_dep ⟨e, chk, full, inj⟩ := check_map_l row.order zf gen rfl
  have onto := trivial_check_onto_l row.order zf gen e chk full
  have mem x y := (image_member_l e inj full (a := x) (b := y)).symm
  have old := (read M Z (checkEnv ω X)).mpr initial
  exact ⟨ez, e, chk, (read _ ez (image_env_l e (checkEnv ω X))).mp
    ((formula_image_l e onto mem φ (checkEnv ω X)).mp old)⟩

end Miller

end InfinitaryCombinatorics.CountableSupport
