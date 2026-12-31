import Formalizations.CHBracket.GradeLift
import Formalizations.CHBracket.MixedPalette
import Formalizations.CHBracket.QuotientSets

/-!
# The graded filtration in the original iteration extension

The transported relations are sets in the extension, including on
conditions whose earlier component is in the quotient generic.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

namespace Mixed
variable (A : Mixed M)
open Cuts YesMetaZFC.SetTheory.InnerModel

theorem filtration_iff {k B R L : M.Domain} : Laws_d (S := M) k B R L ↔
    Laws_d (S := A.N) (A.e k) (A.e B) (A.e R) (A.e L) := by
  let ρ : Env M 4 := ⟨![k,B,R,L],fun _ => k⟩
  exact (laws_sat_l A.P.z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
    ((delta0_image_l A.e A.map.inj A.map.full (laws_delta ..) ρ).trans
      (laws_sat_l A.map.zfc.1 _ _ _ _ _))

theorem cut_iff {k B R L i p a : M.Domain} : Restrict_d (S := M) k B R L i p a ↔
    Restrict_d (S := A.N) (A.e k) (A.e B) (A.e R) (A.e L) (A.e i) (A.e p) (A.e a) := by
  let ρ : Env M 7 := ⟨![k,B,R,L,i,p,a],fun _ => k⟩
  exact (restrict_sat_l A.P.z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).symm.trans
    ((delta0_image_l A.e A.map.inj A.map.full (restrict_delta ..) ρ).trans
      (restrict_sat_l A.map.zfc.1 _ _ _ _ _ _ _ _))

theorem meet_iff {B R p q a : M.Domain} : Meet_d (S := M) B R p q a ↔
    Meet_d (S := A.N) (A.e B) (A.e R) (A.e p) (A.e q) (A.e a) := by
  let ρ : Env M 5 := ⟨![B,R,p,q,a],fun _ => B⟩
  exact (meet_sat_l A.P.z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((delta0_image_l A.e A.map.inj A.map.full (meet_delta ..) ρ).trans
      (meet_sat_l A.map.zfc.1 _ _ _ _ _ _))

theorem combines_iff {k B R L : M.Domain} : Combines_d (S := M) k B R L ↔
    Combines_d (S := A.N) (A.e k) (A.e B) (A.e R) (A.e L) := by
  let ρ : Env M 4 := ⟨![k,B,R,L],fun _ => k⟩
  exact (combines_sat_l A.P.z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
    ((delta0_image_l A.e A.map.inj A.map.full (combines_delta ..) ρ).trans
      (combines_sat_l A.map.zfc.1 _ _ _ _ _))

theorem grading_iff {k w B R L E X Y : M.Domain} : GradeSystem_d (S := M) k w B R L E X Y ↔
    GradeSystem_d (S := A.N) (A.e k) (A.e w) (A.e B) (A.e R) (A.e L) (A.e E) (A.e X) (A.e Y) := by
  let ρ : Env M 8 := ⟨![k,w,B,R,L,E,X,Y],fun _ => k⟩
  exact (gradeSystem_sat_l A.P.z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).symm.trans
    ((delta0_image_l A.e A.map.inj A.map.full (gradeSystem_delta ..) ρ).trans
      (gradeSystem_sat_l A.map.zfc.1 _ _ _ _ _ _ _ _ _))

def checkedOrder (π : Filtration M) : Filtration A.N where
  z := A.map.zfc
  k := A.e π.k
  B := A.e π.B
  R := A.e π.R
  L := A.e π.L
  ord := image_ordinal_l A.e A.map.inj A.map.full A.P.z.1
    (internal_foundation_l (A.P.stable A.last).1.order (ZFC.models_zf_l A.P.z) A.gen) π.ord
  laws := A.filtration_iff.mp π.laws

def checkedGrades {π : Filtration M} {w : M.Domain} (g : Grades π w) :
    Grades (A.checkedOrder π) (A.e w) :=
  ⟨A.e g.E,A.e g.M,A.e g.N,A.grading_iff.mp g.laws⟩

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)

abbrev successorOrder := A.checkedOrder t.T.first

theorem checked_combines : t.successorOrder.Combines :=
  A.combines_iff.mp ((t.T.j₁.combines t.T.W.K t.T.B t.T.R t.T.L).mp
    (Presentation.combines (π := t.T.ground) A.last t.repr))

abbrev GradingData := t.T.GradedHistory

namespace GradingData
variable {t : A.Setup d c} (g : t.GradingData)

abbrev actual := A.checkedGrades g.first

theorem active : g.actual.Active (A.e A.length) := A.mem_iff.mpr g.critical

theorem first_successor :
    ∃ j, A.N.mem j (A.e t.T.κ₁) ∧ A.N.SuccessorOf j (A.e A.length) ∧
      g.actual.Rules (A.e A.length) j :=
  g.actual.next g.active

end GradingData
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
