import Formalizations.CHBracket.GradeRecursion

/-!
# Transport of the grading through the two ultrapowers

On the first copy the critical point is marked, since it is a limit
ordinal. All subsequent marked indices satisfy the same rules.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}

namespace TransitiveModel
variable (M : TransitiveModel S)

theorem gradeSystem (k w B R L E X Y : M.X.Domain) :
    GradeSystem_d (S := M.X) k w B R L E X Y ↔ GradeSystem_d (S := S) k.val w.val B.val R.val L.val E.val X.val Y.val := by
  let ρ : Env M.X 8 := ⟨![k,w,B,R,L,E,X,Y],fun _ => k⟩
  exact (gradeSystem_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).symm.trans
    ((M.delta (gradeSystem_delta ..) ρ).trans (gradeSystem_sat_l M.z.1 _ _ _ _ _ _ _ _ _))

end TransitiveModel

namespace Embedding
variable {M N : TransitiveModel S} (e : Embedding M N)

theorem gradeSystem (k w B R L E X Y : M.X.Domain) :
    GradeSystem_d k.val w.val B.val R.val L.val E.val X.val Y.val ↔
      GradeSystem_d (e.map k).val (e.map w).val (e.map B).val (e.map R).val (e.map L).val (e.map E).val (e.map X).val (e.map Y).val := by
  let ρ : Env M.X 8 := ⟨![k,w,B,R,L,E,X,Y],fun _ => k⟩
  rw [← M.gradeSystem k w B R L E X Y,← N.gradeSystem (e.map k) (e.map w) (e.map B) (e.map R) (e.map L) (e.map E) (e.map X) (e.map Y)]
  exact (gradeSystem_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).symm.trans
    ((e.transfer (gradeSystem_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl) ρ).trans
      (gradeSystem_sat_l N.ext _ _ _ _ _ _ _ _ _))

end Embedding

structure Grades (π : Filtration S) (w : S.Domain) where
  E : S.Domain
  M : S.Domain
  N : S.Domain
  laws : GradeSystem_d (S := S) π.k w π.B π.R π.L E M N

namespace Grades
variable (g₀ : Grades π w)

abbrev Active (i) := S.mem i g₀.E
abbrev Pair (i p q r) := IsSplit (S := S) g₀.M i p q r
abbrev Keep (i m p q) := Preserves (S := S) g₀.N i m p q
abbrev Rules (i j) := Rules_d (S := S) π.k w π.B π.R π.L g₀.M g₀.N i j

theorem below (ei : g₀.Active i) : S.mem i π.k := g₀.laws.1.1 _ ei

theorem limit_active (ik : S.mem i π.k) (l : S.IsLimitOrdinal i) : g₀.Active i :=
  g₀.laws.1.2 _ ik l.2.2

theorem next (ei : g₀.Active i) :
    ∃ j, S.mem j π.k ∧ S.SuccessorOf j i ∧ g₀.Rules i j := by
  obtain ⟨j,jk,s,l⟩ := g₀.laws.2 _ ei
  exact ⟨j,jk,(next_index π.z.1 (π.ord.mem jk)).mp s,l⟩

theorem rules (ei : g₀.Active i) (s : S.SuccessorOf j i) :
    S.mem j π.k ∧ g₀.Rules i j := by
  obtain ⟨t,k,d,l⟩ := g₀.next ei
  obtain rfl := π.z.1.eq_of_same_members t j (fun y => (d _).trans (s _).symm)
  exact ⟨k,l⟩

end Grades

namespace Lifted
variable {T : Lifted S κ w}

structure GradedHistory (T : Lifted S κ w) where
  E : T.M₀.X.Domain
  M : T.M₀.X.Domain
  N : T.M₀.X.Domain
  laws : GradeSystem_d (S := S) κ w T.B.val T.R.val T.L.val E.val M.val N.val

namespace GradedHistory
variable (D₀ : GradedHistory T)

def source : Grades T.ground w := ⟨D₀.E.val,D₀.M.val,D₀.N.val,D₀.laws⟩

def first : Grades T.first w := by
  have h := (T.j₁.gradeSystem T.W.K T.nat T.B T.R T.L D₀.E D₀.M D₀.N).mp D₀.laws
  rw [T.small_nat] at h
  exact ⟨(T.j₁.map D₀.E).val,(T.j₁.map D₀.M).val,(T.j₁.map D₀.N).val,h⟩

def second : Grades T.second w := by
  have h := (T.j₂.gradeSystem T.W.K T.nat T.B T.R T.L D₀.E D₀.M D₀.N).mp D₀.laws
  rw [T.small_nat₂] at h
  exact ⟨(T.j₂.map D₀.E).val,(T.j₂.map D₀.M).val,(T.j₂.map D₀.N).val,h⟩

theorem critical : D₀.first.Active κ := D₀.first.limit_active T.move (limit T.W.zf T.W.start)

end GradedHistory
end Lifted
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
