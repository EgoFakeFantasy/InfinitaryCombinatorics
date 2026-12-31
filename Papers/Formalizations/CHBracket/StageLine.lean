import Formalizations.CHBracket.StageBudget
import Formalizations.CHBracket.PoolPath

/-!
# State records for a graded fusion construction

The task table J records which condition may be used with a specified
budget at a specified stage. Each edge remembers every earlier budget.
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
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}
open Pool

set_predicate State_d / stageRecord_m (B X J p C i x) in S :=
  ⟪∃ q ∈ B, ∃ A ∈ X, kpair0_sat_l(x,q,A) ∧ Pool.triple_sat_l(J,i,A,q) ∧
    (Formula.satisfies_isEmpty_iff(i) →
      Formula.satisfies_extensionalEq_iff_eq(q,p) ∧ Formula.satisfies_extensionalEq_iff_eq(A,C))⟫

set_predicate Step_d / stageLink_m (k w B R L E N U i x y) in S :=
  ⟪∀ p A q C, kpair0_sat_l(x,p,A) → kpair0_sat_l(y,q,C) →
    A ⊆ C ∧ stageRequest_sat_l(E,U,i,p,C) ∧ saveGrades_sat_l(k,w,B,R,L,E,N,A,p,q)⟫

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Append_d / stageAppend_m (k w B R L E N U X J p C H y) in S using I :=
  ⟪∃ i, Formula.satisfies_isDomain_iff(i,H) ∧ stageRecord_sat_l(B,X,J,p,C,i,y) ∧
    ∀ j x, entry_sat_l(j,x,H) → stageLink_sat_l(k,w,B,R,L,E,N,U,i,x,y)⟫

namespace Grades
variable (g₀ : Grades π w)

abbrev State (_h : Grades π w) (X J p C i x) := State_d (S := S) π.B X J p C i x
abbrev Step (U i x y) := Step_d (S := S) π.k w π.B π.R π.L g₀.E g₀.N U i x y
abbrev Task (_h : Grades π w) (J n A p) := Pool.Triple_d (S := S) J n A p

structure Agenda (g₀ : Grades π w) (J p C : S.Domain) : Prop where
  hw : S.IsOmega w
  first : π.Has p
  initial : g₀.Budget C
  start : ∀ i, S.mem i w → (∀ z, ¬ S.mem z i) → g₀.Task J i C p
  move : ∀ i j, S.mem i w → S.mem j w → S.SuccessorOf j i →
    ∀ q A B, π.Has q → g₀.Budget A → g₀.Budget B → S.MemberSubset A B →
      g₀.Task J i A q → ∃ r, g₀.Save A q r ∧ g₀.Task J j B r

structure Line (g₀ : Grades π w) (J p C X U n H : S.Domain) : Prop where
  fn : S.IsSetFunction (pairing π.z) H
  dom : S.IsDomainOf (pairing π.z) n H
  atRow : ∀ i x, Rd_entry_d i x H → g₀.State X J p C i x
  link : ∀ i j x y, S.mem i j → Rd_entry_d i x H → Rd_entry_d j y H → g₀.Step U j x y

end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
