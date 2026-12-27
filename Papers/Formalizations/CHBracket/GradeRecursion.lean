import Formalizations.CHBracket.GradeLaws

/-!
# Bounded recursion, prefix and cover laws for the grading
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

set_predicate Recurses_d / recurses_m (k w B R L M N i) in S :=
  ⟪∀ m ∈ w, ∀ n ∈ w, nextIndex_sat_l(m,n) →
    ∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ B, cell_sat_l(M,i,p,q,r) →
    ∀ t ∈ B, ∀ u ∈ B,
      (∀ s ∈ B, cell_sat_l(M,i,s,t,u) → cell_sat_l(N,i,n,p,s) →
        cell_sat_l(N,i,m,q,t) ∧ cell_sat_l(N,i,m,r,u)) ∧
      (cell_sat_l(N,i,m,q,t) → cell_sat_l(N,i,m,r,u) →
        ∀ x ∈ B, restrict_sat_l(k,B,R,L,i,t,x) → restrict_sat_l(k,B,R,L,i,u,x) →
          ∃ s ∈ B, cell_sat_l(M,i,s,t,u) ∧ cell_sat_l(N,i,n,p,s))⟫

theorem recurses_delta {d} (k w B R L M N i : Term d) :
    (recurses_m k w B R L M N i).IsDelta0 :=
  .forallMem _ <| .forallMem _ <| .imp (nextIndex_delta ..) <| .forallMem _ <|
    .forallMem _ <| .forallMem _ <| .imp (cell_delta ..) <| .forallMem _ <| .forallMem _ <|
    .conj (.forallMem _ <| .imp (cell_delta ..) <| .imp (cell_delta ..) <|
      .conj (cell_delta ..) (cell_delta ..)) <|
    .imp (cell_delta ..) <| .imp (cell_delta ..) <| .forallMem _ <| .imp (restrict_delta ..) <|
    .imp (restrict_delta ..) <| .existsMem _ <| .conj (cell_delta ..) (cell_delta ..)

set_predicate Local_d / gradeLocal_m (k w B R L N i j) in S :=
  ⟪∀ m ∈ w, ∀ p ∈ B, level_sat_l(k,B,L,j,p) → ∀ q ∈ B,
    (∀ y ∈ B, level_sat_l(k,B,L,i,y) → meet_sat_l(B,R,p,y,q) → cell_sat_l(N,i,m,p,q)) ∧
    (level_sat_l(k,B,L,j,q) → rd_entry0_sat_l(q,p,R) → ∀ x ∈ B, restrict_sat_l(k,B,R,L,i,q,x) →
      ∀ r ∈ B, ∀ s ∈ B, cell_sat_l(N,i,m,p,r) → cell_sat_l(N,i,m,p,s) →
        rd_entry0_sat_l(r,q,R) → rd_entry0_sat_l(s,q,R) → ∀ a ∈ B, ∀ b ∈ B,
        restrict_sat_l(k,B,R,L,i,r,a) → restrict_sat_l(k,B,R,L,i,s,b) →
        divides_sat_l(B,R,a,b,x) → cell_sat_l(N,i,m,p,q))⟫

theorem gradeLocal_delta {d} (k w B R L N i j : Term d) :
    (gradeLocal_m k w B R L N i j).IsDelta0 :=
  .forallMem _ <| .forallMem _ <| .imp (level_delta ..) <| .forallMem _ <|
    .conj (.forallMem _ <| .imp (level_delta ..) <| .imp (meet_delta ..) (cell_delta ..)) <|
    .imp (level_delta ..) <| .imp (rd_entry0_delta_l ..) <| .forallMem _ <|
    .imp (restrict_delta ..) <| .forallMem _ <| .forallMem _ <| .imp (cell_delta ..) <|
    .imp (cell_delta ..) <| .imp (rd_entry0_delta_l ..) <| .imp (rd_entry0_delta_l ..) <|
    .forallMem _ <| .forallMem _ <| .imp (restrict_delta ..) <| .imp (restrict_delta ..) <|
    .imp (divides_delta ..) (cell_delta ..)

set_predicate Rules_d / gradeRules_m (k w B R L M N i j) in S :=
  ⟪children_sat_l(k,B,R,L,M,i,j) ∧ graded_sat_l(k,w,B,R,L,N,i,j) ∧
    recurses_sat_l(k,w,B,R,L,M,N,i) ∧ gradeLocal_sat_l(k,w,B,R,L,N,i,j)⟫

theorem gradeRules_delta {d} (k w B R L M N i j : Term d) :
    (gradeRules_m k w B R L M N i j).IsDelta0 :=
  .conj (children_delta ..) <| .conj (graded_delta ..) <|
    .conj (recurses_delta ..) (gradeLocal_delta ..)

set_predicate GradeSystem_d / gradeSystem_m (k w B R L E M N) in S :=
  ⟪marks_sat_l(k,E) ∧ ∀ i ∈ E, ∃ j ∈ k, nextIndex_sat_l(i,j) ∧ gradeRules_sat_l(k,w,B,R,L,M,N,i,j)⟫

theorem gradeSystem_delta {d} (k w B R L E M N : Term d) :
    (gradeSystem_m k w B R L E M N).IsDelta0 :=
  .conj (marks_delta ..) <| .forallMem _ <| .existsMem _ <|
    .conj (nextIndex_delta ..) (gradeRules_delta ..)

theorem Grading.Slice.rules (l₀ : Slice Δ i j) (wk : S.mem w π.k) :
    Rules_d (S := S) π.k w π.B π.R π.L M N i j := by
  refine ⟨l₀.children,l₀.graded wk,?_,?_⟩
  · intro m hm n hn e p _ q _ r _ l t _ u _
    have d := (next_index π.z.1 ((π.ord.mem wk).mem hn)).mp e
    refine ⟨fun _ _ k => l₀.descend (π.ord.transitive _ wk _ hm) d l k,?_⟩
    intro g h x _ tx ux
    obtain ⟨s,f,a⟩ := l₀.restore (π.ord.transitive _ wk _ hn) d l g h tx ux
    exact ⟨s,(l₀.split_spec f).1.1,f,a⟩
  intro m hm p _ lp q _
  have mk := π.ord.transitive _ wk _ hm
  refine ⟨fun _ _ ly => l₀.guard_prefix mk lp ly,?_⟩
  intro lq qp x _ qx r _ s _ u v rq sq a _ b _ ra sb h
  exact l₀.cover mk lp lq qx ra sb h u v rq sq qp

theorem Grading.gradeSystem (A : Grading π P F E M N) (count : CountableModels.SetForcing.Enumerated S)
    (lim : S.IsLimitOrdinal π.k) (wk : S.mem w π.k) :
    GradeSystem_d (S := S) π.k w π.B π.R π.L E M N := by
  refine ⟨marks P.z π.ord A.chosen,?_⟩
  intro i ei
  have k₀ := ZF.modelsKP (ZFC.models_zf_l P.z)
  obtain ⟨j,s⟩ := KP.exists_successor k₀ i
  have jk := oc_succ_in_lim_l k₀ lim ((A.chosen _).mp ei).1 s
  obtain ⟨l⟩ := A.slice count ei jk s
  exact ⟨j,jk,(next_index π.z.1 (π.ord.mem jk)).mpr s,l.rules wk⟩

end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
