import Formalizations.CHBracket.HullLayer
import Formalizations.CHBracket.HullLimit

/-!
# The transitive part of a closed set of parameters

The chosen parameters include κ and a prescribed subset of κ. The
intersection with H(κ⁺) is transitive. The full set of parameters will
also serve as a stock of predicates on that intersection.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Measurables
open YesMetaZFC.SetTheory.LargeCardinal
open InfinitaryCombinatorics.CountableSupport (pairing)
open Alternating Alternating.Pool
variable {S : Structure.{1}} {κ U D J w A B R F E H T K G N X Y V W P C O
  a b c d e f g h i j k m n p q r s t u v x y z η μ χ δ ν α β γ : S.Domain}

section
variable {M : Scale (S := S) κ} (L : Layer M)
local notation "I" => pairing M.zfc
local notation "size" => S.CardinalLessOrEqual I
local notation "short" => SmallSet_d I κ

structure Slice where
  N : S.Domain
  U : S.Domain
  sub : S.MemberSubset N L.X
  bound : size N κ
  read : ∀ x, S.mem x U ↔ S.mem x N ∧ S.mem x L.H
  contains : S.mem κ U
  tr : S.TransitiveSet U
  close : ∀ Y, S.MemberSubset Y U → short Y → S.mem Y U

include L in
theorem slice {p : S.Domain → Prop} (r : Enforce M L.X p) (sub : S.MemberSubset A κ) :
    ∃ Q : Slice L, S.mem A Q.U ∧ p Q.N := by
  have z := M.zf
  let H := L.H
  obtain ⟨B,b,t⟩ := M.insert (M.refl κ) κ
  obtain ⟨C,c,d⟩ := M.insert b A
  have le : S.MemberSubset C L.X := by
    intro x m
    apply L.inside
    rcases (d x).mp m with i|rfl
    · exact ((t x).mp i).elim (L.low x) (fun h => h.symm ▸ L.contains)
    exact L.cut sub
  obtain ⟨N,u,n,k,⟨a,f⟩,h⟩ := hull M (L.rule.both r) le c
  obtainₛ U, e := ⟪x ∈ N | x ∈ H⟫
  have ko : S.mem κ U := (e _).mpr ⟨u _ ((d _).mpr (.inl ((t _).mpr (.inr rfl)))),L.contains⟩
  have tr : S.TransitiveSet U := by
    intro x m y l
    obtain ⟨i,j⟩ := (e _).mp m
    exact (e _).mpr ⟨a _ i j _ l,L.tr _ j _ l⟩
  have close Y (y : S.MemberSubset Y U) (s : short Y) : S.mem Y U := by
    have g := L.small_sets (A := Y) (fun _ w => ((e _).mp (y _ w)).2) s
    exact (e _).mpr ⟨h _ (L.inside _ g) (fun _ w => ((e _).mp (y _ w)).1) s,g⟩
  exact ⟨⟨N,U,n,k,e,ko,tr,close⟩,(e _).mpr ⟨u _ ((d _).mpr (.inr rfl)),L.cut sub⟩,f⟩

end

namespace Slice
variable {M : Scale (S := S) κ} {L : Layer M} (Q : Slice L)
local notation "I" => pairing M.zfc
local notation "size" => S.CardinalLessOrEqual I
local notation "short" => SmallSet_d I κ
include Q

theorem param (a : S.mem x Q.U) : S.mem x Q.N := ((Q.read _).mp a).1
theorem her (a : S.mem x Q.U) : S.mem x L.H := ((Q.read _).mp a).2
theorem low : S.MemberSubset κ Q.U := Q.tr _ Q.contains
theorem small : size Q.U κ := M.sub (fun _ => Q.param) Q.bound

end Slice

end Measurables
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
