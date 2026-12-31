import Formalizations.CHBracket.HullPairs
import Formalizations.CHBracket.HullBoolean

/-!
# Restricting the ambient normal measure

Intersect the ambient family of large sets with the transitive part.
The existing Boolean closure requests already provide the needed
intersections and relative complements.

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
  a b c d e f g h i j k m n p q s t u v x y z η μ χ δ ν α β γ : S.Domain}

structure NormalFamily (S : Structure.{1}) (κ D : S.Domain) : Prop where
  maximal : FilterZF.Maximal_d (ℳ := S) κ D
  free : Ed_nonprincipal_d D
  complete : Ed_complete_d κ κ D
  normal : Nm_normal_d κ D

structure Trace {M : Scale (S := S) κ} {L : Layer M} (Q : Slice L) (D U : S.Domain) : Prop where
  measure : NormalFamily S κ D
  read : ∀ A, S.mem A U ↔ S.mem A Q.U ∧ S.mem A D

namespace Trace
variable {M : Scale (S := S) κ} {L : Layer M} {Q : Slice L} (T₀ : Trace Q D U)
include T₀

theorem internal : Internal_d S κ Q.U U := by
  intro A a
  obtain ⟨b,d⟩ := (T₀.read _).mp a
  exact ⟨b,T₀.measure.maximal.1.1 _ d⟩

theorem filter (rules : BooleanRules S L.X L.H Q.N) : Filter_d S κ Q.U U := by
  have u := T₀.measure.maximal
  have r := T₀.read
  refine ⟨(r _).mpr ⟨Q.contains,u.1.2.1⟩,?_,?_,?_,?_,?_⟩
  · intro A a
    obtain ⟨x,t⟩ := u.2.1 _ ((r _).mp a).2
    exact ⟨x,t,t⟩
  · exact fun _ a _ b s t => (r _).mpr ⟨b,u.1.2.2.1 _ _ ((r _).mp a).2 t s⟩
  · intro A a B b
    obtain ⟨m,j⟩ := (r _).mp a
    obtain ⟨n,k⟩ := (r _).mp b
    obtain ⟨C,d,e⟩ := Q.separate rules m (Q.param n)
    obtain ⟨E,h,s,t⟩ := u.1.2.2.2 _ _ j k
    have sub : S.MemberSubset C κ := fun _ l => u.1.1 _ j _ ((e _).mp l).1
    exact ⟨C,(r _).mpr ⟨d,u.1.2.2.1 _ _ h (fun _ l => (e _).mpr ⟨s _ l,t _ l⟩) sub⟩,e⟩
  · intro A a sub
    obtain ⟨B,b,e⟩ := Q.outside rules (Q.param a)
    obtain ⟨C,d,c⟩ := Q.separate rules Q.contains b
    have t x : S.mem x C ↔ S.mem x κ ∧ ¬ S.mem x A :=
      (c x).trans (and_congr_right fun i => (e x).trans (and_iff_right (L.low _ i)))
    obtain ⟨P,p⟩ := ZF.exists_powerSet M.zf κ
    exact (FilterZF.maximal_decides_d M.kp p u sub t).imp
      (fun i => (r _).mpr ⟨a,i⟩) (fun i => ⟨C,(r _).mpr ⟨d,i⟩,t⟩)
  exact fun _ _ _ m h => T₀.measure.free _ _ h ((r _).mp m).2

theorem array (a : Sequence_d S i F) (b : Into_d S i F U) : Fn0_d i D F :=
  entries a (fun _ m _ t => ((T₀.read _).mp (b _ m _ t)).2)

end Trace

end Measurables
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
