import Formalizations.CHBracket.HullAtomic

/-!
# Boolean operations and projection of predicates

Projection requires two requests. One puts the projected set in the
family and the second brings a witness for each projected point into
the transitive part.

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

set_predicate Outside_d / hullOutside_m (H x z) in S :=
  ⟪∀ i, i ∈ z ↔ i ∈ H ∧ ¬ i ∈ x⟫

set_predicate Intersect_d / hullMeet_m (x y z) in S :=
  ⟪∀ i, i ∈ z ↔ i ∈ x ∧ i ∈ y⟫

set_predicate Domain_d / hullDomain_m (H x z) in S :=
  ⟪∀ i, i ∈ z ↔ i ∈ H ∧ ∃ j ∈ H, link_sat_l(x,j,i)⟫

def BooleanRules (S : Structure.{1}) (X H N : S.Domain) :=
  Request X (fun x _ => Outside_d (S := S) H x) N ∧
  Request X (Intersect_d (S := S)) N ∧
  Request X (fun x _ => Domain_d (S := S) H x) N ∧
  Request X (fun x y z => S.mem z H ∧ Link_d S x z y) N

theorem Layer.boolean_rules {M : Scale (S := S) κ} (L : Layer M) :
    Enforce M L.X (BooleanRules S L.X L.H) := by
  have zf := M.zf
  let H := L.H
  unfold BooleanRules
  refine Enforce.both ?_ (Enforce.both ?_ (Enforce.both ?_ (?_)))
  · apply request_of_table M
    intro B
    obtainₛ T, e := ⟪t ∈ B | ∃ p z, kpair0_sat_l(t,p,z) ∧
      ∃ x y, kpair0_sat_l(p,x,y) ∧ hullOutside_sat_l(H,x,z)⟫
    exact ⟨T,e⟩
  · apply request_of_table M
    intro B
    obtainₛ T, e := ⟪t ∈ B | ∃ p z, kpair0_sat_l(t,p,z) ∧
      ∃ x y, kpair0_sat_l(p,x,y) ∧ hullMeet_sat_l(x,y,z)⟫
    exact ⟨T,e⟩
  · apply request_of_table M
    intro B
    obtainₛ T, e := ⟪t ∈ B | ∃ p z, kpair0_sat_l(t,p,z) ∧
      ∃ x y, kpair0_sat_l(p,x,y) ∧ hullDomain_sat_l(H,x,z)⟫
    exact ⟨T,e⟩
  · apply request_of_table M
    intro B
    obtainₛ T, e := ⟪t ∈ B | ∃ p z, kpair0_sat_l(t,p,z) ∧
      ∃ x y, kpair0_sat_l(p,x,y) ∧ z ∈ H ∧ link_sat_l(x,z,y)⟫
    exact ⟨T,e⟩

namespace Slice
variable {M : Scale (S := S) κ} {L : Layer M} (Q : Slice L)
local notation "I" => pairing M.zfc
local notation "size" => S.CardinalLessOrEqual I
local notation "short" => SmallSet_d I κ
variable (r : BooleanRules S L.X L.H Q.N)
include Q r

theorem outside (m : S.mem A Q.N) : ∃ B, S.mem B Q.N ∧ Outside_d (S := S) L.H A B := by
  obtain ⟨D,t⟩ := KP.difference_exists_d M.kp A L.H
  exact r.1 _ m _ m ⟨D,(L.power _).mpr (fun _ s => ((t _).mp s).1),t⟩

theorem meet (a : S.mem A Q.N) (b : S.mem B Q.N) :
    ∃ C, S.mem C Q.N ∧ Intersect_d (S := S) A B C := by
  obtain ⟨D,t⟩ := KP.intersection_exists_d M.kp A B
  have h := (L.power _).mp (Q.sub _ a)
  exact r.2.1 _ a _ b ⟨D,(L.power _).mpr (fun _ s => h _ ((t _).mp s).1),t⟩

theorem operations : Operations_d S Q.U Q.N := by
  refine ⟨?_,?_,?_⟩
  · intro A m
    obtain ⟨B,b,e⟩ := Q.outside r m
    exact ⟨B,b,fun _ t => (e _).trans (and_iff_right (Q.her t))⟩
  · intro A a B b
    obtain ⟨C,c,t⟩ := Q.meet r a b
    exact ⟨C,c,fun _ _ => t _⟩
  intro A a
  let H := L.H
  have zf := M.zf
  obtainₛ D, t := ⟪i ∈ H | ∃ j ∈ H, link_sat_l(A,j,i)⟫
  obtain ⟨B,b,e⟩ := r.2.2.1 _ a _ a ⟨D,(L.power _).mpr (fun _ s => ((t _).mp s).1),t⟩
  refine ⟨B,b,fun x m => (e x).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,y,h,p⟩
    obtain ⟨z,l,g,w⟩ := r.2.2.2 _ a _ (Q.param m) ⟨y,L.inside _ h,h,p⟩
    exact ⟨z,(Q.read _).mpr ⟨l,g⟩,w⟩
  rintro ⟨y,h,p⟩
  exact ⟨Q.her m,y,Q.her h,p⟩

theorem separate (a : S.mem A Q.U) (b : S.mem B Q.N) :
    ∃ C, S.mem C Q.U ∧ Intersect_d (S := S) A B C := by
  obtain ⟨C,c,t⟩ := Q.meet r (Q.param a) b
  exact ⟨C,(Q.read _).mpr ⟨c,L.subset (fun _ h => ((t _).mp h).1) (Q.her a)⟩,t⟩

end Slice

end Measurables
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
