import Formalizations.CHBracket.CutSmaller
import Formalizations.CHBracket.CutRestrictions

/-!
# The finite meet at one node

An accepted target open may be intersected simultaneously with the
value of the mark and all projected children. The calculation is in
the permitted family of the target, even when the homomorphism is
only in the ambient ground.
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

set_predicate Hit_d / hit_m (B R L Y G i d U) in S :=
  ⟪U ∈ Y ∧ Open_d(B,R,U) ∧ Early_d(B,R,L,i,U) ∧
    ∃ V, rd_entry0_sat_l(U,V,G) ∧ d ∈ V⟫

set_predicate Refines_d / refines_m (B R L Y G H i d A U) in S :=
  ⟪Hit_d(B,R,L,Y,G,i,d,U) ∧ U ⊆ A ∧
    ∃ p W, rd_entry0_sat_l(d,p,H) ∧ Minimum_d(B,R,p,W) ∧ U ⊆ W⟫

namespace Hom
variable {P Q : System S J} {m : Marking P Q} (π : Hom m)
variable {U V W A X Y F G H d e r : S.Domain}

abbrev Hit (Y i d U) := Hit_d (S := S) Q.B Q.R Q.L Y π.graph i d U
abbrev Refines (Y i d A U) := Refines_d (S := S) Q.B Q.R Q.L Y π.graph m.H i d A U

theorem top_hit (c : Q.Closed Y) (h : P.Has d) (i) : π.Hit Y i d Q.B :=
  ⟨c.top,Q.top,Q.top_early,P.B,π.top,h⟩

theorem pair_hit (c : Q.Closed Y) (a : π.Hit Y i d U) (b : π.Hit Y i d V) :
    ∃ W, π.Hit Y i d W ∧ Inter_d (S := S) U V W := by
  obtain ⟨W,t,g⟩ := c.inter _ _ a.1 b.1
  obtain ⟨T,o,s⟩ := Q.meet a.2.1 b.2.1
  have eq := P.z.1.eq_of_same_members T W fun p => (s p).trans (g p).symm
  subst T
  obtain ⟨X,r⟩ := π.total o
  obtain ⟨_,_,u,A,h,k⟩ := a
  obtain ⟨_,_,v,B,y,z⟩ := b
  exact ⟨W,⟨t,o,Q.meet_early u v g,X,r,(π.meet h y r g d).mpr ⟨k,z⟩⟩,g⟩

theorem projection_hit (c : Q.Closed Y) (k : S.mem i J)
    (h : π.Hit Y j d U) (p : P.Cut i d e) : ∃ W, Q.Pr i U W ∧ π.Hit Y i e W := by
  obtain ⟨W,t,b⟩ := c.project _ k _ h.1
  have u := Q.pr_open k h.2.1 b
  obtain ⟨X,g⟩ := π.total u
  obtain ⟨_,_,_,V,v,m'⟩ := h
  exact ⟨W,b,t,u,Q.pr_early k b,X,g,π.project_hit k v b g m' p⟩

theorem mark_hit (c : Q.Closed Y) (k : S.mem i J) (l : P.Level i d) :
    ∃ p W, m.Maps d p ∧ Q.Value p W ∧ π.Hit Y i d W := by
  obtain ⟨p,h⟩ := m.total l.1
  obtain ⟨W,t,o⟩ := c.value _ (m.range h)
  obtain ⟨X,r⟩ := π.total o.1
  have y := Q.level (m.preserves _ k _ _ _ _ h h (P.self l))
  exact ⟨p,W,h,o,t,o.1,Q.value_early k y o,X,r,π.marked h r o.2.1⟩

theorem inf_hit (c : Q.Closed Y) (hw : S.IsOmega w) (fin : Finite_d (pairing P.z) w X)
    (h : P.Has d) (s : ∀ V, S.mem V X → π.Hit Y i d V) :
    ∃ U, Q.Infimum X U ∧ π.Hit Y i d U := by
  obtain ⟨U,l,g⟩ := c.inf hw fin (fun _ t => (s _ t).1)
  have o := Q.inf_open (fun _ t => (s _ t).2.1) g
  have e := Q.inf_early (fun _ t => (s _ t).2.2.1) g
  obtain ⟨V,r⟩ := π.total o
  refine ⟨U,g,l,o,e,V,r,π.finite_hit hw fin g r h ?_⟩
  intro A k
  obtain ⟨_,a,_,B,b,m'⟩ := s A k
  exact ⟨a,fun _ z => π.unique b z ▸ m'⟩

theorem fan (c : Q.Closed Y) (hw : S.IsOmega w) (fin : Finite_d (pairing P.z) w X)
    (k : S.mem i J) (l : P.Level i d) (a : π.Hit Y i d A)
    (s : ∀ V, S.mem V X → π.Hit Y i d V) :
    ∃ U, π.Refines Y i d A U ∧ ∀ V, S.mem V X → S.MemberSubset U V := by
  obtain ⟨p,W,g,o,t⟩ := π.mark_hit c k l
  obtain ⟨B,b,u⟩ := π.pair_hit c a t
  obtain ⟨V,v,r⟩ := π.inf_hit c hw fin l.1 s
  obtain ⟨U,h,e⟩ := π.pair_hit c b r
  have bw (x) (m : S.mem x U) := (u x).mp ((e x).mp m).1
  exact ⟨U,⟨h,fun x m => (bw x m).1,p,W,g,o,fun x m => (bw x m).2⟩,
    fun _ n x m => ((v _).mp ((e x).mp m).2).2 _ n⟩

end Hom
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
