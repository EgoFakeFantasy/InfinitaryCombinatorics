import Formalizations.CHBracket.GradeSteps

/-!
# Finite sets of protection requirements

A mask lists all requested positive levels, including the smaller
positive ones. Removing one entry at a time therefore matches the
recursion on the canonical children.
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

set_predicate Mask_d / gradeMask_m (w E A) in S :=
  ⟪(∀ z ∈ A, ∃ i ∈ E, ∃ n ∈ w, kpair0_sat_l(z,i,n) ∧ ∃ x ∈ n, x ∈ n) ∧
    ∀ i ∈ E, ∀ n ∈ w, rd_entry0_sat_l(i,n,A) →
      ∀ m ∈ n, ∀ x ∈ m, rd_entry0_sat_l(i,m,A)⟫

set_predicate Save_d / saveGrades_m (k w B R L E N A p q) in S :=
  ⟪p ∈ B ∧ q ∈ B ∧ rd_entry0_sat_l(q,p,R) ∧
    ∀ i ∈ E, ∀ m ∈ w, rd_entry0_sat_l(i,m,A) → keepsAt_sat_l(k,B,R,L,N,i,m,p,q)⟫

set_predicate Remove_d / removeGrade_m (A C i n) in S :=
  ⟪∃ z ∈ A, kpair0_sat_l(z,i,n) ∧ C ⊆ A ∧ ¬ z ∈ C ∧
    ∀ y ∈ A, y ∈ C ∨ Formula.satisfies_extensionalEq_iff_eq(y,z)⟫

set_predicate Peel_d / peelGrade_m (w E A C i m n) in S :=
  ⟪i ∈ E ∧ m ∈ w ∧ n ∈ w ∧ nextIndex_sat_l(m,n) ∧ Remove_d(A,C,i,n) ∧
    (∀ j ∈ E, ∀ l ∈ w, rd_entry0_sat_l(j,l,A) → ¬ j ∈ i) ∧
    (∀ l ∈ w, rd_entry0_sat_l(i,l,C) → l ∈ n)⟫

theorem gradeMask_delta {d} (w E A : Term d) : (gradeMask_m w E A).IsDelta0 :=
  .conj (.forallMem _ <| .existsMem _ <| .existsMem _ <|
    .conj (kpair0_delta_l ..) (.existsMem _ (.mem ..))) <|
    .forallMem _ <| .forallMem _ <| .imp (rd_entry0_delta_l ..) <|
    .forallMem _ <| .forallMem _ (rd_entry0_delta_l ..)

theorem saveGrades_delta {d} (k w B R L E N A p q : Term d) :
    (saveGrades_m k w B R L E N A p q).IsDelta0 :=
  .conj (.mem ..) <| .conj (.mem ..) <| .conj (rd_entry0_delta_l ..) <|
    .forallMem _ <| .forallMem _ <| .imp (rd_entry0_delta_l ..) (keepsAt_delta ..)

theorem removeGrade_delta {d} (A C i n : Term d) : (removeGrade_m A C i n).IsDelta0 :=
  .existsMem _ <| .conj (kpair0_delta_l ..) <| .conj (.atom ..) <|
    .conj (.neg (.mem ..)) (.forallMem _ (.disj (.mem ..) (.atom ..)))

theorem peelGrade_delta {d} (w E A C i m n : Term d) : (peelGrade_m w E A C i m n).IsDelta0 :=
  .conj (.mem ..) <| .conj (.mem ..) <| .conj (.mem ..) <| .conj (nextIndex_delta ..) <|
    .conj (removeGrade_delta ..) <| .conj
      (.forallMem _ <| .forallMem _ <| .imp (rd_entry0_delta_l ..) (.neg (.mem ..))) <|
    .forallMem _ <| .imp (rd_entry0_delta_l ..) (.mem ..)

namespace Grades
variable (g₀ : Grades π w)
abbrev Mask (A) := Mask_d (S := S) w g₀.E A
abbrev Save (A p q) := Save_d (S := S) π.k w π.B π.R π.L g₀.E g₀.N A p q
abbrev Peel (A C i m n) := Peel_d (S := S) w g₀.E A C i m n

theorem mask_entry (h : g₀.Mask A) (e : Rd_entry_d i n A) :
    g₀.Active i ∧ S.mem n w ∧ ∃ x, S.mem x n := by
  obtain ⟨z,t,v⟩ := e
  obtain ⟨a,ha,b,hb,l,x,d,_⟩ := h.1 _ v
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ t l
  exact ⟨ha,hb,x,d⟩

theorem save_refl (A : S.Domain) (hp : π.Has p) : g₀.Save A p p :=
  ⟨hp,hp,π.refl hp,fun _ ei _ hm _ => g₀.keep_refl ei hm hp⟩

theorem save_trans (d : g₀.Save A p q) (e : g₀.Save A q r) : g₀.Save A p r :=
  ⟨d.1,e.2.1,π.trans e.2.1 d.2.1 d.1 e.2.2.1 d.2.2.1,fun _ ei _ hm t =>
    g₀.keep_trans ei hm (d.2.2.2 _ ei _ hm t) (e.2.2.2 _ ei _ hm t)⟩

theorem save_sub (d : g₀.Save A p q) (s : S.MemberSubset C A) : g₀.Save C p q := by
  refine ⟨d.1,d.2.1,d.2.2.1,?_⟩
  rintro i ei m hm ⟨z,h,v⟩
  exact d.2.2.2 _ ei _ hm ⟨z,h,s _ v⟩

theorem save_interval (iv : g₀.Intervals) (d : g₀.Save A p r) (hq : π.Has q)
    (qp : π.Le q p) (rq : π.Le r q) : g₀.Save A q r :=
  ⟨hq,d.2.1,rq,fun _ ei _ hm t =>
    iv _ ei _ hm _ d.1 _ hq _ d.2.1 qp rq (d.2.2.2 _ ei _ hm t)⟩

end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
