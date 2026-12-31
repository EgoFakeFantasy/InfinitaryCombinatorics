import Formalizations.CHBracket.RelativeTower
import Formalizations.CHBracket.RelativeClosure
import Formalizations.CHBracket.RelativeIntersection
import Formalizations.CHBracket.RelativeFailure

/-!
# The transfer and bounded intersection conclusions as first-order assertions

The two sides share a single quadruple of map graphs. Both the
failure tests and the lists of measure-one sets are quantified
within the ambient model.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

set_predicate Arrays_d / arrays_m (k U D A) in S :=
  ⟪∀ g ∈ A, sequence_sat_l(k,g) → subsets_sat_l(k,k,g) → g ∈ U ∧
    ∀ b ∈ k, ∃ L ∈ D, ∀ x, x ∈ L ↔ x ∈ k ∧
      ∀ i ∈ b, ∀ Y, rd_entry0_sat_l(i,Y,g) → Y ∈ D → x ∈ Y⟫

set_predicate SameTables_d / sameTables_m (k U A) in S :=
  ⟪∀ T, (∀ p ∈ T, ∃ i ∈ k, ∃ j ∈ k, kpair0_sat_l(p,i,j)) → (T ∈ U ↔ T ∈ A)⟫

set_predicate Failed_d / failed_m (k R T i) in S :=
  ⟪∃ a ∈ k, rd_entry0_sat_l(i,a,R) ∧ rd_entry0_sat_l(i,a,T)⟫

set_predicate Collision_d / collision_m (k v X Y) in S :=
  ⟪∃ r ∈ v, rd_entry0_sat_l(k,r,X) ∧ rd_entry0_sat_l(k,r,Y)⟫

set_predicate Transfer_d / transfer_m (k U D A j s) in S :=
  ⟪∀ R ∈ U, ∀ T ∈ A, ∃ v X Y, rd_entry0_sat_l(k,v,j) ∧
    rd_entry0_sat_l(R,X,j) ∧ rd_entry0_sat_l(T,Y,s) ∧
    ((∃ C ∈ D, ∀ i ∈ C, failed_sat_l(k,R,T,i)) ↔ collision_sat_l(k,v,X,Y)) ∧
    (¬ collision_sat_l(k,v,X,Y) → ∃ L ∈ D, ∀ i, i ∈ L ↔ i ∈ k ∧ ¬ failed_sat_l(k,R,T,i))⟫

set_predicate Prepared_d / prepared_m (k U D w) in S :=
  ⟪∃ A B j l t s, witnesses_sat_l(k,U,D,A,B,j,l,t,s) ∧ cross_sat_l(U,j,l,t,s) ∧
    critical_sat_l(k,j,t,s) ∧ shared_sat_l(k,U,A) ∧
    omegaClosed_sat_l(A,w) ∧ omegaClosed_sat_l(B,w) ∧
    sameTables_sat_l(k,U,A) ∧ arrays_sat_l(k,U,D,A) ∧ transfer_sat_l(k,U,D,A,j,s)⟫

theorem Frame.prepare (W : Frame (S := S) κ) {w} (o : S.IsOmega w)
    (c : OmegaClosed_d (S := S) W.U w) : Prepared_d (S := S) κ W.U W.D w := by
  obtain ⟨A,B,_⟩ := W.diagram o c
  obtain ⟨j,a⟩ := A.coded
  obtain ⟨l,b⟩ := B.coded
  obtain ⟨t,d⟩ := W.left.coded A B
  obtain ⟨s,e⟩ := W.right.coded A B
  obtain ⟨x,y,z⟩ := Power.graphs o c A B a b d e
  obtain ⟨h,k⟩ := A.both_countably_closed B o c
  refine ⟨A.U,B.U,j,l,t,s,x,y,z,fun _ m => A.same_subsets m,h,k,?_,?_,?_⟩
  · exact fun _ m => A.same_square (fun p u => (W.box_iff p).mpr (m p u))
  · exact fun _ m u v => ⟨A.array m u v,fun _ g => A.bounded_array m u v g⟩
  intro R m T n
  let p : W.X.Domain := ⟨_,m⟩
  let q : A.X.Domain := ⟨_,n⟩
  refine ⟨A.firstImage,_,_,a.2 W.K,a.2 p,e.2 q,A.collision B p q,?_⟩
  exact fun f => A.transfer B p q (fun r u v w => f ⟨r,u,v,w⟩)

end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
