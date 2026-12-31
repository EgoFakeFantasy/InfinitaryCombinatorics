import Formalizations.CHBracket.RelativeFactorGraph
import Formalizations.CHBracket.RelativeCoordinates

/-!
# A first-order description of the actual two collapses

The relation and the graph domain are specified exactly. The
well-foundedness clause is quantified over sets in the ambient
model, and the collapse certificate allows repeated values.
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

set_predicate RepCode_d / repCode_m (I U F) in S :=
  ⟪∀ f, f ∈ F ↔ f ∈ U ∧ fn0_sat_l(I,U,f)⟫

set_predicate RelCode_d / relCode_m (F D R) in S :=
  ⟪∀ f g, rd_entry0_sat_l(f,g,R) ↔ f ∈ F ∧ g ∈ F ∧
    ∃ A ∈ D, ∀ i ∈ A, below_sat_l(i,f,g)⟫

set_predicate PowerCode_d / powerCode_m (U I D F T π) in S :=
  ⟪repCode_sat_l(I,U,F) ∧ ∃ R, relCode_sat_l(F,D,R) ∧
    wf_rel_sat_l(F,R) ∧ wc_map_sat_l(F,R,T,π)⟫

set_predicate DoubleCode_d / doubleCode_m (k U D I E) in S :=
  ⟪(∀ p, p ∈ I ↔ ∃ i ∈ k, ∃ j ∈ k, kpair0_sat_l(p,i,j)) ∧
    ∀ R, R ∈ E ↔ R ∈ U ∧ R ⊆ I ∧ fubini_sat_l(D,R)⟫

set_predicate Coordinates_d / coordinates_m (k c d) in S :=
  ⟪∀ i ∈ k, ∀ j ∈ k, ∀ p, kpair0_sat_l(p,i,j) →
    rd_entry0_sat_l(p,i,c) ∧ rd_entry0_sat_l(p,j,d)⟫

set_predicate DiagGraph_d / diagGraph_m (U T I F π j) in S :=
  ⟪fn0_sat_l(U,T,j) ∧ ∀ x y, rd_entry0_sat_l(x,y,j) → diag_sat_l(I,F,π,x,y)⟫

set_predicate FactorGraph_d / factorGraph_m (T V F G I c π τ k) in S :=
  ⟪fn0_sat_l(T,V,k) ∧ ∀ x y, rd_entry0_sat_l(x,y,k) →
    factor_sat_l(F,G,I,c,π,τ,x,y)⟫

theorem Power.code {W : Frame (S := S) κ} {P : Index W} (V : Power P)
    {w} (h : S.IsOmega w) (c : P.Meets w) :
    PowerCode_d (S := S) W.U P.I P.D P.functions V.U V.π :=
  ⟨P.functions_iff,_,P.rel_iff,P.wf h c,V.collapse⟩

theorem Frame.coordinates (W : Frame (S := S) κ) :
    Coordinates_d (S := S) κ (W.double.raw W.left.coord) (W.double.raw W.right.coord) := by
  intro i m j n p h
  rw [kpair_unique_l S W.zfc.1 h (W.paired i j)]
  have a := W.double.value W.left.coord (W.in_box m n)
  have b := W.double.value W.right.coord (W.in_box m n)
  have u : (W.double.val W.left.coord (W.pair i j)).val = i := W.fst_val m n
  have v : (W.double.val W.right.coord (W.pair i j)).val = j := W.snd_val m n
  rw [u] at a
  rw [v] at b
  exact ⟨a,b⟩

theorem Power.diag_graph {W : Frame (S := S) κ} {P : Index W} (V : Power P)
    {j} (c : CodedMap (S := S) (A := W.U) (B := V.U) V.j j) :
    DiagGraph_d (S := S) W.U V.U P.I P.functions V.π j := by
  refine ⟨c.1,fun x y t => ?_⟩
  let a : W.X.Domain := ⟨_,(c.1.bound_l t).1⟩
  exact (V.diagonal a y).mpr (c.read W.kp a t)

theorem Projection.factor_graph {W : Frame (S := S) κ} {P Q : Index W}
    (L : Projection P Q) (A : Power P) (B : Power Q)
    {k} (c : CodedMap (S := S) (A := A.U) (B := B.U) (L.map A B) k) :
    FactorGraph_d (S := S) A.U B.U P.functions Q.functions Q.I (Q.raw L.coord) A.π B.π k := by
  refine ⟨c.1,fun x y t => ?_⟩
  let a : A.X.Domain := ⟨_,(c.1.bound_l t).1⟩
  exact (L.spec A B a y).mpr (c.read W.kp a t)

end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
