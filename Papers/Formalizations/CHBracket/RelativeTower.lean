import Formalizations.CHBracket.RelativePowerCode
import Formalizations.CHBracket.RelativeDiagram
import Formalizations.CHBracket.RelativeSubsets

/-!
# First-order critical point and commutation assertions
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

set_predicate Witnesses_d / witnesses_m (k U D A B j l t s) in S :=
  ⟪∃ I E F G π τ c d,
    doubleCode_sat_l(k,U,D,I,E) ∧
    powerCode_sat_l(U,k,D,F,A,π) ∧ powerCode_sat_l(U,I,E,G,B,τ) ∧
    c ∈ G ∧ d ∈ G ∧ coordinates_sat_l(k,c,d) ∧
    diagGraph_sat_l(U,A,k,F,π,j) ∧ diagGraph_sat_l(U,B,I,G,τ,l) ∧
    factorGraph_sat_l(A,B,F,G,I,c,π,τ,t) ∧ factorGraph_sat_l(A,B,F,G,I,d,π,τ,s)⟫

set_predicate Cross_d / cross_m (U j l t s) in S :=
  ⟪∀ x ∈ U, ∃ a b, rd_entry0_sat_l(x,a,j) ∧ rd_entry0_sat_l(x,b,l) ∧
    rd_entry0_sat_l(a,b,t) ∧ rd_entry0_sat_l(a,b,s)⟫

set_predicate Critical_d / critical_m (k j t s) in S :=
  ⟪(∀ a ∈ k, rd_entry0_sat_l(a,a,j) ∧ rd_entry0_sat_l(a,a,s)) ∧
    ∃ b c, rd_entry0_sat_l(k,b,j) ∧ k ∈ b ∧ rd_entry0_sat_l(k,b,s) ∧
      (∀ a ∈ b, rd_entry0_sat_l(a,a,t)) ∧ rd_entry0_sat_l(b,c,t) ∧ b ∈ c⟫

set_predicate Shared_d / shared_m (k U A) in S :=
  ⟪∀ X, X ⊆ k → (X ∈ U ↔ X ∈ A)⟫

set_predicate Tower_d / tower_m (k U D) in S :=
  ⟪∃ A B j l t s, witnesses_sat_l(k,U,D,A,B,j,l,t,s) ∧ cross_sat_l(U,j,l,t,s) ∧
    critical_sat_l(k,j,t,s) ∧ shared_sat_l(k,U,A)⟫



namespace Power
variable {W : Frame (S := S) κ}

theorem graphs {w} (h : S.IsOmega w) (c : OmegaClosed_d (S := S) W.U w)
    (A : Power W.single) (B : Power W.double) {j l t s}
    (a : CodedMap (S := S) (A := W.U) (B := A.U) A.j j)
    (b : CodedMap (S := S) (A := W.U) (B := B.U) B.j l)
    (d : CodedMap (S := S) (A := A.U) (B := B.U) (A.k B) t)
    (e : CodedMap (S := S) (A := A.U) (B := B.U) (A.sigma B) s) :
    Witnesses_d (S := S) κ W.U W.D A.U B.U j l t s ∧ Cross_d (S := S) W.U j l t s ∧
      Critical_d (S := S) κ j t s := by
  refine ⟨?_,?_,?_⟩
  · exact ⟨W.box,W.second,W.single.functions,W.double.functions,A.π,B.π,
      W.double.raw W.left.coord,W.double.raw W.right.coord,
      ⟨W.box_iff,W.fubini_exists.choose_spec⟩,A.code h (W.single_meets h c),
      B.code h (W.double_meets h c),W.double.raw_mem _,W.double.raw_mem _,W.coordinates,
      A.diag_graph a,B.diag_graph b,W.left.factor_graph A B d,W.right.factor_graph A B e⟩
  · intro x m
    let y : W.X.Domain := ⟨_,m⟩
    refine ⟨_,_,a.2 y,b.2 y,?_,?_⟩
    · rw [← W.left.commutes A B y]
      exact d.2 _
    rw [← W.right.commutes A B y]
    exact e.2 _
  refine ⟨fun i m => ?_,A.firstImage,_,a.2 W.K,A.moves,?_,fun x u => ?_,
    d.2 (A.j W.K),A.k_moves B⟩
  · have u := a.2 ⟨i,W.small m⟩
    have v := e.2 ⟨i,A.tr _ A.contains _ m⟩
    rw [A.fixes m] at u
    change Rd_entry_d i (A.sigma B _).val s at v
    rw [A.sigma_fixes B m] at v
    exact ⟨u,v⟩
  · rw [← A.sigma_moves B]
    exact e.2 ⟨κ,A.contains⟩
  have q := d.2 ⟨x,A.image_down u⟩
  change Rd_entry_d x (A.k B _).val t at q
  rwa [A.k_fixes B u] at q

theorem tower {w} (h : S.IsOmega w) (c : OmegaClosed_d (S := S) W.U w)
    (A : Power W.single) (B : Power W.double) : Tower_d (S := S) κ W.U W.D := by
  obtain ⟨j,a⟩ := A.coded
  obtain ⟨l,b⟩ := B.coded
  obtain ⟨t,d⟩ := W.left.coded A B
  obtain ⟨s,e⟩ := W.right.coded A B
  obtain ⟨p,q,r⟩ := graphs h c A B a b d e
  exact ⟨A.U,B.U,j,l,t,s,p,q,r,fun _ m => A.same_subsets m⟩

end Power
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
