import Formalizations.CHBracket.RelativeFactor

/-!
# The factor graph belongs to the ground

The formula uses only graphs of representatives, the coordinate,
the two collapse maps and their domains.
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

set_predicate Factor_d / factor_m (F G I c π τ x y) in S :=
  ⟪∃ f ∈ F, ∃ g ∈ G, rd_entry0_sat_l(f,x,π) ∧ rd_entry0_sat_l(g,y,τ) ∧
    ∀ i ∈ I, ∃ j z, rd_entry0_sat_l(i,j,c) ∧ rd_entry0_sat_l(j,z,f) ∧ rd_entry0_sat_l(i,z,g)⟫



namespace Projection
variable {W : Frame (S := S) κ} {P Q : Index W} (L : Projection P Q)
variable (A : Power P) (B : Power Q)

theorem spec (x : A.X.Domain) (y : S.Domain) :
    Factor_d (S := S) P.functions Q.functions Q.I (Q.raw L.coord) A.π B.π x.val y ↔
      (L.map A B x).val = y := by
  constructor
  · rintro ⟨f,u,g,v,p,q,t⟩
    obtain ⟨a,rfl⟩ := P.realize u
    obtain ⟨b,rfl⟩ := Q.realize v
    have h : A.tag a = x := Subtype.ext (A.read a p)
    rw [← h,L.on_tag]
    refine Eq.trans ((B.eq_iff _ b).mpr (Q.all ?_)) (B.read b q)
    intro i m
    obtain ⟨j,z,r,e,d⟩ := t _ m
    rw [L.pull_val _ m,atIndex,Q.eval_eq (f := L.coord) r]
    exact Subtype.ext ((P.eval_eq (f := a) e).trans (Q.eval_eq (f := b) d).symm)
  rintro rfl
  obtain ⟨a,rfl⟩ := A.onto x
  rw [L.on_tag]
  refine ⟨_,P.raw_mem a,_,Q.raw_mem (L.pull a),A.entry a,B.entry _,fun i m => ?_⟩
  have e := Q.value (L.pull a) m
  rw [L.pull_val _ m] at e
  exact ⟨_,_,Q.value _ m,P.value a (L.into _ m),e⟩

theorem coded :
    ∃ G, CodedMap (S := S) (A := A.U) (B := B.U) (L.map A B) G := by
  have Z := W.zf
  let J := kp_pair_l W.kp
  let U := A.U
  let V := B.U
  let F := P.functions
  let G := Q.functions
  let I := Q.I
  let c := Q.raw L.coord
  let π := A.π
  let τ := B.π
  obtainₛ f, h, r := ⟪x ∈ U ↦ y ∈ V | factor_sat_l(F,G,I,c,π,τ,x,y)⟫ using J
  case bound =>
    intro x y m t
    exact ((L.spec A B ⟨_,m⟩ y).mp t) ▸ (L.map A B ⟨_,m⟩).property
  case total =>
    intro x m
    exact ⟨_,(L.spec A B ⟨_,m⟩ _).mpr rfl⟩
  case unique =>
    intro x m y z a b
    exact ((L.spec A B ⟨_,m⟩ y).mp a).symm.trans ((L.spec A B ⟨_,m⟩ z).mp b)
  exact ⟨_,fn0_of_function_l W.kp h,fun x =>
    (r _ _).mpr ⟨x.property,(L.spec A B x _).mpr rfl⟩⟩

end Projection
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
