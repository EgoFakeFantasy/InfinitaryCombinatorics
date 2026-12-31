import Formalizations.CHBracket.TransferReach
import Formalizations.CHBracket.ColorContinuations

/-!
# The certificate in the second ultrapower

The Boolean labelling was produced in the ambient ground. Its graph
is internally finite and all its values belong to the second model.
Thus the existential witness itself is available there. Only the
assignment tables, not the external homomorphism, occur in the test.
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

namespace Lifted.Tables
variable {T : Lifted S κ w} (C : T.Tables)
variable {i j p q a b d e f r s x y : S.Domain}
open Transfer
variable {N E I D W A K H U V Z' : S.Domain}

namespace Pattern
variable {C} (t : C.Pattern b N E I D W)
include t
variable {π : Hom C.marking} {P F B v u z : S.Domain}
    (along : ∀ x e, Rd_entry_d x e P → Paired T D r a x e)
    (req : π.Requests T.D.U N E I P B) (lab : π.Labelling T.D.U N E I P B F)
include along req lab

omit along in
theorem label_mem : S.mem F T.D.U := by
  refine T.M₂.finite_graph T.hw t.fin (fun x m =>
    T.D.tr _ (T.A.secondPoint T.D).property _ (t.short m)) lab.1 ?_
  intro x v h
  obtain ⟨_,_,l⟩ := req.product.2.1 _ (lab.1.bound_l h).1
  exact (π.labels lab req l h).1

omit along req in
theorem stamp (i' : Rd_entry_d x i I) (s' : Rd_entry_d x s D) (v : Rd_entry_d x V F) :
    Stamp_d (S := S) (T.σ I) (T.σ D) F x (T.σ i) (T.σ s) V :=
  ⟨t.cut_image i',t.node_image s',v,fun _ u => (fn0_function_l T.W.kp lab.1).1.2 _ _ _ u v⟩

theorem certificate (c : T.Paint d) (selected : Decides c K W F) :
    Cert_d (S := S) T.κ₂ T.second.B T.second.R T.second.L T.κ₁ c.second K
      N (T.σ E) (T.σ I) (T.σ D) W κ r F := by
  intro x m
  obtain ⟨i,_,u⟩ := t.cuts.2.1 x m
  obtain ⟨s,_,v⟩ := t.nodes.2.1 x m
  obtain ⟨U,l,h⟩ := lab.1.2.1 x m
  refine ⟨T.σ i,T.σ s,U,t.stamp lab u v h,(π.input _).mp l,t.access along req lab u v h,
    fun k p => selected x U p k h,?_⟩
  intro y n e
  obtain ⟨j,_,a⟩ := t.cuts.2.1 y n
  obtain ⟨s',_,b⟩ := t.nodes.2.1 y n
  obtain ⟨V,_,f⟩ := lab.1.2.1 y n
  exact ⟨T.σ j,T.σ s',V,t.stamp lab a b f,
    t.proceed along req lab u h ((t.edge m n).mp e) a b f⟩

omit along req lab in
theorem produce (c : T.Paint d) (f : C.Colours π c H) (s : S.MemberSubset K d)
    (g : C.source.Sum H K V) (tree : C.Tree N E I P)
    (p : ∀ x e, Rd_entry_d x e P → Paired T D r a x e)
    (l : C.Selected W I P V) :
    ∃ F, S.mem F T.D.U ∧ Cert_d (S := S) T.κ₂ T.second.B T.second.R T.second.L T.κ₁
      c.second K N (T.σ E) (T.σ I) (T.σ D) W κ r F := by
  obtain ⟨B,F,v,h,k,_⟩ := C.continuations π c f s g tree l
  exact ⟨F,t.label_mem v h,t.certificate p v h c k⟩

end Pattern
end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
