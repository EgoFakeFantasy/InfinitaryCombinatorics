import Formalizations.CHBracket.ProgramChoice

/-!
# Evaluating a coded tuple of representatives

An assignment of representatives is an internal sequence on omega.
Evaluation at any index produces a source assignment. All evaluations
can be collected into a single input table.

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

namespace Programs
open YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport (pairing)
variable {S : Structure.{1}} {κ U D J w A B R F E H T L K I₀ G Q Z₀ N a b c d e g h i j k m n p q r s t x y z : S.Domain}

set_predicate Sample_d / sampleAt_m (w A i f) in S :=
  ⟪∀ j ∈ w, ∀ r, rd_entry0_sat_l(j,r,A) →
    ∀ x, (rd_entry0_sat_l(j,x,f) ↔ rd_entry0_sat_l(i,x,r))⟫

variable {W : Frame (S := S) κ} (P : Index W)
local notation "I" => pairing W.zfc

theorem sample (a : Fn0_d w P.functions A) (m : S.mem i P.I) :
    ∃ f, S.IsSetFunctionFromTo I f w W.U ∧ Sample_d (S := S) w A i f := by
  have z := W.zf
  let U := W.U
  obtainₛ f, t, e := ⟪j ∈ w ↦ x ∈ U | ∃ r, rd_entry0_sat_l(j,r,A) ∧ rd_entry0_sat_l(i,x,r)⟫
    using (pairing W.zfc)
  case bound =>
    rintro j x _ ⟨r,u,v⟩
    exact ((P.entries (a.bound_l u).2).bound_l v).2
  case total =>
    intro j h
    obtain ⟨r,b,u⟩ := a.2.1 _ h
    obtain ⟨x,_,v⟩ := (P.entries b).2.1 _ m
    exact ⟨x,r,u,v⟩
  case unique =>
    rintro j _ x y ⟨r,u,v⟩ ⟨s,g,h⟩
    obtain rfl := (fn0_function_l W.kp a).1.2 j r s u g
    exact P.unique (a.bound_l u).2 v h
  refine ⟨f,t,fun j h r u x => ⟨?_,fun v => (e _ _).mpr ⟨h,r,u,v⟩⟩⟩
  intro v
  obtain ⟨_,s,g,t⟩ := (e _ _).mp v
  obtain rfl := (fn0_function_l W.kp a).1.2 j r s u g
  exact t

theorem table (E : S.Domain) (a : Fn0_d w P.functions A) :
    ∃ T, (∀ i f, Rd_entry_d i f T ↔ S.mem i P.I ∧ S.mem f E ∧ Sample_d (S := S) w A i f) ∧
      Input_d (S := S) W.U (kit W).F E w T := by
  have z := W.zf
  let Y := P.I
  obtain ⟨B,b⟩ := KP.kprod_exists_l W.kp Y E
  obtainₛ T, t := ⟪p ∈ B | ∃ i f, kpair0_sat_l(p,i,f) ∧ sampleAt_sat_l(w,A,i,f)⟫
  have r := (cut_table W.kp (A := Y) (B := E) (P := B) b t).2
  refine ⟨T,r,fun j h => ?_⟩
  obtain ⟨v,m,s⟩ := (kit W).slots.1
  obtain ⟨l,u,k⟩ := a.2.1 _ h
  refine ⟨v,m,l,((P.functions_iff _).mp u).1,fun i y f _ p =>
    ⟨i,y,s _ y,fun x _ => ?_⟩⟩
  obtain ⟨hi,_,e⟩ := (r i f).mp p
  refine Iff.trans ?_ (e _ h _ k x).symm
  constructor
  · rintro (t | ⟨empty,_⟩)
    · exact link.mp t
    obtain ⟨_,_,p,q,r⟩ := (P.entries u).2.1 _ hi
    exact (empty _ r).elim
  exact fun t => .inl (link.mpr t)

theorem same_sample (a : Fn0_d w P.functions A)
    (x : S.IsSetFunctionFromTo I f w W.U) (y : S.IsSetFunctionFromTo I g w W.U)
    (m : Sample_d (S := S) w A i f) (n : Sample_d (S := S) w A i g) : f = g := by
  apply YesMetaZFC.Model.Forcing.Internal.entry_ext_l S W.zfc.1 x.1.1 y.1.1
  intro j b
  by_cases t : S.mem j w
  · obtain ⟨r,_,u⟩ := a.2.1 _ t
    exact (m _ t _ u _).trans (n _ t _ u _).symm
  exact iff_of_false (fun e => t (x.input_mem_of_pairMember e))
    (fun e => t (y.input_mem_of_pairMember e))

end Programs
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
