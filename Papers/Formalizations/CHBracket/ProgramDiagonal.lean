import Formalizations.CHBracket.ProgramLos
import Formalizations.CHBracket.RelativeDiagonal

/-!
# Diagonal assignments for arbitrary internal arities

Every internal assignment in the source lifts to a tuple of constant
representatives. Every sample of this tuple recovers the same assignment.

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
variable {S : Structure.{1}} {κ U D J w A B R F E H T L K I₀ G Q Z₀ N a b c d e g h i j k m n p q r t x y z : S.Domain}

variable {W : Frame (S := S) κ} {P : Index W} (V : Power P)
local notation "I" => pairing W.zfc
local notation "Graph" => CodedMap (S := S) (A := W.U) (B := V.U) V.j

theorem injective (graph : Graph J) : S.IsSetInjectionFromTo I J W.U V.U := by
  have h := fn0_function_l W.kp graph.1
  refine ⟨h,fun x y z a b => ?_⟩
  let x₀ : W.X.Domain := ⟨x,h.input_mem_of_pairMember a⟩
  let y₀ : W.X.Domain := ⟨y,h.input_mem_of_pairMember b⟩
  have eq := (graph.read W.kp x₀ a).trans (graph.read W.kp y₀ b).symm
  obtain ⟨i,m,t⟩ := P.point ((V.eq_iff (P.fixed x₀) (P.fixed y₀)).mp eq)
  rw [P.fixed_val x₀ m,P.fixed_val y₀ m] at t
  exact congrArg Subtype.val t

theorem diagonal_tuple (graph : Graph J) (hf : S.IsSetFunctionFromTo I f w W.U)
    (fg : Smap_assign_d I w J f g) :
    ∃ A, Fn0_d w P.functions A ∧ Smap_assign_d I w V.π A g ∧
      ∀ i, S.mem i P.I → Sample_d (S := S) w A i f := by
  have z := W.zf
  let Y := P.I
  let B := P.functions
  obtainₛ A, a, e := ⟪j ∈ w ↦ r ∈ B | r ∈ B ∧
    ∃ x, rd_entry0_sat_l(j,x,f) ∧ ∀ i ∈ Y, rd_entry0_sat_l(i,x,r)⟫ using (pairing W.zfc)
  case total =>
    intro j m
    obtain ⟨x,h,u⟩ := hf.2.2 _ m
    let v : W.X.Domain := ⟨x,h⟩
    refine ⟨_,P.raw_mem (P.fixed v),x,u,fun i t => ?_⟩
    have d := P.value (P.fixed v) t
    rwa [P.fixed_val v t] at d
  case unique =>
    rintro j _ r s ⟨a,x,u,h⟩ ⟨b,y,v,k⟩
    obtain rfl := hf.1.2 _ _ _ u v
    have c := fn0_function_l W.kp (P.entries a)
    have d := fn0_function_l W.kp (P.entries b)
    apply YesMetaZFC.Model.Forcing.Internal.entry_ext_l S W.zfc.1 c.1.1 d.1.1
    intro i t
    constructor
    · intro l
      have m := c.input_mem_of_pairMember l
      obtain rfl := c.1.2 _ _ _ (h _ m) l
      exact k _ m
    intro l
    have m := d.input_mem_of_pairMember l
    obtain rfl := d.1.2 _ _ _ (k _ m) l
    exact h _ m
  refine ⟨A,fn0_of_function_l W.kp a,?_,?_⟩
  · intro j m r y l b
    obtain ⟨_,u,x,v,t⟩ := (e _ _).mp l
    let x₀ : W.X.Domain := ⟨x,hf.output_mem_of_pairMember v⟩
    have q := (V.diagonal x₀ y).mp ⟨r,u,t,b⟩
    exact fg _ m _ _ v (q ▸ graph.2 x₀)
  intro i hi j _ r l y
  obtain ⟨_,u,x,v,t⟩ := (e _ _).mp l
  constructor
  · intro m
    obtain rfl := hf.1.2 _ _ _ v m
    exact t _ hi
  intro m
  obtain rfl := P.unique u (t _ hi) m
  exact v

end Programs
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
