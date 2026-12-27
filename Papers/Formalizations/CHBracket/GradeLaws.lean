import Formalizations.CHBracket.GradePrefix

/-!
# Bounded laws at one marked index

All quantifiers use the length, the numbered poset or the model's
natural numbers. Even the comparison of immediate successors uses
only a bounded test on the ordinal.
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

set_predicate NextIndex_d / nextIndex_m (i j) in S :=
  ⟪i ∈ j ∧ ∀ y ∈ j, y ∈ i ∨ Formula.satisfies_extensionalEq_iff_eq(y,i)⟫

theorem nextIndex_delta {d} (i j : Term d) : (nextIndex_m i j).IsDelta0 :=
  .conj (.mem ..) <| .forallMem _ (.disj (.mem ..) (.atom ..))

theorem next_index (z : Extensional S) (o : S.IsOrdinal j) :
    NextIndex_d (S := S) i j ↔ S.SuccessorOf j i := by
  refine ⟨fun h y => ⟨fun hy => (h.2 y hy).imp_right (fun (e : y = i) t => by rw [e]),?_⟩,
    fun e => ⟨e.predecessor_mem,fun y hy => ((e y).mp hy).imp_right
      (fun c => z.eq_of_same_members _ _ c)⟩⟩
  rintro (e|e)
  · exact o.transitive _ h.1 _ e
  exact (z.eq_of_same_members _ _ e).symm ▸ h.1

set_predicate Children_d / children_m (k B R L M i j) in S :=
  ⟪(∀ p ∈ B, level_sat_l(k,B,L,j,p) → ∃ q ∈ B, ∃ r ∈ B, cell_sat_l(M,i,p,q,r)) ∧
    (∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ B, cell_sat_l(M,i,p,q,r) →
      level_sat_l(k,B,L,j,p) ∧ level_sat_l(k,B,L,j,q) ∧ level_sat_l(k,B,L,j,r) ∧
      branchJoin_sat_l(B,R,q,r,p) ∧
      (∃ x ∈ B, restrict_sat_l(k,B,R,L,i,p,x) ∧ restrict_sat_l(k,B,R,L,i,q,x) ∧
        restrict_sat_l(k,B,R,L,i,r,x)) ∧
      (∀ s ∈ B, ∀ t ∈ B, cell_sat_l(M,i,p,s,t) →
        Formula.satisfies_extensionalEq_iff_eq(q,s) ∧ Formula.satisfies_extensionalEq_iff_eq(r,t)))⟫

theorem children_delta {d} (k B R L M i j : Term d) :
    (children_m k B R L M i j).IsDelta0 :=
  .conj (.forallMem _ <| .imp (level_delta ..) <| .existsMem _ <| .existsMem _ (cell_delta ..)) <|
    .forallMem _ <| .forallMem _ <| .forallMem _ <| .imp (cell_delta ..) <|
    .conj (level_delta ..) <| .conj (level_delta ..) <| .conj (level_delta ..) <|
    .conj (branchJoin_delta ..) <| .conj
      (.existsMem _ <| .conj (restrict_delta ..) <| .conj (restrict_delta ..) (restrict_delta ..)) <|
    .forallMem _ <| .forallMem _ <| .imp (cell_delta ..) (.conj (.atom ..) (.atom ..))

set_predicate Graded_d / graded_m (k w B R L N i j) in S :=
  ⟪∀ m ∈ w, ∀ p ∈ B,
    (level_sat_l(k,B,L,j,p) → cell_sat_l(N,i,m,p,p)) ∧
    (∀ q ∈ B,
      ((∀ x ∈ m, ¬ x ∈ m) → level_sat_l(k,B,L,j,p) → level_sat_l(k,B,L,j,q) →
        rd_entry0_sat_l(q,p,R) → cell_sat_l(N,i,m,p,q)) ∧
      (cell_sat_l(N,i,m,p,q) → level_sat_l(k,B,L,j,p) ∧ level_sat_l(k,B,L,j,q) ∧
        rd_entry0_sat_l(q,p,R) ∧
        (∀ n ∈ w, (∀ x ∈ n, x ∈ m) → cell_sat_l(N,i,n,p,q)) ∧
        (∀ r ∈ B, cell_sat_l(N,i,m,q,r) → cell_sat_l(N,i,m,p,r))))⟫

theorem graded_delta {d} (k w B R L N i j : Term d) : (graded_m k w B R L N i j).IsDelta0 :=
  .forallMem _ <| .forallMem _ <| .conj (.imp (level_delta ..) (cell_delta ..)) <|
    .forallMem _ <| .conj
      (.imp (.forallMem _ (.neg (.mem ..))) <| .imp (level_delta ..) <| .imp (level_delta ..) <|
        .imp (rd_entry0_delta_l ..) (cell_delta ..)) <|
    .imp (cell_delta ..) <| .conj (level_delta ..) <| .conj (level_delta ..) <|
    .conj (rd_entry0_delta_l ..) <| .conj
      (.forallMem _ <| .imp (.forallMem _ (.mem ..)) (cell_delta ..)) <|
    .forallMem _ (.imp (cell_delta ..) (cell_delta ..))

namespace Grading.Slice
variable (l₀ : Slice Δ i j)
include l₀

theorem children : Children_d (S := S) π.k π.B π.R π.L M i j := by
  constructor
  · intro p _ hp
    obtain ⟨q,r,d⟩ := l₀.split hp
    obtain ⟨_,hq,hr,_⟩ := l₀.split_spec d
    exact ⟨q,hq.1,r,hr.1,d⟩
  intro p _ q _ r _ d
  obtain ⟨hp,hq,hr,g,x,px,qx,rx⟩ := l₀.split_spec d
  exact ⟨hp,hq,hr,g,⟨x,px.1.1,px,qx,rx⟩,fun _ _ _ _ => l₀.split_unique d⟩

theorem graded (wk : S.mem w π.k) : Graded_d (S := S) π.k w π.B π.R π.L N i j := by
  intro m hm p _
  have mk := π.ord.transitive _ wk _ hm
  refine ⟨l₀.guard_refl mk,fun q _ => ⟨fun e => l₀.guard_zero mk (fun x a => e _ a a),?_⟩⟩
  intro g
  obtain ⟨hp,hq,qp⟩ := l₀.guard_le g
  exact ⟨hp,hq,qp,fun n h s => l₀.guard_weaken (π.ord.transitive _ wk n h) s g,
    fun _ _ => l₀.guard_trans mk g⟩

end Grading.Slice
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
