import Formalizations.CHBracket.HullSlots

/-!
# Keeping the parameter graphs in the closed family

Only four kinds of requests are needed for the variable graphs. A
graph may have entries outside the chosen part. Its required behavior
is tested on tuples from that part.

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

namespace Measurables
open YesMetaZFC.SetTheory.LargeCardinal
open InfinitaryCombinatorics.CountableSupport (pairing)
open Alternating Alternating.Pool
variable {S : Structure.{1}} {κ U D J w A B R F E H T K G N X Y V W P C O
  a b c d e f g h i j k m n p q s t u v x y z η μ χ δ ν α β γ : S.Domain}

def SlotRules (S : Structure.{1}) (X H N : S.Domain) :=
  Request X (fun _ _ => Id_d (S := S) H) N ∧
  Request X (fun x _ => Const_d (S := S) H x) N ∧
  Request X (fun _ _ => First_d (S := S) H) N ∧
  Request X (fun x _ => Shift_d (S := S) H x) N

theorem Layer.slot_rules {M : Scale (S := S) κ} (L : Layer M) :
    Enforce M L.X (SlotRules S L.X L.H) := by
  have zf := M.zf
  let H := L.H
  unfold SlotRules
  refine Enforce.both ?_ (Enforce.both ?_ (Enforce.both ?_ (?_)))
  · apply request_of_table M
    intro B
    obtainₛ T, e := ⟪t ∈ B | ∃ p z, kpair0_sat_l(t,p,z) ∧
      ∃ x y, kpair0_sat_l(p,x,y) ∧ hullId_sat_l(H,z)⟫
    exact ⟨T,e⟩
  · apply request_of_table M
    intro B
    obtainₛ T, e := ⟪t ∈ B | ∃ p z, kpair0_sat_l(t,p,z) ∧
      ∃ x y, kpair0_sat_l(p,x,y) ∧ hullConst_sat_l(H,x,z)⟫
    exact ⟨T,e⟩
  · apply request_of_table M
    intro B
    obtainₛ T, e := ⟪t ∈ B | ∃ p z, kpair0_sat_l(t,p,z) ∧
      ∃ x y, kpair0_sat_l(p,x,y) ∧ hullFirst_sat_l(H,z)⟫
    exact ⟨T,e⟩
  · apply request_of_table M
    intro B
    obtainₛ T, e := ⟪t ∈ B | ∃ p z, kpair0_sat_l(t,p,z) ∧
      ∃ x y, kpair0_sat_l(p,x,y) ∧ hullShift_sat_l(H,x,z)⟫
    exact ⟨T,e⟩

namespace Slice
variable {M : Scale (S := S) κ} {L : Layer M} (Q : Slice L)
local notation "I" => pairing M.zfc
local notation "size" => S.CardinalLessOrEqual I
local notation "short" => SmallSet_d I κ
include Q

theorem slots (r : SlotRules S L.X L.H Q.N) :
    ∃ F, (∀ f, S.mem f F ↔ S.mem f Q.N ∧ Slot_d (S := S) L.H f) ∧ Variables_d S Q.U F := by
  have zf := M.zf
  let H := L.H
  let N := Q.N
  obtainₛ F, e := ⟪f ∈ N | hullSlot_sat_l(H,f)⟫
  have k := Q.param Q.contains
  obtain ⟨a,u,t,c⟩ := r.1 _ k _ k L.identity
  obtain ⟨b,v,h,d⟩ := r.2.2.1 _ k _ k L.first
  refine ⟨F,e,⟨a,(e _).mpr ⟨u,t⟩,fun _ m => c _ (Q.her m)⟩,?_,
    ⟨b,(e _).mpr ⟨v,h⟩,fun _ i _ j => d _ (Q.her i) _ (Q.her j)⟩,?_⟩
  · intro x m
    obtain ⟨g,y,l,f⟩ := r.2.1 _ (Q.param m) _ k (L.constant (Q.her m))
    exact ⟨g,(e _).mpr ⟨y,l⟩,fun _ w => f _ (Q.her w)⟩
  intro f m
  obtain ⟨y,l⟩ := (e _).mp m
  obtain ⟨g,b,j,p⟩ := r.2.2.2 _ y _ k (L.shift l)
  exact ⟨g,(e _).mpr ⟨b,j⟩,fun _ i _ m _ t => p _ (Q.her i) _ (Q.her m) _ (Q.her t)⟩

end Slice

end Measurables
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
