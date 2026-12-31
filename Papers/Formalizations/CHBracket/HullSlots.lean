import Formalizations.CHBracket.HullFixed
import Formalizations.CHBracket.HullOrders

/-!
# Selecting variables in the hereditary layer

We use partial graphs that are single-valued on hereditary points.
Besides identity and constants we need the first coordinate of a pair
and the operation of ignoring a newly bound variable.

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

set_predicate Slot_d / hullSlot_m (H f) in S :=
  ⟪∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, link_sat_l(f,x,y) → link_sat_l(f,x,z) →
    Formula.satisfies_extensionalEq_iff_eq(y,z)⟫

set_predicate Id_d / hullId_m (H f) in S :=
  ⟪hullSlot_sat_l(H,f) ∧ ∀ x ∈ H, link_sat_l(f,x,x)⟫

set_predicate Const_d / hullConst_m (H c f) in S :=
  ⟪hullSlot_sat_l(H,f) ∧ ∀ x ∈ H, link_sat_l(f,x,c)⟫

set_predicate First_d / hullFirst_m (H f) in S :=
  ⟪hullSlot_sat_l(H,f) ∧ ∀ x ∈ H, ∀ y ∈ H, nested_sat_l(f,x,y,x)⟫

set_predicate Shift_d / hullShift_m (H f g) in S :=
  ⟪hullSlot_sat_l(H,g) ∧ ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, link_sat_l(f,y,z) → nested_sat_l(g,x,y,z)⟫

namespace Layer
variable {M : Scale (S := S) κ} (L : Layer M)
local notation "I" => pairing M.zfc
local notation "size" => S.CardinalLessOrEqual I
local notation "short" => SmallSet_d I κ
include L

theorem slot {rel : S.Domain → S.Domain → Prop}
    (e : ∀ p, S.mem p F ↔ S.mem p L.H ∧ ∃ x y, KPair_d S p x y ∧ rel x y)
    (fn : ∀ x y z, S.mem y L.H → S.mem z L.H → rel x y → rel x z → y = z) :
    S.mem F L.X ∧ Slot_d (S := S) L.H F ∧
      ∀ x y, S.mem x L.H → S.mem y L.H → rel x y → Link_d S F x y := by
  have read x y (h : Link_d S F x y) : rel x y := by
    obtain ⟨p,m,t⟩ := h
    obtain ⟨_,_,_,u,k⟩ := (e _).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l S t u
    exact k
  refine ⟨(L.power _).mpr (fun _ m => ((e _).mp m).1),?_,?_⟩
  · exact fun _ _ _ i _ j u v => fn _ _ _ i j (read _ _ u) (read _ _ v)
  intro x y a b h
  obtain ⟨p,t⟩ := (pairing M.zfc).total x y
  exact ⟨p,(e _).mpr ⟨L.paired a b t,x,y,t,h⟩,t⟩

theorem identity : ∃ F, S.mem F L.X ∧ Id_d (S := S) L.H F := by
  have z := M.zf
  let H := L.H
  obtainₛ F, e := ⟪p ∈ H | ∃ x y, kpair0_sat_l(p,x,y) ∧ x = y⟫
  obtain ⟨m,a,b⟩ := L.slot (rel := fun x y => x = y) e
    (fun _ _ _ _ _ u v => u.symm.trans v)
  exact ⟨F,m,a,fun _ t => b _ _ t t rfl⟩

theorem constant (m : S.mem c L.H) : ∃ F, S.mem F L.X ∧ Const_d (S := S) L.H c F := by
  have z := M.zf
  let H := L.H
  obtainₛ F, e := ⟪p ∈ H | ∃ x y, kpair0_sat_l(p,x,y) ∧ y = c⟫
  obtain ⟨u,a,b⟩ := L.slot (rel := fun _ y => y = c) e
    (fun _ _ _ _ _ i j => i.trans j.symm)
  exact ⟨F,u,a,fun _ t => b _ _ t m rfl⟩

theorem first : ∃ F, S.mem F L.X ∧ First_d (S := S) L.H F := by
  have z := M.zf
  let H := L.H
  obtainₛ F, e := ⟪p ∈ H | ∃ x y, kpair0_sat_l(p,x,y) ∧ ∃ b, kpair0_sat_l(x,y,b)⟫
  obtain ⟨m,a,b⟩ := L.slot (rel := fun x y => ∃ b, KPair_d S x y b) e
    (fun _ _ _ _ _ u v => (kpair_injective_l S u.choose_spec v.choose_spec).1)
  refine ⟨F,m,a,fun x t y u => ?_⟩
  obtain ⟨p,k⟩ := (pairing M.zfc).total x y
  exact ⟨p,k,b _ _ (L.paired t u k) t ⟨y,k⟩⟩

theorem shift (h : Slot_d (S := S) L.H f) :
    ∃ F, S.mem F L.X ∧ Shift_d (S := S) L.H f F := by
  have z := M.zf
  let H := L.H
  obtainₛ F, e := ⟪p ∈ H | ∃ x y, kpair0_sat_l(p,x,y) ∧
    ∃ a, ∃ b ∈ H, kpair0_sat_l(x,a,b) ∧ link_sat_l(f,b,y)⟫
  obtain ⟨m,a,b⟩ := L.slot (F := F) (rel := fun x y =>
    ∃ a b, S.mem b L.H ∧ KPair_d S x a b ∧ Link_d S f b y) e (by
      rintro x y z u v ⟨_,_,t,k,l⟩ ⟨_,_,_,d,c⟩
      obtain ⟨rfl,rfl⟩ := kpair_injective_l S k d
      exact h _ t _ u _ v l c)
  refine ⟨F,m,a,fun x t y u w v l => ?_⟩
  obtain ⟨p,k⟩ := (pairing M.zfc).total x y
  exact ⟨p,k,b _ _ (L.paired t u k) v ⟨x,y,u,k,l⟩⟩

end Layer

end Measurables
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
