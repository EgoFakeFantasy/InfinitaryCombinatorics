import Formalizations.CHBracket.HullVariables

/-!
# Atomic tests on the transitive part

Each atomic predicate is coded by a subset of the hereditary layer.
Single-valuedness identifies the witnesses in the code with the given
values of the two parameter graphs.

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

set_predicate Belongs_d / hullBelongs_m (H x y z) in S :=
  ⟪∀ i, i ∈ z ↔ i ∈ H ∧ ∃ u ∈ H, ∃ v ∈ H,
    link_sat_l(x,i,u) ∧ link_sat_l(y,i,v) ∧ u ∈ v⟫

set_predicate Equals_d / hullEquals_m (H x y z) in S :=
  ⟪∀ i, i ∈ z ↔ i ∈ H ∧ ∃ u ∈ H, ∃ v ∈ H,
    link_sat_l(x,i,u) ∧ link_sat_l(y,i,v) ∧ Formula.satisfies_extensionalEq_iff_eq(u,v)⟫

set_predicate Subset_d / hullSubset_m (H x y z) in S :=
  ⟪∀ i, i ∈ z ↔ i ∈ H ∧ ∃ u ∈ H, ∃ v ∈ H,
    link_sat_l(x,i,u) ∧ link_sat_l(y,i,v) ∧ u ⊆ v⟫

def AtomicRules (S : Structure.{1}) (X H N : S.Domain) :=
  Request X (Belongs_d (S := S) H) N ∧
  Request X (Equals_d (S := S) H) N ∧
  Request X (Subset_d (S := S) H) N

theorem Layer.atomic_rules {M : Scale (S := S) κ} (L : Layer M) :
    Enforce M L.X (AtomicRules S L.X L.H) := by
  have zf := M.zf
  let H := L.H
  unfold AtomicRules
  refine Enforce.both ?_ (Enforce.both ?_ (?_))
  · apply request_of_table M
    intro B
    obtainₛ T, e := ⟪t ∈ B | ∃ p z, kpair0_sat_l(t,p,z) ∧
      ∃ x y, kpair0_sat_l(p,x,y) ∧ hullBelongs_sat_l(H,x,y,z)⟫
    exact ⟨T,e⟩
  · apply request_of_table M
    intro B
    obtainₛ T, e := ⟪t ∈ B | ∃ p z, kpair0_sat_l(t,p,z) ∧
      ∃ x y, kpair0_sat_l(p,x,y) ∧ hullEquals_sat_l(H,x,y,z)⟫
    exact ⟨T,e⟩
  · apply request_of_table M
    intro B
    obtainₛ T, e := ⟪t ∈ B | ∃ p z, kpair0_sat_l(t,p,z) ∧
      ∃ x y, kpair0_sat_l(p,x,y) ∧ hullSubset_sat_l(H,x,y,z)⟫
    exact ⟨T,e⟩

theorem atomic_test {rel : S.Domain → S.Domain → Prop} (a : Slot_d (S := S) H f)
    (b : Slot_d (S := S) H g) (t : ∀ i, S.mem i C ↔ S.mem i H ∧
      ∃ u, S.mem u H ∧ ∃ v, S.mem v H ∧ Link_d S f i u ∧ Link_d S g i v ∧ rel u v)
    (m : S.mem i H) (p : S.mem x H) (q : S.mem y H) (u : Link_d S f i x) (v : Link_d S g i y) :
    S.mem i C ↔ rel x y := by
  refine ⟨fun h => ?_,fun h => (t i).mpr ⟨m,x,p,y,q,u,v,h⟩⟩
  obtain ⟨_,z,l,w,d,r,s,e⟩ := (t i).mp h
  obtain rfl := a _ m _ p _ l u r
  obtain rfl := b _ m _ q _ d v s
  exact e

namespace Slice
variable {M : Scale (S := S) κ} {L : Layer M} (Q : Slice L)
local notation "I" => pairing M.zfc
local notation "size" => S.CardinalLessOrEqual I
local notation "short" => SmallSet_d I κ
include Q

theorem atomic (r : AtomicRules S L.X L.H Q.N)
    (h : ∀ f, S.mem f F ↔ S.mem f Q.N ∧ Slot_d (S := S) L.H f) : Atomic_d S Q.U F Q.N := by
  intro f m g n
  obtain ⟨l,a⟩ := (h _).mp m
  obtain ⟨k,b⟩ := (h _).mp n
  have zf := M.zf
  let H := L.H
  obtainₛ U, e0 := ⟪i ∈ H | ∃ u ∈ H, ∃ v ∈ H,
    link_sat_l(f,i,u) ∧ link_sat_l(g,i,v) ∧ u ∈ v⟫
  obtain ⟨A,m0,t0⟩ := r.1 _ l _ k
    ⟨U,(L.power _).mpr (fun _ s => ((e0 _).mp s).1),e0⟩
  obtainₛ V, e1 := ⟪i ∈ H | ∃ u ∈ H, ∃ v ∈ H,
    link_sat_l(f,i,u) ∧ link_sat_l(g,i,v) ∧ u = v⟫
  obtain ⟨B,m1,t1⟩ := r.2.1 _ l _ k
    ⟨V,(L.power _).mpr (fun _ s => ((e1 _).mp s).1),e1⟩
  obtainₛ W, e2 := ⟪i ∈ H | ∃ u ∈ H, ∃ v ∈ H,
    link_sat_l(f,i,u) ∧ link_sat_l(g,i,v) ∧ u ⊆ v⟫
  obtain ⟨C,m2,t2⟩ := r.2.2 _ l _ k
    ⟨W,(L.power _).mpr (fun _ s => ((e2 _).mp s).1),e2⟩
  refine ⟨A,m0,B,m1,C,m2,fun i s x p y q u v => ?_⟩
  exact ⟨atomic_test (rel := S.mem) a b t0 (Q.her s) (Q.her p) (Q.her q) u v,
    atomic_test (rel := Eq) a b t1 (Q.her s) (Q.her p) (Q.her q) u v,
    atomic_test (rel := S.MemberSubset) a b t2 (Q.her s) (Q.her p) (Q.her q) u v⟩

end Slice

end Measurables
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
