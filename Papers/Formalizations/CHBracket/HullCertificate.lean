import Formalizations.CHBracket.HullBoolean
import Formalizations.CHBracket.HullAtomic

/-!
# Realizing both schemes in a single small transitive model

Choice in the ambient model bounds a set of witnesses by the size of
the domain. Closure of the hereditary layer puts that set back in the
layer. The resulting certificate handles every separating and collecting
predicate in the selected family.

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

set_predicate Collect_d / hullCollect_m (H P A B) in S :=
  ⟪B ∈ H ∧ ∀ x ∈ A, ∃ y ∈ B, link_sat_l(P,y,x)⟫

def Collects (S : Structure.{1}) (X H N : S.Domain) :=
  Request X (Collect_d (S := S) H) N

namespace Layer
variable {M : Scale (S := S) κ} (L : Layer M)
local notation "I" => pairing M.zfc
local notation "size" => S.CardinalLessOrEqual I
local notation "short" => SmallSet_d I κ
include L

theorem pick (a : S.mem A L.H) (h : ∀ x, S.mem x A → ∃ y, S.mem y L.H ∧ Link_d S P y x) :
    ∃ B, S.mem B L.X ∧ Collect_d (S := S) L.H P A B := by
  let ρ := (⟨Fin.elim0,fun _ => P⟩ : Env S 0).push P
  let φ : BinarySchema 1 := {code := closedₛ link_m (.bound 2) .newest (.bound 1)}
  have read x y : φ.denote ρ x y ↔ Link_d S P y x :=
    readₛ link_sat_l S M.zfc.1 ((ρ.push x).push y) (.bound 2) .newest (.bound 1)
  obtain ⟨B,b,d,_,t⟩ := Pool.choose_small M.zfc M.ord (L.bound _ a) φ ρ _ read h
  exact ⟨B,(L.power _).mpr b,L.close _ b d,t⟩

theorem collects : Enforce M L.X (Request L.X (Collect_d (S := S) L.H)) := by
  have zf := M.zf
  let H := L.H
  apply request_of_table M
  intro B
  obtainₛ T, e := ⟪t ∈ B | ∃ p z, kpair0_sat_l(t,p,z) ∧
    ∃ x y, kpair0_sat_l(p,x,y) ∧ hullCollect_sat_l(H,x,y,z)⟫
  exact ⟨T,e⟩

end Layer

def Rules (S : Structure.{1}) (X H N : S.Domain) :=
  Orders S X H N ∧ FixedRequests S X H N ∧ SlotRules S X H N ∧ AtomicRules S X H N ∧
    BooleanRules S X H N ∧ Collects S X H N

theorem Layer.rules {M : Scale (S := S) κ} (L : Layer M) :
    Enforce M L.X (Rules S L.X L.H) :=
  L.orders.both ((L.joins.both L.choices).both (L.slot_rules.both
    (L.atomic_rules.both (L.boolean_rules.both L.collects))))

namespace Slice
variable {M : Scale (S := S) κ} {L : Layer M} (Q : Slice L)
local notation "I" => pairing M.zfc
local notation "size" => S.CardinalLessOrEqual I
local notation "short" => SmallSet_d I κ
include Q

theorem instances (r : BooleanRules S L.X L.H Q.N) (d : Collects S L.X L.H Q.N) :
    Instances_d S Q.U Q.N := by
  refine ⟨fun _ b _ a => Q.separate r a b,?_⟩
  intro P b A a h
  have c x (m : S.mem x A) : ∃ y, S.mem y L.H ∧ Link_d S P y x := by
    obtain ⟨y,t,e⟩ := h _ m
    exact ⟨y,Q.her t,e⟩
  obtain ⟨B,k,s,t⟩ := d _ b _ (Q.param a) (L.pick (Q.her a) c)
  exact ⟨B,(Q.read _).mpr ⟨k,s⟩,t⟩

theorem source (r : Rules S L.X L.H Q.N) : Source_d S Q.U κ := by
  obtain ⟨o,f,v,a,b,d⟩ := r
  refine ⟨⟨Q.live f,?_,?_⟩,Q.orders o,Q.same_size,Q.contains,Q.short_sequences⟩
  · intro x m y n
    obtain ⟨p,t⟩ := (pairing M.zfc).total x y
    exact ⟨p,Q.paired m n t,t⟩
  obtain ⟨F,t,h⟩ := Q.slots v
  exact ⟨F,Q.N,h,Q.atomic a t,Q.operations b,Q.instances b d⟩

end Slice

end Measurables
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
