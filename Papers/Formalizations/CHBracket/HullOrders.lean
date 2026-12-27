import Formalizations.CHBracket.HullPairs

/-!
# Well-orders in the transitive part

The size of a hereditary set is represented by an ordinal at most κ.
A match and its ordinal are placed in the transitive part together.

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
  a b c d e f g h i j k m n p q r s t u v x y z η μ χ δ ν α β γ : S.Domain}

namespace Layer
variable {M : Scale (S := S) κ} (L : Layer M)
local notation "I" => pairing M.zfc
local notation "size" => S.CardinalLessOrEqual I
local notation "short" => SmallSet_d I κ
include L

theorem paired (a : S.mem x L.H) (b : S.mem y L.H) (t : KPair_d S p x y) : S.mem p L.H :=
  M.kpair_in (fun _ => L.small_sets) a b t

theorem graph (a : S.mem A L.H) (b : S.MemberSubset B L.H)
    (f : Fn0_d A B F) : S.mem F L.H := by
  apply L.close _ _ (le_comp M.zf (M.graph_bound f) (L.bound _ a))
  intro p m
  obtain ⟨x,u,y,v,t⟩ := f.1 _ m
  exact L.paired (L.tr _ a _ u) (b _ v) t

theorem order (a : S.mem A L.H) :
    ∃ i, S.mem i L.H ∧ Ord_d S i ∧ ∃ f, S.mem f L.H ∧ Match_d S i A f := by
  obtain ⟨i,h,f,⟨u,b⟩,t⟩ := ZFC.cardinal_rep_l I M.zfc A
  have l : size i κ := le_comp M.zf ⟨f,u,b⟩ (L.bound _ a)
  have m : S.mem i L.H := by
    rcases KP.ordinal_trichotomy_l M.kp h.1 M.ord with rfl|c|c
    · exact L.contains
    · exact L.low _ c
    exact (h.2 _ c (ZF.equinumerous_of_cardinalLessOrEqual M.zf I
      (ZF.exists_inclusionInjection M.zf I (h.1.transitive _ c)) l)).elim
  refine ⟨i,m,⟨h.1.transitive,fun _ y => (h.1.mem y).transitive⟩,f,
    L.graph m (L.tr _ a) (fn0_of_function_l M.kp u),?_,?_⟩
  · intro x p
    obtain ⟨y,j,d⟩ := u.2.2 _ p
    exact ⟨_,j,link.mpr d,fun _ _ e => u.1.2 _ _ _ d (link.mp e)⟩
  intro x p
  obtain ⟨y,j,d⟩ := t _ p
  exact ⟨_,j,link.mpr d,fun _ _ e => b _ _ _ d (link.mp e)⟩

end Layer

set_predicate Ordering_d / hullOrdering_m (H x t) in S :=
  ⟪t ∈ H ∧ ∃ a f, kpair0_sat_l(t,a,f) ∧ ord_sat_l(a) ∧ match_sat_l(a,x,f)⟫

def Orders (S : Structure.{1}) (X H N : S.Domain) :=
  Request X (fun x _ => Ordering_d (S := S) H x) N

namespace Layer
variable {M : Scale (S := S) κ} (L : Layer M)

theorem orders : Enforce M L.X (Orders S L.X L.H) := by
  have zf := M.zf
  let H := L.H
  apply request_of_table M
  intro B
  obtainₛ T, e := ⟪t ∈ B | ∃ p z, kpair0_sat_l(t,p,z) ∧
    ∃ x y, kpair0_sat_l(p,x,y) ∧ hullOrdering_sat_l(H,x,z)⟫
  exact ⟨T,e⟩

end Layer

theorem Slice.orders {M : Scale (S := S) κ} {L : Layer M} (Q : Slice L)
    (o : Orders S L.X L.H Q.N) : Orders_d S Q.U := by
  intro x u
  obtain ⟨i,m,h,f,d,t⟩ := L.order (Q.her u)
  obtain ⟨p,k⟩ := (pairing M.zfc).total i f
  have b := L.paired m d k
  obtain ⟨y,v,j,a,g,e,r,l⟩ := o _ (Q.param u) _ (Q.param u)
    ⟨p,L.inside _ b,b,i,f,k,h,t⟩
  have w := (Q.read _).mpr ⟨v,j⟩
  obtain ⟨s,q,_,c,n⟩ := e
  have qh := Q.tr _ w _ ((n _).mpr (.inr rfl))
  exact ⟨a,Q.tr _ qh _ ((c _).mpr (.inl rfl)),r,g,Q.tr _ qh _ ((c _).mpr (.inr rfl)),l⟩

end Measurables
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
