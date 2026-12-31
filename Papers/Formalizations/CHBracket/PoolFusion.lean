import Formalizations.CHBracket.PoolPath
import Formalizations.CHBracket.RelativeTables

/-!
# A countable list of requirements with an arbitrary initial protection

Refinements used along the sequence stay in a small set A. The fusion
can leave A. Its comparison at the initially requested level is only
with the starting condition.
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

variable {κ X Y A B R C Q : S.Domain}
namespace Pool
open Characteristics.Towers
variable {w D H V U L T W F G J E K O P N I₀ I₁ α β γ δ η ν ξ ζ
  f g h c d a b p q r s t u v x y z i j k l m n o : S.Domain}
local_alias "seq" => fun F i => S.IsSetFunction pairs F ∧ S.IsDomainOf pairs i F
local_alias "func" => S.IsSetFunctionFromTo pairs
local_alias "card" => S.CardinalLessOrEqual pairs
local_alias "Inf" => S.IsInfiniteCardinal pairs w X

set_predicate Le_d / le_m (w R q p) in S :=
  ⟪∃ k ∈ w, Triple_d(R,k,q,p)⟫

set_predicate All_d / all_m (J E p) in S :=
  ⟪∀ i ∈ E, rd_entry0_sat_l(i,p,J)⟫

set_predicate Move_d / move_m (R J e k n p q) in S :=
  ⟪Triple_d(R,n,q,p) ∧ Triple_d(R,k,q,p) ∧
    ∀ i, rd_entry0_sat_l(i,n,e) → rd_entry0_sat_l(i,q,J)⟫

structure Graded (I : kpair_convention_l.Interpretation S) (w Q R : S.Domain) : Prop where
  refl : ∀ n, S.mem n w → ∀ p, S.mem p Q → Triple_d (S := S) R n p p
  trans : ∀ n, S.mem n w → ∀ p q r, S.mem p Q → S.mem q Q → S.mem r Q →
    Triple_d (S := S) R n q p → Triple_d (S := S) R n r q → Triple_d (S := S) R n r p
  lower : ∀ n m, S.mem n m → S.mem m w → ∀ p q, S.mem p Q → S.mem q Q →
    Triple_d (S := S) R m q p → Triple_d (S := S) R n q p
  fuse : ∀ k, S.mem k w → ∀ F, S.IsSetFunctionFromTo I F w Q →
    (∀ n m p q, S.SuccessorOf m n → Rd_entry_d n p F → Rd_entry_d m q F →
      Triple_d (S := S) R n q p ∧ Triple_d (S := S) R k q p) →
    ∀ p, (∀ o, (∀ x, ¬ S.mem x o) → S.mem o w → Rd_entry_d o p F) →
      ∃ q, S.mem q Q ∧ Triple_d (S := S) R k q p ∧
        ∀ n x, Rd_entry_d n x F → Le_d (S := S) w R q x

def Down (w Q R J : S.Domain) :=
  ∀ i p q, S.mem p Q → S.mem q Q → Le_d (S := S) w R q p →
    Rd_entry_d i p J → Rd_entry_d i q J

def Dense (w A R J E : S.Domain) :=
  ∀ i, S.mem i E → ∀ p, S.mem p A → ∀ k, S.mem k w →
    ∃ q, S.mem q A ∧ Triple_d (S := S) R k q p ∧ Rd_entry_d i q J

include Z

theoremₛ moves (hw : S.IsOmega w) (g : Graded pairs w Q R) (s : S.MemberSubset A Q)
    (d : Dense w A R J E) {e} (f : S.IsSetInjectionFromTo pairs e E w)
    (h : S.mem k w) (l : S.mem n w) (b : S.mem p A) :
    ∃ q, S.mem q A ∧ Move_d (S := S) R J e k n p q := by
  by_cases v : ∃ i, Rd_entry_d i n e
  · obtain ⟨i,a⟩ := v
    have t := d i (f.1.input_mem_of_pairMember a) p b
    suffices ∃ q, S.mem q A ∧ Triple_d (S := S) R n q p ∧ Triple_d (S := S) R k q p ∧
        Rd_entry_d i q J by
      obtain ⟨q,r,u,v,z⟩ := this
      exact ⟨q,r,u,v,fun _ y => f.2 _ _ _ a y ▸ z⟩
    rcases (hw.isOrdinal kp).compare_eq_l Z.1 l h with rfl|u|u
    · obtain ⟨q,r,x,y⟩ := t _ l
      exact ⟨q,r,x,x,y⟩
    · obtain ⟨q,r,x,y⟩ := t _ h
      exact ⟨q,r,g.lower _ _ u h p q (s _ b) (s _ r) x,x,y⟩
    obtain ⟨q,r,x,y⟩ := t _ l
    exact ⟨q,r,x,g.lower _ _ u l p q (s _ b) (s _ r) x,y⟩
  exact ⟨p,b,g.refl _ l _ (s _ b),g.refl _ h _ (s _ b),fun i x => (v ⟨i,x⟩).elim⟩

theoremₛ transition_table (w A R J e k : S.Domain) :
    ∃ Y, ∀ n p q, Triple_d (S := S) Y n p q ↔
      S.mem n w ∧ S.mem p A ∧ S.mem q A ∧ Move_d (S := S) R J e k n p q := by
  obtain ⟨P,h⟩ := KP.kprod_exists_l kp w A
  obtain ⟨B,b⟩ := KP.kprod_exists_l kp P A
  obtainₛ Y, y := ⟪u ∈ B | ∃ x q, kpair0_sat_l(u,x,q) ∧
    ∃ n p, kpair0_sat_l(x,n,p) ∧ move_sat_l(R,J,e,k,n,p,q)⟫
  have t := cut_table kp (R := fun x q =>
    ∃ n p, KPair_d S x n p ∧ Move_d (S := S) R J e k n p q) b y
  refine ⟨Y,fun n p q => ⟨?_,?_⟩⟩
  · rintro ⟨x,c,a⟩
    obtain ⟨i,j,n',p',v,w'⟩ := (t.2 _ _).mp a
    obtain ⟨s,m,l,g,e'⟩ := (h _).mp i
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ c v
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ c e'
    exact ⟨m,g,j,w'⟩
  rintro ⟨m,i,j,d⟩
  obtain ⟨x,c⟩ := (kp_pair_l kp).total n p
  exact ⟨x,c,(t.2 _ _).mpr ⟨(h _).mpr ⟨n,m,p,i,c⟩,j,n,p,c,d⟩⟩


theoremₛ solve (hw : S.IsOmega w) (g : Graded pairs w Q R) (s : S.MemberSubset A Q)
    (down : Down w Q R J) (d : Dense w A R J E) (c : card E w)
    (b : S.mem p A) (h : S.mem k w) :
    ∃ q, S.mem q Q ∧ Triple_d (S := S) R k q p ∧ All_d (S := S) J E q := by
  obtain ⟨e,f⟩ := c
  obtain ⟨Y,y⟩ := transition_table Z w A R J e k
  obtain ⟨F,t,start,step⟩ := path Z hw b (R := Y) (by
    intro n hn r hr
    obtain ⟨q,m,u⟩ := moves Z hw g s d f h hn hr
    exact ⟨q,m,(y _ _ _).mpr ⟨hn,hr,m,u⟩⟩)
  have u : S.IsSetFunctionFromTo pairs F w Q := by
    refine ⟨t.1,t.2.1,fun n l => ?_⟩
    obtain ⟨x,a,v⟩ := t.2.2 _ l
    exact ⟨x,s _ a,v⟩
  obtain ⟨q,r,v,l⟩ := g.fuse _ h _ u (by
    intro n m a b j x z
    obtain ⟨_,_,_,k,o,_⟩ := (y _ _ _).mp (step _ _ _ _ j x z)
    exact ⟨k,o⟩) _ start
  refine ⟨q,r,v,fun i a => ?_⟩
  obtain ⟨n,m,j⟩ := f.1.2.2 _ a
  obtain ⟨z,nz,a'⟩ := hw.1.2 _ m
  obtain ⟨x,_,b'⟩ := u.2.2 n m
  obtain ⟨t',h',c'⟩ := u.2.2 _ a'
  exact down i t' q h' r (l _ _ c') (((y _ _ _).mp
    (step _ _ _ _ nz b' c')).2.2.2.2.2 _ j)

end Pool
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
