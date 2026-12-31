import Formalizations.CHBracket.PoolSchedule
import Formalizations.CHBracket.PoolSmall

/-!
# Projections of an internal sequence of pairs

The first projection records the vertices already chosen. The second
projection is the sequence of small pools, before taking their union.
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

def Parts (κ Q F : S.Domain) :=
  ∀ ν z, Rd_entry_d ν z F → ∃ x B, KPair_d S z x B ∧ S.mem x κ ∧ S.MemberSubset B Q

include Z

theoremₛ vertices (s : seq F η) (h : Parts κ Q F) :
    ∃ y, func y η κ ∧ ∀ ν x, Rd_entry_d ν x y ↔
      ∃ z B, Rd_entry_d ν z F ∧ KPair_d S z x B := by
  obtainₛ y, fn, e := ⟪ν ∈ η ↦ x ∈ κ | ∃ z B, rd_entry0_sat_l(ν,z,F) ∧ kpair0_sat_l(z,x,B)⟫
    using pairs
  case total =>
    intro ν n
    obtain ⟨z,a⟩ := (s.2 _).mp n
    obtain ⟨x,B,r,_⟩ := h _ _ a
    exact ⟨x,z,B,a,r⟩
  case bound =>
    rintro ν x _ ⟨z,B,a,r⟩
    obtain ⟨i,C,v,t,_⟩ := h _ _ a
    exact (kpair_injective_l _ v r).1 ▸ t
  case unique =>
    rintro ν _ x y ⟨u,B,a,r⟩ ⟨v,C,b,t⟩
    obtain rfl := s.1.2 _ _ _ a b
    exact (kpair_injective_l _ r t).1
  refine ⟨y,fn,fun ν x => (e _ _).trans ⟨And.right,fun a => ⟨?_,a⟩⟩⟩
  obtain ⟨z,B,g,_⟩ := a
  exact (s.2 _).mpr ⟨_,g⟩

theoremₛ earlier (hw : S.IsOmega w) (s : seq F η) (h : Parts κ Q F) (c : card η w) :
    ∃ E, S.MemberSubset E κ ∧ card E w ∧ ∀ x, S.mem x E ↔
      ∃ ν z B, Rd_entry_d ν z F ∧ KPair_d S z x B := by
  obtain ⟨y,u,t⟩ := vertices Z s h
  obtain ⟨E,e,l,r⟩ := range_small Z (hw.isOrdinal kp) c u
  exact ⟨E,e,l,fun x => (r _).trans (exists_congr fun ν => t ν x)⟩

theoremₛ pools (s : seq F η) (h : Parts κ Q F) (pw : S.IsPowerSetOf T Q) :
    ∃ G, func G η T ∧ ∀ ν B, Rd_entry_d ν B G ↔
      ∃ z x, Rd_entry_d ν z F ∧ KPair_d S z x B := by
  obtainₛ G, fn, e := ⟪ν ∈ η ↦ B ∈ T | ∃ z x, rd_entry0_sat_l(ν,z,F) ∧ kpair0_sat_l(z,x,B)⟫
    using pairs
  case total =>
    intro ν n
    obtain ⟨z,a⟩ := (s.2 _).mp n
    obtain ⟨x,B,r,_⟩ := h _ _ a
    exact ⟨B,z,x,a,r⟩
  case bound =>
    rintro ν B _ ⟨z,x,a,r⟩
    obtain ⟨i,C,v,_,t⟩ := h _ _ a
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ v r
    exact (pw _).mpr t
  case unique =>
    rintro ν _ B C ⟨u,x,a,r⟩ ⟨v,y,b,t⟩
    obtain rfl := s.1.2 _ _ _ a b
    exact (kpair_injective_l _ r t).2
  refine ⟨G,fn,fun ν B => (e _ _).trans ⟨And.right,fun a => ⟨?_,a⟩⟩⟩
  obtain ⟨z,x,g,_⟩ := a
  exact (s.2 _).mpr ⟨_,g⟩

theoremₛ past (hw : S.IsOmega w) (inf : Inf) (s : seq F η) (h : Parts κ Q F)
    (c : card η w) (m : S.MemberSubset A Q) (sz : card A X)
    (small : ∀ ν z x B, Rd_entry_d ν z F → KPair_d S z x B → card B X) :
    ∃ U, S.MemberSubset U Q ∧ card U X ∧ ∀ p, S.mem p U ↔ S.mem p A ∨
      ∃ ν z x B, Rd_entry_d ν z F ∧ KPair_d S z x B ∧ S.mem p B := by
  obtain ⟨T,pw⟩ := ZF.exists_powerSet zf Q
  obtain ⟨G,l,t⟩ := pools Z s h pw
  obtain ⟨Y,b,v,r⟩ := range_small Z inf.1.1 (le_comp zf c inf.2) l
  obtain ⟨W,u⟩ := KP.exists_union kp Y
  have sw := ZFC.infinite_union_l pairs Z hw inf v u (by
    intro B j
    obtain ⟨ν,f⟩ := (r _).mp j
    obtain ⟨z,x,a,d⟩ := (t _ _).mp f
    exact small ν z x B a d)
  obtain ⟨U,k⟩ := KP.exists_unionOfTwo kp A W
  refine ⟨U,?_,ZF.infinite_union_two_l pairs zf hw inf sz sw k,fun p =>
    (k _).trans (or_congr_right' (fun _ => (u _).trans ⟨?_,?_⟩))⟩
  · intro p e
    rcases (k _).mp e with q|q
    · exact m _ q
    obtain ⟨B,j,a⟩ := (u _).mp q
    exact (pw _).mp (b _ j) _ a
  · rintro ⟨B,j,a⟩
    obtain ⟨ν,f⟩ := (r _).mp j
    obtain ⟨z,x,n,d⟩ := (t _ _).mp f
    exact ⟨ν,z,x,B,n,d,a⟩
  rintro ⟨ν,z,x,B,n,d,a⟩
  exact ⟨B,(r _).mpr ⟨ν,(t _ _).mpr ⟨z,x,n,d⟩⟩,a⟩

end Pool
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
