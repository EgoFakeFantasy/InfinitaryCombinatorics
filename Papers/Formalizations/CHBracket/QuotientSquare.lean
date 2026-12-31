import Formalizations.CHBracket.RelativeTables
import Formalizations.CHBracket.OrdinalLaws

/-!
# The independent product as an internal poset

A condition is an ordered pair, with no constraint on the two
root restrictions beyond membership in the generic.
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

namespace Independent
variable {Q R B V X Y H a b c p q r s x y u v : S.Domain}

set_predicate Factors_d / factors_m (R p q) in S :=
  ⟪∃ a b x y, kpair0_sat_l(p,a,b) ∧ kpair0_sat_l(q,x,y) ∧
    rd_entry0_sat_l(a,x,R) ∧ rd_entry0_sat_l(b,y,R)⟫

structure Square (Q R B V : S.Domain) : Prop where
  factors : Poset_d (S := S) Q R
  pairs : ∀ p, S.mem p B ↔ ∃ a, S.mem a Q ∧ ∃ b, S.mem b Q ∧ KPair_d S p a b
  order : Table B B V (Factors_d (S := S) R)

include Z in
theoremₛ square (o : Poset_d (S := S) Q R) : ∃ B V, Square (S := S) Q R B V := by
  obtain ⟨B,m⟩ := KP.kprod_exists_l kp Q Q
  obtain ⟨Y,n⟩ := KP.kprod_exists_l kp B B
  obtainₛ V, h := ⟪z ∈ Y | ∃ p q, kpair_sat_l(z,p,q) ∧ factors_sat_l(R,p,q)⟫
  exact ⟨B,V,o,m,cut_table kp n h⟩

namespace Square
variable (t : Square (S := S) Q R B V)
include t

theorem parts (k : S.mem p B) (l : KPair_d S p a b) : S.mem a Q ∧ S.mem b Q := by
  obtain ⟨_,m,_,n,e⟩ := (t.pairs _).mp k
  obtain ⟨rfl,rfl⟩ := kpair_injective_l S e l
  exact ⟨m,n⟩

theorem le (i : S.mem p B) (j : S.mem q B) (k : KPair_d S p a b) (l : KPair_d S q x y) :
    Rd_entry_d p q V ↔ Rd_entry_d a x R ∧ Rd_entry_d b y R := by
  refine (t.order.2 _ _).trans ⟨?_,fun h => ⟨i,j,a,b,x,y,k,l,h⟩⟩
  rintro ⟨_,_,_,_,_,_,g,h,s⟩
  obtain ⟨rfl,rfl⟩ := kpair_injective_l S g k
  obtain ⟨rfl,rfl⟩ := kpair_injective_l S h l
  exact s

include Z in
theorem poset : Poset_d (S := S) B V := by
  refine ⟨?_,?_,?_⟩
  · intro p i
    obtain ⟨_,a,_,b,e⟩ := (t.pairs _).mp i
    exact (t.le i i e e).mpr ⟨t.factors.1 _ a,t.factors.1 _ b⟩
  · intro p i q j r k u v
    obtain ⟨_,a,_,b,e⟩ := (t.pairs _).mp i
    obtain ⟨_,c,_,d,f⟩ := (t.pairs _).mp j
    obtain ⟨_,x,_,y,g⟩ := (t.pairs _).mp k
    obtain ⟨l,m⟩ := (t.le i j e f).mp u
    obtain ⟨n,o⟩ := (t.le j k f g).mp v
    exact (t.le i k e g).mpr ⟨t.factors.2.1 _ a _ c _ x l n,t.factors.2.1 _ b _ d _ y m o⟩
  intro p i q j u v
  obtain ⟨_,a,_,b,e⟩ := (t.pairs _).mp i
  obtain ⟨_,c,_,d,f⟩ := (t.pairs _).mp j
  obtain ⟨l,m⟩ := (t.le i j e f).mp u
  obtain ⟨n,o⟩ := (t.le j i f e).mp v
  obtain rfl := t.factors.2.2 _ a _ c l n
  obtain rfl := t.factors.2.2 _ b _ d m o
  exact kpair_unique_l S Z.1 e f

end Square
end Independent
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
