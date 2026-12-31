import Formalizations.CHBracket.CohenHits
import Formalizations.CHBracket.RelativeTables

/-!
# Decoding a symmetric coloring

Read a word on the increasing orientation of an edge. Use zero when
the family shows no word, in particular on the diagonal. Agreement
of the partial functions ensures uniqueness.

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

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable {κ X Y A B R C Q : S.Domain}
namespace Cohen
open Object CountableModels.SetForcing
open InfinitaryCombinatorics.Forcing.Boolean (FirstUncountable_d NextCard_d)
open YesMetaZFC.SetTheory.Pmax.Prep
variable {w k c J o l b p q r s t u v x y z i j n m a d P F G H U W I D L T E Y₀ X₀ : S.Domain}


set_predicate Show_d / showWord_m (G o l i j n) in S :=
  ⟪∃ a, ((i ∈ j ∧ kpair0_sat_l(a,i,j)) ∨ (j ∈ i ∧ kpair0_sat_l(a,j,i))) ∧
    ∃ p ∈ G, Word_d(o,l,p,a,n)⟫

set_predicate Color_d / colorWord_m (G o l w i j n) in S :=
  ⟪Show_d(G,o,l,i,j,n) ∨ (Formula.satisfies_extensionalEq_iff_eq(n,o) ∧
    ¬ ∃ m ∈ w, Show_d(G,o,l,i,j,m))⟫

theorem Show_d.flip (h : Show_d (S := S) G o l i j n) : Show_d (S := S) G o l j i n := by
  obtain ⟨a,r,t⟩ := h
  exact ⟨a,r.symm,t⟩

theorem Color_d.flip (h : Color_d (S := S) G o l w i j n) : Color_d (S := S) G o l w j i n := by
  rcases h with h | ⟨r,t⟩
  · exact .inl (Show_d.flip h)
  exact .inr ⟨r,fun ⟨m,u,d⟩ => t ⟨m,u,Show_d.flip d⟩⟩

theorem total (ho : S.mem o w) (G l i j : S.Domain) :
    ∃ n, S.mem n w ∧ Color_d (S := S) G o l w i j n := by
  by_cases h : ∃ n, S.mem n w ∧ Show_d (S := S) G o l i j n
  · obtain ⟨n,u,r⟩ := h
    exact ⟨n,u,.inl r⟩
  exact ⟨o,ho,.inr ⟨rfl,h⟩⟩

include Z in
theorem digit_unique (e : Agree_d (pairing Z) p q)
    (a₁ : Digit_d (S := S) p a m y) (a₂ : Digit_d (S := S) q a m z) : y = z := by
  obtain ⟨x,r,h⟩ := a₁
  obtain ⟨u,s,k⟩ := a₂
  obtain rfl := kpair_unique_l S Z.1 r s
  exact e x y z h k

include Z in
theorem unique (hw : S.IsOmega w) (ne : o ≠ l)
    (agree : ∀ p, S.mem p G → ∀ q, S.mem q G → Agree_d (pairing Z) p q)
    (oi : S.IsOrdinal i) (hn : S.mem n w) (hm : S.mem m w)
    (x : Color_d (S := S) G o l w i j n) (y : Color_d (S := S) G o l w i j m) : n = m := by
  rcases x with x | ⟨rfl,x⟩ <;> rcases y with y | ⟨rfl,y⟩
  · obtain ⟨a,h,p,hp,r⟩ := x
    obtain ⟨b,t,q,hq,s⟩ := y
    have k₀ := ZF.modelsKP (ZFC.models_zf_l Z)
    have e : a = b := by
      rcases h with ⟨u,d⟩ | ⟨u,d⟩ <;> rcases t with ⟨v,f⟩ | ⟨v,f⟩
      · exact kpair_unique_l S Z.1 d f
      · exact (KP.mem_irrefl_d k₀ i (oi.transitive _ v _ u)).elim
      · exact (KP.mem_irrefl_d k₀ i (oi.transitive _ u _ v)).elim
      exact kpair_unique_l S Z.1 d f
    subst b
    rcases KP.ordinal_trichotomy_l k₀ (hw.members_areOrdinals k₀ _ hn)
        (hw.members_areOrdinals k₀ _ hm) with e | h | h
    · exact e
    · exact (ne (digit_unique Z (agree q hq p hp) (s.2 _ h) r.1)).elim
    exact (ne (digit_unique Z (agree p hp q hq) (r.2 _ h) s.1)).elim
  · exact (y ⟨_,hn,x⟩).elim
  · exact (x ⟨_,hm,y⟩).elim
  rfl

include Z in
theoremₛ read_table (G o l w c : S.Domain) :
    ∃ R, ∀ i, S.mem i c → ∀ j, S.mem j c → ∀ n, S.mem n w →
      (Edge_d pairs R i j n ↔ Color_d (S := S) G o l w i j n) := by
  obtain ⟨J,h⟩ := KP.kprod_exists_l kp c c
  obtain ⟨P,t⟩ := KP.kprod_exists_l kp J w
  obtainₛ R, r := ⟪v ∈ P | ∃ a n, kpair0_sat_l(v,a,n) ∧
    ∃ i j, kpair0_sat_l(a,i,j) ∧ colorWord_sat_l(G,o,l,w,i,j,n)⟫
  have table := cut_table kp (A := J) (B := w) (P := P) t r
  refine ⟨R,fun i hi j hj n hn => ?_⟩
  constructor
  · rintro ⟨a,key,x⟩
    obtain ⟨_,_,i',j',k',v⟩ := (table.2 a n).mp x
    obtain ⟨rfl,rfl⟩ := kpair_injective_l S key k'
    exact v
  intro v
  obtain ⟨a,key⟩ := (pairs).total i j
  exact ⟨a,key,(table.2 _ _).mpr ⟨(h _).mpr ⟨i,hi,j,hj,key⟩,hn,i,j,key,v⟩⟩

include Z in
theorem paint (hw : S.IsOmega w) (oc : S.IsOrdinal c) (ho : S.mem o w) (ne : o ≠ l)
    (agree : ∀ p, S.mem p G → ∀ q, S.mem q G → Agree_d (pairing Z) p q) :
    ∃ R, Paint_d (pairing Z) w c R ∧ ∀ i, S.mem i c → ∀ j, S.mem j c → ∀ n, S.mem n w →
      Show_d (S := S) G o l i j n → Edge_d (pairing Z) R i j n := by
  obtain ⟨R,t⟩ := read_table Z G o l w c
  refine ⟨R,fun i hi j hj => ?_,fun i hi j hj n hn h => (t i hi j hj n hn).mpr (.inl h)⟩
  obtain ⟨n,u,h⟩ := total ho G l i j
  exact ⟨⟨n,u,(t i hi j hj n u).mpr h⟩,
    fun m hm r => (t j hj i hi m hm).mpr (Color_d.flip ((t i hi j hj m hm).mp r)),
    fun a m b v x y => unique Z hw ne agree (oc.mem hi) m v
      ((t i hi j hj a m).mp x) ((t i hi j hj b v).mp y)⟩

end Cohen
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
