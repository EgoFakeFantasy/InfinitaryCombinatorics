import Formalizations.CHBracket.MarkedBoolean

/-!
# Partial sequences of decisions along the cuts

The order on the allowed indices may have gaps. The recording graph
is closed under predecessors in that order. Every recorded table
extends every earlier table on the whole source poset.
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

set_predicate Full_d / full_m (B R L C T N H i F) in S :=
  ⟪Accept_d(B,R,L,C,T,N,H,i,F) ∧
    ∀ G, Accept_d(B,R,L,C,T,N,H,i,G) → Includes_d(B,F,G) → Includes_d(B,G,F)⟫

set_predicate History_d / history_m (J B R L C T N H E) in S :=
  ⟪∀ i ∈ J, ∀ F, rd_entry0_sat_l(i,F,E) →
    Full_d(B,R,L,C,T,N,H,i,F) ∧
    (∀ G, rd_entry0_sat_l(i,G,E) → Formula.satisfies_extensionalEq_iff_eq(F,G)) ∧
    (∀ j ∈ J, j ∈ i → ∃ G, rd_entry0_sat_l(j,G,E) ∧ Includes_d(B,G,F))⟫

set_predicate Prior_d / prior_m (J C E i d U) in S :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(U,C) ∨
    ∃ j ∈ J, j ∈ i ∧ ∃ F, rd_entry0_sat_l(j,F,E) ∧ rd_entry0_sat_l(d,U,F)⟫

namespace Marking
variable {P Q : System S J} (m : Marking P Q)
variable {U V W A X F G H d e r E : S.Domain}

abbrev History (E) := History_d (S := S) J P.B P.R P.L Q.B Q.R Q.L m.H E

theorem full (t : m.History E) (k : S.mem i J) (u : Rd_entry_d i F E) : m.MaximalAt i F :=
  (t i k _ u).1

theorem earlier (t : m.History E) (k : S.mem i J) (l : S.mem j J) (e' : S.mem i j)
    (u : Rd_entry_d i F E) (v : Rd_entry_d j G E) : Includes_d (S := S) P.B F G := by
  obtain ⟨B,w,g⟩ := (t _ l _ v).2.2 i k e'
  exact (t _ k _ w).2.1 _ u ▸ g

theorem union_history (c : Chain S A) (s : ∀ H, S.mem H A → m.History H)
    (g : S.IsUnionOf E A) : m.History E := by
  intro i k F u
  obtain ⟨G,h,q⟩ := (union_read g).mp u
  obtain ⟨f,y,r⟩ := s G h _ k _ q
  refine ⟨f,?_,fun j l a => ?_⟩
  · intro V v
    obtain ⟨H,p,t⟩ := (union_read g).mp v
    exact (c _ h _ p).elim (fun e => (s H p _ k _ (subset e q)).2.1 _ t)
      (fun e => y _ (subset e t))
  obtain ⟨V,p,t⟩ := r j l a
  exact ⟨V,(union_read g).mpr ⟨G,h,p⟩,t⟩

theorem maximal_history (Y : S.Domain) :
    ∃ E, S.MemberSubset E Y ∧ m.History E ∧ ∀ G, S.MemberSubset G Y → m.History G →
      S.MemberSubset E G → S.MemberSubset G E := by
  have Z := P.zf
  let B := P.B
  let R := P.R
  let L := P.L
  let C := Q.B
  let T := Q.R
  let N := Q.L
  let H := m.H
  obtain ⟨A,a⟩ := ZF.exists_powerSet Z Y
  obtainₛ X, x := ⟪E ∈ A | history_sat_l(J,B,R,L,C,T,N,H,E)⟫
  obtain ⟨E,h,t⟩ := maximal P.z X (by
    intro D s c
    obtain ⟨G,g⟩ := KP.exists_union P.kp D
    have hist := m.union_history c (fun _ l => ((x _).mp (s _ l)).2) g
    refine ⟨G,(x _).mpr ⟨(a _).mpr ?_,hist⟩,fun _ k _ p => (g _).mpr ⟨_,k,p⟩⟩
    intro z k
    obtain ⟨U,l,p⟩ := (g _).mp k
    exact (a _).mp ((x _).mp (s _ l)).1 _ p)
  exact ⟨E,(a _).mp ((x _).mp h).1,((x _).mp h).2,
    fun G u v => t _ ((x _).mpr ⟨(a _).mpr u,v⟩)⟩

theorem persists (t : m.History E) (v : S.mem i J) (k : S.mem j J)
    (l : S.mem j i) (g : Rd_entry_d j F E) : m.Accepts i F := by
  have f := (m.full t k g).1
  refine ⟨f.1,?_,f.2.2⟩
  intro d h U u
  obtain ⟨o,e',b,_,x⟩ := f.2.1 _ h _ u
  refine ⟨o,Q.early_mono k v (.inr l) o e',b,?_,x⟩
  intro a n p
  obtain ⟨r,y⟩ := P.cut k n
  have w := m.restrict f h u (P.compose k v (.inr l) h p y)
  exact m.down f y.1 w n (P.weaker y)

end Marking
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
