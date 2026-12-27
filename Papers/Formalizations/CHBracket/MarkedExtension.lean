import Formalizations.CHBracket.MarkedMaximal

/-!
# Adjoining a decision to a partial homomorphism

If accepting U at d is consistent at all stronger marks, close under
consequences of U and old decisions below d. Since d lives at the
current cut, this change is invariant under projection to that cut.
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

set_predicate Consequence_d / consequence_m (F e U V) in S :=
  ⟪∃ W, rd_entry0_sat_l(e,W,F) ∧ ∀ x ∈ W, x ∈ U → x ∈ V⟫

set_predicate Adjoin_d / adjoin_m (R C T N F i d U e V) in S :=
  ⟪rd_entry0_sat_l(e,V,F) ∨ (rd_entry0_sat_l(e,d,R) ∧ Open_d(C,T,V) ∧
    Early_d(C,T,N,i,V) ∧ Consequence_d(F,e,U,V))⟫

namespace Marking
variable {P Q : System S J} (m : Marking P Q)
variable {U V W A X F G H d e r : S.Domain}

abbrev Adds {P Q : System S J} (i F d U e V) :=
  Adjoin_d (S := S) P.R Q.B Q.R Q.L F i d U e V

theorem add_table (f : m.Accepts i F) (d U : S.Domain) :
    ∃ G, ∀ e, P.Has e → ∀ V, Rd_entry_d e V G ↔
      Adjoin_d (S := S) P.R Q.B Q.R Q.L F i d U e V := by
  have Z := P.zf
  let R := P.R
  let C := Q.B
  let T := Q.R
  let N := Q.L
  obtain ⟨X,t⟩ := rectangle P Q
  obtainₛ G, g := ⟪z ∈ X | ∃ e V, kpair_sat_l(z,e,V) ∧ adjoin_sat_l(R,C,T,N,F,i,d,U,e,V)⟫
  refine ⟨G,fun e k V => ⟨?_,?_⟩⟩
  · rintro ⟨z,p,h⟩
    obtain ⟨_,_,_,a,u⟩ := (g _).mp h
    obtain ⟨rfl,rfl⟩ := (kp_pair_l P.kp).injective p a
    exact u
  intro h
  obtain ⟨z,p⟩ := (kp_pair_l P.kp).total e V
  refine ⟨z,p,(g _).mpr ⟨(t _).mpr ⟨e,k,V,?_,p⟩,e,V,p,h⟩⟩
  exact h.elim (fun x => m.valid f k x) (fun x => x.2.1)

theorem consequence {P Q : System S J} (h : Adds (P := P) (Q := Q) i F d U e V) :
    Consequence_d (S := S) F e U V :=
  h.elim (fun t => ⟨V,t,fun _ x _ => x⟩) (fun t => t.2.2.2)

theorem join_decisions (f : m.Accepts i F) (k : P.Has e) {Y}
    (v : Adds (P := P) (Q := Q) i F d U e V)
    (w : Adds (P := P) (Q := Q) i F d U e W) (h : Inter_d (S := S) V W Y) :
    Adds (P := P) (Q := Q) i F d U e Y := by
  by_cases l : P.Le e d
  · have split {A} (x : Adds (P := P) (Q := Q) i F d U e A) : Q.Open A ∧ Q.Early i A :=
      x.elim (fun t => ⟨m.valid f k t,m.early f k t⟩) (fun t => ⟨t.2.1,t.2.2.1⟩)
    obtain ⟨a,b⟩ := split v
    obtain ⟨c,g⟩ := split w
    obtain ⟨D,o,p⟩ := Q.meet a c
    have eq := P.z.1.eq_of_same_members D Y (fun x => (p x).trans (h x).symm)
    obtain ⟨B,t,l'⟩ := consequence v
    obtain ⟨C,u,r'⟩ := consequence w
    obtain ⟨E,q,s⟩ := m.both f k t u
    refine .inr ⟨l,eq ▸ o,Q.meet_early b g h,E,q,fun x y z => ?_⟩
    exact (h _).mpr ⟨l' _ ((s _).mp y).1 z,r' _ ((s _).mp y).2 z⟩
  exact .inl (f.2.2 _ k _ _ _ (v.resolve_right fun t => l t.1)
    (w.resolve_right fun t => l t.1) h)

theorem add (f : m.Accepts i F) (l : P.Level i d) (o : Q.Open U) (u : Q.Early i U)
    (h : m.Feasible F d U) :
    ∃ G, m.Accepts i G ∧ Includes_d (S := S) P.B F G ∧ Rd_entry_d d U G := by
  obtain ⟨G,t⟩ := m.add_table f d U
  refine ⟨G,⟨fun a k => (t _ k _).mpr (.inl (m.all f k)),?_,?_⟩,
    fun _ k _ x => (t _ k _).mpr (.inl x),
    (t _ l.1 _).mpr (.inr ⟨P.refl l.1,o,u,Q.B,m.all f l.1,fun _ _ y => y⟩)⟩
  · intro e k V x
    rcases (t _ k _).mp x with y|⟨a,v,b,W,w,z⟩
    · exact ⟨m.valid f k y,m.early f k y,
        fun _ j r => (t _ j _).mpr (.inl (m.down f k y j r)),
        fun _ j r => (t _ j _).mpr (.inl (m.restrict f k y r)),fun _ _ g => m.possible f y g⟩
    refine ⟨v,b,?_,?_,?_⟩
    · intro r j re
      exact (t _ j _).mpr (.inr ⟨P.trans j k l.1 re a,v,b,W,m.down f k w j re,z⟩)
    · intro r j cut
      exact (t _ j _).mpr (.inr ⟨P.least cut l a,v,b,W,m.restrict f k w cut,z⟩)
    intro p _ g
    obtain ⟨q,mq,y,r⟩ := h e k a W w p g
    exact ⟨q,z _ y mq,r⟩
  intro e k V W X a b g
  exact (t _ k _).mpr (m.join_decisions f k ((t _ k _).mp a) ((t _ k _).mp b) g)

theorem decide (f : m.MaximalAt i F) (l : P.Level i d) (o : Q.Open U) (u : Q.Early i U)
    (h : m.Feasible F d U) : Rd_entry_d d U F := by
  obtain ⟨G,g,t,r⟩ := m.add f.1 l o u h
  exact f.2 G g t _ l.1 _ r

end Marking
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
