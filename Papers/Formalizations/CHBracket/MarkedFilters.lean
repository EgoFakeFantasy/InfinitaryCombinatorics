import Formalizations.CHBracket.CutRegular

/-!
# Partial Boolean decisions below marked conditions

A pair (d,U) records acceptance of the regular open U at d. At a fixed
cut both sides must already be determined at the cut. The finite
consistency test is a point of U extending the mark of d.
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

set_predicate Accept_d / accept_m (B R L C T N H i F) in S :=
  ⟪(∀ d ∈ B, rd_entry0_sat_l(d,C,F)) ∧
    (∀ d ∈ B, ∀ U, rd_entry0_sat_l(d,U,F) →
      Open_d(C,T,U) ∧ Early_d(C,T,N,i,U) ∧
      (∀ e ∈ B, rd_entry0_sat_l(e,d,R) → rd_entry0_sat_l(e,U,F)) ∧
      (∀ e ∈ B, Project_d(B,R,L,i,d,e) → rd_entry0_sat_l(e,U,F)) ∧
        ∀ p ∈ C, rd_entry0_sat_l(d,p,H) → ∃ x ∈ U, rd_entry0_sat_l(x,p,T)) ∧
    ∀ d ∈ B, ∀ U V W, rd_entry0_sat_l(d,U,F) → rd_entry0_sat_l(d,V,F) →
      Inter_d(U,V,W) → rd_entry0_sat_l(d,W,F)⟫

namespace Marking
variable {P Q : System S J} (m : Marking P Q)
variable {U V W A X F G H d e r : S.Domain}

abbrev Accepts (i F) :=
  Accept_d (S := S) P.B P.R P.L Q.B Q.R Q.L m.H i F
def Rectangle (P Q : System S J) (X) :=
  ∀ z, S.mem z X ↔ ∃ d, P.Has d ∧ ∃ U, Q.Open U ∧ KPair_d S z d U

def Feasible (F d U) :=
  ∀ e, P.Has e → P.Le e d → ∀ V, Rd_entry_d e V F →
    ∀ p, m.Maps e p → ∃ x, S.mem x U ∧ S.mem x V ∧ Q.Le x p

def MaximalAt (i F) :=
  m.Accepts i F ∧ ∀ G, m.Accepts i G →
    (∀ d, P.Has d → ∀ U, Rd_entry_d d U F → Rd_entry_d d U G) →
    ∀ d, P.Has d → ∀ U, Rd_entry_d d U G → Rd_entry_d d U F

theorem rectangle (P Q : System S J) : ∃ X, Rectangle P Q X := by
  obtain ⟨K,h⟩ := Q.algebra
  obtain ⟨X,t⟩ := KP.kprod_exists_l P.kp P.B K
  refine ⟨X,fun z => (t z).trans ?_⟩
  exact exists_congr fun d => and_congr_right fun _ =>
    exists_congr fun U => and_congr (h U) Iff.rfl

theorem all (f : m.Accepts i F) (h : P.Has d) : Rd_entry_d d Q.B F := f.1 _ h
theorem valid (f : m.Accepts i F) (h : P.Has d) (t : Rd_entry_d d U F) : Q.Open U :=
  (f.2.1 _ h _ t).1
theorem early (f : m.Accepts i F) (h : P.Has d) (t : Rd_entry_d d U F) : Q.Early i U :=
  (f.2.1 _ h _ t).2.1
theorem down (f : m.Accepts i F) (h : P.Has d) (t : Rd_entry_d d U F) (k : P.Has e)
    (l : P.Le e d) : Rd_entry_d e U F :=
  (f.2.1 _ h _ t).2.2.1 _ k l
theorem restrict (f : m.Accepts i F) (h : P.Has d) (t : Rd_entry_d d U F)
    (g : P.Cut i d e) : Rd_entry_d e U F :=
  (f.2.1 _ h _ t).2.2.2.1 _ g.1 g
theorem possible (f : m.Accepts i F) (t : Rd_entry_d d U F) (g : m.Maps d p) :
    ∃ x, S.mem x U ∧ Q.Le x p :=
  (f.2.1 _ (m.domain g) _ t).2.2.2.2 _ (m.range g) g

theorem both (f : m.Accepts i F) (h : P.Has d) (u : Rd_entry_d d U F) (v : Rd_entry_d d V F) :
    ∃ W, Rd_entry_d d W F ∧ Inter_d (S := S) U V W := by
  obtain ⟨W,_,w⟩ := Q.meet (m.valid f h u) (m.valid f h v)
  exact ⟨W,f.2.2 d h U V W u v w,w⟩

theorem together (f : m.Accepts i F) (g : m.Maps d p)
    (u : Rd_entry_d d U F) (v : Rd_entry_d d V F) :
    ∃ x, S.mem x U ∧ S.mem x V ∧ Q.Le x p := by
  obtain ⟨W,w,b⟩ := m.both f (m.domain g) u v
  obtain ⟨x,y,t⟩ := m.possible f w g
  exact ⟨x,((b _).mp y).1,((b _).mp y).2,t⟩

theorem no_neg (f : m.Accepts i F) (h : P.Has d) (n : Q.Neg U V)
    (u : Rd_entry_d d U F) (v : Rd_entry_d d V F) : False := by
  obtain ⟨p,g⟩ := m.total h
  obtain ⟨x,a,b,_⟩ := m.together f g u v
  exact Q.disjoint n a b

end Marking
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
